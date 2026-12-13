//! Targeted reachability and covering witness synthesis (`everystate witness`).
//!
//! `everystate witness [options] SPEC[.tla]` finds shortest traces reaching a TLA+ state predicate
//! (`-pred`), avoiding forbidden states (`-avoid`), minimizing fault actions before hop count via
//! O(V + E) layered 0-1 BFS (`-faults`), or synthesizing a minimal covering trace suite across all
//! reachable actions (`-cover-actions`) or transitions (`-cover-edges`).
//!
//! Predicates are parsed in the root module's full scope (including `EXTENDS`, `CONSTANTS`,
//! `VARIABLES`, `INSTANCE`, and `LOCAL` definitions) by injecting synthetic definitions into the
//! root module source in memory without modifying any `.tla` or `.cfg` file on disk.
use crate::ast::{E, Node, Res};
use crate::cfg::parse_config;
use crate::checker::{CheckOptions, Checker, LnCheck, NoEvents};
use crate::cli::{basename, dirname, exit_of, file_resolver, path_join, path_resolve, setup_error_json};
use crate::conform::{Json, to_json};
use crate::eval::StateRef;
use crate::host::HostRef;
use crate::intern::{Fail, R, err, name};
use crate::model::{Model, Pred, build_model};
use crate::modules::{SourceResolver, Sym, def_level, leak};
use crate::value::{fmt, val_eq};
use std::cell::{Cell, RefCell};
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque};
use std::rc::Rc;

/// Exit status when `-pred` is proven unreachable on the complete state graph.
pub const EXIT_UNREACHABLE: i32 = 20;
/// Exit status when `-pred` was not found before `-max-states` / `-max-depth` truncated search.
pub const EXIT_TRUNCATED: i32 = 21;

const PRED_DEF_NAME: &str = "___WitnessPred";
const AVOID_DEF_NAME: &str = "___WitnessAvoid";
const INF: u32 = u32::MAX;

pub const USAGE: &str = concat!(
    "everystate witness - targeted reachability and covering witness traces\n\n",
    "Usage: everystate witness [options] SPEC[.tla]\n\n",
    "Target selection (at least one of -pred, -cover-actions, -cover-edges):\n",
    "  -pred EXPR            TLA+ state predicate to reach (parsed in root module scope)\n",
    "  -avoid EXPR           TLA+ state predicate to exclude from witness paths\n",
    "  -faults A,B,...       comma-separated action names treated as faults\n",
    "                        (minimizes fault count first, then hop count)\n",
    "  -k N                  max distinct witness traces to return (default: 1 for -pred)\n",
    "  -cover-actions        generate minimal covering suite over all reachable actions\n",
    "  -cover-edges          generate minimal covering suite over all reachable transitions\n\n",
    "Search and output options:\n",
    "  -out DIR              write each witness as conform-ready JSONL (witness_001.jsonl, ...)\n",
    "  -config FILE          TLC configuration file (default: SPEC.cfg)\n",
    "  -max-states N         cap BFS state graph size (default: 200000; 0 for unlimited)\n",
    "  -max-depth N          cap BFS exploration depth\n",
    "  -noinvariants         keep searching even if the spec violates an INVARIANT\n",
    "  -json                 print a single JSON result object\n",
    "  -h, -help, --help     show this help\n\n",
    "Exit status: 0 found, 1 usage error, 20 unreachable (complete graph), 21 truncated\n",
    "(not found within bounds), 10 assumption, 12 invariant, 14 Assert, 75 evaluation error,\n",
    "150 parse error, 151 config error.\n"
);

#[derive(Clone)]
pub struct WitnessOptions {
    pub pred: Option<String>,
    pub avoid: Option<String>,
    pub faults: Vec<String>,
    pub k: Option<usize>,
    pub cover_actions: bool,
    pub cover_edges: bool,
    pub out_dir: Option<String>,
    pub max_states: Option<usize>,
    pub max_depth: Option<u32>,
    pub no_invariants: bool,
}

impl Default for WitnessOptions {
    fn default() -> Self {
        WitnessOptions {
            pred: None,
            avoid: None,
            faults: vec![],
            k: None,
            cover_actions: false,
            cover_edges: false,
            out_dir: None,
            max_states: Some(200_000),
            max_depth: None,
            no_invariants: false,
        }
    }
}

pub struct WitnessReport {
    pub exit_code: i32,
    pub json: String,
    pub text: String,
}

// ---------------------------------------------------------------------------------------------
// Root module predicate injection (pure string scan mirroring lexer.rs)
// ---------------------------------------------------------------------------------------------

fn is_id_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn chars_start_with(chars: &[(usize, char)], i: usize, s: &str) -> bool {
    let mut k = i;
    for ch in s.chars() {
        if k >= chars.len() || chars[k].1 != ch {
            return false;
        }
        k += 1;
    }
    true
}

/// Returns the byte offset of the root module's closing `====` token, skipping comments, strings,
/// preludes, and nested submodules (matching `lexer::lex`).
fn find_root_module_end(src: &str) -> Option<usize> {
    let chars: Vec<(usize, char)> = src.char_indices().collect();
    let n = chars.len();
    let at = |i: usize| -> char { if i < n { chars[i].1 } else { '\0' } };

    // Skip any prelude before the first `---- MODULE` header.
    let mut i = 0usize;
    let mut open = 0i32;
    while i < n {
        if chars[i].1 == '-' {
            let s = i;
            while i < n && chars[i].1 == '-' {
                i += 1;
            }
            if i - s >= 4 {
                let mut j = i;
                while j < n && (chars[j].1 == ' ' || chars[j].1 == '\t') {
                    j += 1;
                }
                if chars_start_with(&chars, j, "MODULE") && !is_id_char(at(j + 6)) {
                    open = 1;
                    i = j + 6;
                    break;
                }
            }
        } else {
            i += 1;
        }
    }
    if open == 0 {
        return None;
    }

    while i < n {
        let c = chars[i].1;
        // Line comment: \* ... \n
        if c == '\\' && at(i + 1) == '*' {
            while i < n && chars[i].1 != '\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment: (* ... *)
        if c == '(' && at(i + 1) == '*' {
            let mut depth = 1i32;
            i += 2;
            while i < n && depth > 0 {
                let d = chars[i].1;
                if d == '(' && at(i + 1) == '*' {
                    depth += 1;
                    i += 2;
                } else if d == '*' && at(i + 1) == ')' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        // String literal: "..."
        if c == '"' {
            i += 1;
            while i < n && chars[i].1 != '"' && chars[i].1 != '\n' {
                if chars[i].1 == '\\' {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i < n && chars[i].1 == '"' {
                i += 1;
            }
            continue;
        }
        // Nested submodule header: ---- MODULE
        if c == '-' && chars_start_with(&chars, i, "----") {
            while i < n && chars[i].1 == '-' {
                i += 1;
            }
            let mut j = i;
            while j < n && (chars[j].1 == ' ' || chars[j].1 == '\t') {
                j += 1;
            }
            if chars_start_with(&chars, j, "MODULE") && !is_id_char(at(j + 6)) {
                open += 1;
                i = j + 6;
            }
            continue;
        }
        // Module end: ====
        if c == '=' && chars_start_with(&chars, i, "====") {
            let start_byte = chars[i].0;
            while i < n && chars[i].1 == '=' {
                i += 1;
            }
            open -= 1;
            if open == 0 {
                return Some(start_byte);
            }
            continue;
        }
        i += 1;
    }
    None
}

/// Injects `___WitnessPred` and/or `___WitnessAvoid` right before the root module's closing `====`.
pub(crate) fn inject_predicates(src: &str, pred: Option<&str>, avoid: Option<&str>) -> String {
    if pred.is_none() && avoid.is_none() {
        return src.to_string();
    }
    let Some(pos) = find_root_module_end(src) else {
        return src.to_string();
    };
    let mut injected = String::from("\n");
    if let Some(expr) = pred {
        injected.push_str(PRED_DEF_NAME);
        injected.push_str(" ==\n(\n");
        injected.push_str(expr);
        injected.push_str("\n)\n");
    }
    if let Some(expr) = avoid {
        injected.push_str(AVOID_DEF_NAME);
        injected.push_str(" ==\n(\n");
        injected.push_str(expr);
        injected.push_str("\n)\n");
    }
    let mut out = String::with_capacity(src.len() + injected.len());
    out.push_str(&src[..pos]);
    out.push_str(&injected);
    out.push_str(&src[pos..]);
    out
}

fn resolve_injected_pred(model: &Model, def_name: &str, flag: &str) -> R<Pred> {
    let sym = model
        .root
        .syms
        .get(name(def_name))
        .ok_or_else(|| Box::new(Fail::Tla(crate::intern::TlaError {
            msg: format!("Could not resolve {} predicate in module {}.", flag, model.root_name),
            loc: None,
            module: Some(model.root_name.clone()),
            kind: "parse",
        })))?;
    match sym {
        Sym::Def(dd) => {
            if !dd.params.is_empty() {
                return err("config", format!("Predicate {} cannot take arguments.", flag));
            }
            if def_level(dd) >= 2 {
                return err(
                    "config",
                    format!("Predicate {} must be a state predicate (found primed variables or temporal operators).", flag),
                );
            }
            let e = leak(Node::new(
                dd.loc,
                E::App {
                    name: name(def_name),
                    args: vec![],
                    sel: None,
                    r: Cell::new(Res::Def(dd)),
                    implicit: false,
                },
            ));
            Ok(Pred { name: def_name.to_string(), e, ctx: None })
        }
        Sym::Decl(_) => err("config", format!("Predicate {} did not resolve to a definition.", flag)),
    }
}

// ---------------------------------------------------------------------------------------------
// Layered O(V + E) 0-1 BFS (exact lexicographic minimization of (fault_count, hop_count))
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PredEdge {
    from: u32,
    eid: usize,
}

struct ShortestPaths {
    /// Minimum `(fault_count, hop_count)` from any non-avoided initial state; `(INF, INF)` = unreachable.
    dist: Vec<(u32, u32)>,
    /// Predecessor edge on an optimal path (`None` for initial states and unreachable states).
    pred: Vec<Option<PredEdge>>,
}

/// Computes lexicographically optimal `(fault_count, hop_count)` paths from `inits` while avoiding
/// all states with `avoided[s] == true`.
///
/// Within each fault layer `f`, 0-fault edges have unit hop weight (+1), while fault edges jump to
/// layer `f + 1` with hop weight (+1). Merging incoming layer seeds (already non-decreasing in hops)
/// with the layer's FIFO BFS queue pops every reachable state in exact non-decreasing `(f, hops)`
/// order in O(V + E) time.
fn shortest_paths_01(
    num_states: usize,
    inits: &[u32],
    edges: &[(u32, u32, u32)],
    out_edges: &[Vec<usize>],
    avoided: &[bool],
    is_fault: &[bool],
) -> ShortestPaths {
    let mut dist = vec![(INF, INF); num_states];
    let mut pred: Vec<Option<PredEdge>> = vec![None; num_states];

    let mut seed_q: VecDeque<(u32, u32)> = VecDeque::new();
    for &init in inits {
        let idx = init as usize;
        if idx < num_states && !avoided[idx] && dist[idx] == (INF, INF) {
            dist[idx] = (0, 0);
            seed_q.push_back((0, init));
        }
    }

    let mut layer_faults: u32 = 0;
    let mut bfs_q: VecDeque<(u32, u32)> = VecDeque::new();
    let mut next_seeds: VecDeque<(u32, u32)> = VecDeque::new();

    while !seed_q.is_empty() {
        bfs_q.clear();
        next_seeds.clear();
        while !seed_q.is_empty() || !bfs_q.is_empty() {
            let (hops, u) = match (seed_q.front(), bfs_q.front()) {
                (Some(&(sh, _)), Some(&(bh, _))) => {
                    if sh <= bh {
                        seed_q.pop_front().unwrap()
                    } else {
                        bfs_q.pop_front().unwrap()
                    }
                }
                (Some(_), None) => seed_q.pop_front().unwrap(),
                (None, Some(_)) => bfs_q.pop_front().unwrap(),
                (None, None) => break,
            };
            let ui = u as usize;
            if dist[ui] != (layer_faults, hops) {
                continue;
            }
            for &eid in &out_edges[ui] {
                let (_, ai, v) = edges[eid];
                let vi = v as usize;
                if vi >= num_states || avoided[vi] {
                    continue;
                }
                let fault_inc = u32::from(is_fault.get(ai as usize).copied().unwrap_or(false));
                let cand = (layer_faults.saturating_add(fault_inc), hops.saturating_add(1));
                if cand < dist[vi] {
                    dist[vi] = cand;
                    pred[vi] = Some(PredEdge { from: u, eid });
                    if fault_inc == 0 {
                        bfs_q.push_back((cand.1, v));
                    } else {
                        next_seeds.push_back((cand.1, v));
                    }
                }
            }
        }
        std::mem::swap(&mut seed_q, &mut next_seeds);
        layer_faults = layer_faults.saturating_add(1);
    }

    ShortestPaths { dist, pred }
}

// ---------------------------------------------------------------------------------------------
// Witness trace representation & concrete materialization
// ---------------------------------------------------------------------------------------------

struct WitnessStep {
    action_idx: Option<usize>,
    state: StateRef,
}

struct WitnessItem {
    id: String,
    kind: &'static str,
    target: String,
    target_sid: u32,
    faults: u32,
    hops: u32,
    fault_steps: Vec<usize>,
    file: Option<String>,
    covers_new_actions: usize,
    covers_new_edges: usize,
    covers_new_states: usize,
    steps: Vec<WitnessStep>,
}

fn same_state(a: &StateRef, b: &StateRef, nvars: usize) -> bool {
    for i in 0..nvars {
        if !matches!(val_eq(&a.get(i), &b.get(i)), Ok(true)) {
            return false;
        }
    }
    true
}

fn witness_step_json(model: &Model, step: &WitnessStep) -> Json {
    let mut o: Vec<(String, Json)> = vec![];
    if let Some(ai) = step.action_idx {
        let a = &model.actions[ai];
        o.push(("action".into(), Json::Str(a.part_name().to_string())));
        let pvals = a.part_vals();
        if !pvals.is_empty() {
            o.push(("params".into(), Json::Arr(pvals.iter().map(|(_, v)| to_json(v)).collect())));
        }
    }
    let st = model
        .vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.name.to_string(), to_json(&step.state.get(i))))
        .collect();
    o.push(("state".into(), Json::Obj(st)));
    Json::Obj(o)
}

fn witness_to_jsonl(model: &Model, steps: &[WitnessStep]) -> String {
    let mut out = String::new();
    for s in steps {
        out.push_str(&witness_step_json(model, s).text());
        out.push('\n');
    }
    out
}

/// Reconstructs `(init_sid, path_eids)` from an initial state to `target_sid` along `sp.pred`.
fn trace_edge_path(sp: &ShortestPaths, target_sid: u32) -> (u32, Vec<usize>) {
    let mut eids: Vec<usize> = vec![];
    let mut cur = target_sid;
    while let Some(pe) = sp.pred[cur as usize] {
        eids.push(pe.eid);
        cur = pe.from;
    }
    eids.reverse();
    (cur, eids)
}

fn parse_fault_list(raw: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    let bytes = raw.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut in_str = false;
    let mut escaped = false;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;

    let mut push_item = |s: &str| {
        let trimmed = s.trim();
        if !trimmed.is_empty() && !out.iter().any(|x| x == trimmed) {
            out.push(trimmed.to_string());
        }
    };

    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => {
                in_str = true;
                i += 1;
            }
            b'(' => {
                paren += 1;
                i += 1;
            }
            b')' => {
                paren = paren.saturating_sub(1);
                i += 1;
            }
            b'[' => {
                bracket += 1;
                i += 1;
            }
            b']' => {
                bracket = bracket.saturating_sub(1);
                i += 1;
            }
            b'{' => {
                brace += 1;
                i += 1;
            }
            b'}' => {
                brace = brace.saturating_sub(1);
                i += 1;
            }
            b'<' if i + 1 < bytes.len() && bytes[i + 1] == b'<' => {
                angle += 1;
                i += 2;
            }
            b'>' if i + 1 < bytes.len() && bytes[i + 1] == b'>' => {
                angle = angle.saturating_sub(1);
                i += 2;
            }
            b',' if paren == 0 && bracket == 0 && brace == 0 && angle == 0 => {
                push_item(&raw[start..i]);
                i += 1;
                start = i;
            }
            _ => {
                i += 1;
            }
        }
    }
    push_item(&raw[start..]);
    out
}

fn strip_outer_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_str = false;
    let mut escaped = false;
    for ch in s.chars() {
        if in_str {
            out.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
        } else if ch == '"' {
            in_str = true;
            out.push(ch);
        } else if !ch.is_whitespace() {
            out.push(ch);
        }
    }
    out
}

/// Materializes a concrete `conform`-compatible trace from `(init_sid, path_eids)`.
///
/// Strictly fallible: under `VIEW` or `SYMMETRY`, resolves concrete successors for the exact
/// scheduled action and returns `None` rather than substituting an unrelated successor or
/// representative transition when concrete replay fails.
fn materialize_trace(
    model: &Model,
    ck: &mut Checker<'_>,
    edges: &[(u32, u32, u32)],
    edge_step_idx: &[usize],
    is_fault: &[bool],
    init_sid: u32,
    path_eids: &[usize],
) -> Option<(Vec<WitnessStep>, Vec<usize>)> {
    let use_real = model.view.is_some() || model.symmetry.is_some();
    let nvars = model.vars.len();
    let mut steps: Vec<WitnessStep> = Vec::with_capacity(path_eids.len() + 1);
    let mut fault_steps: Vec<usize> = vec![];

    let mut cur_state = ck.state_at(init_sid as usize);
    steps.push(WitnessStep { action_idx: None, state: cur_state.clone() });

    for &eid in path_eids {
        let (u, ai, v) = edges[eid];
        let ai_u = ai as usize;
        let cur_level = steps.len() as u32;
        let next_state = if !use_real {
            ck.state_at(v as usize)
        } else if same_state(&cur_state, &ck.state_at(u as usize), nvars) {
            if let Some(real) = ck.real_step(edge_step_idx[eid]) {
                real
            } else {
                resolve_concrete_step(model, ck, &cur_state, ai_u, v, cur_level)?
            }
        } else {
            resolve_concrete_step(model, ck, &cur_state, ai_u, v, cur_level)?
        };
        let step_idx = steps.len();
        if is_fault.get(ai_u).copied().unwrap_or(false) {
            fault_steps.push(step_idx);
        }
        steps.push(WitnessStep { action_idx: Some(ai_u), state: next_state.clone() });
        cur_state = next_state;
    }
    Some((steps, fault_steps))
}

fn resolve_concrete_step(
    model: &Model,
    ck: &mut Checker<'_>,
    cur_state: &StateRef,
    expected_ai: usize,
    target_v: u32,
    from_level: u32,
) -> Option<StateRef> {
    let act_slice = model.actions.get(expected_ai..expected_ai + 1)?;
    let mut succs = vec![];
    let mut acts = vec![];
    ck.set_level(from_level);
    ck.successors_for_actions(cur_state, act_slice, &mut succs, &mut acts).ok()?;
    for st in succs {
        let mut ok = true;
        ck.set_level(from_level + 1);
        for c in &model.constraints {
            if !matches!(ck.eval_pred(c, &st, None), Ok(true)) {
                ok = false;
                break;
            }
        }
        if ok {
            ck.set_level(from_level);
            for c in &model.action_constraints {
                if !matches!(ck.eval_pred(c, cur_state, Some(&st)), Ok(true)) {
                    ok = false;
                    break;
                }
            }
        }
        if ok && matches!(ck.state_id_of(&st), Ok(Some(sid)) if sid == target_v) {
            return Some(st);
        }
    }
    None
}

fn is_legal_concrete_step(
    model: &Model,
    ck: &mut Checker<'_>,
    from: &StateRef,
    action_idx: usize,
    to: &StateRef,
    from_level: u32,
) -> bool {
    let nvars = model.vars.len();
    let Some(act_slice) = model.actions.get(action_idx..action_idx + 1) else {
        return false;
    };
    let mut succs = vec![];
    let mut acts = vec![];
    ck.set_level(from_level);
    if ck.successors_for_actions(from, act_slice, &mut succs, &mut acts).is_err() {
        return false;
    }
    for t in &succs {
        if !same_state(t, to, nvars) {
            continue;
        }
        let mut ok = true;
        ck.set_level(from_level + 1);
        for c in &model.constraints {
            if !matches!(ck.eval_pred(c, t, None), Ok(true)) {
                ok = false;
                break;
            }
        }
        if ok {
            ck.set_level(from_level);
            for c in &model.action_constraints {
                if !matches!(ck.eval_pred(c, from, Some(t)), Ok(true)) {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            return true;
        }
    }
    false
}

fn validate_concrete_trace(
    model: &Model,
    ck: &mut Checker<'_>,
    steps: &[WitnessStep],
    pred_expr: Option<&Pred>,
    avoid_expr: Option<&Pred>,
    is_fault: &[bool],
    expected_faults: u32,
    fault_steps: &[usize],
) -> bool {
    if steps.is_empty() || steps[0].action_idx.is_some() {
        return false;
    }
    ck.set_level(1);
    for c in &model.constraints {
        if !matches!(ck.eval_pred(c, &steps[0].state, None), Ok(true)) {
            return false;
        }
    }
    if let Some(ap) = avoid_expr {
        for (idx, st) in steps.iter().enumerate() {
            ck.set_level((idx + 1) as u32);
            if !matches!(ck.eval_pred(ap, &st.state, None), Ok(false)) {
                return false;
            }
        }
    }
    let mut actual_fault_steps: Vec<usize> = vec![];
    for i in 1..steps.len() {
        let Some(ai) = steps[i].action_idx else {
            return false;
        };
        if !is_legal_concrete_step(model, ck, &steps[i - 1].state, ai, &steps[i].state, i as u32) {
            return false;
        }
        if is_fault.get(ai).copied().unwrap_or(false) {
            actual_fault_steps.push(i);
        }
    }
    if actual_fault_steps != fault_steps || actual_fault_steps.len() as u32 != expected_faults {
        return false;
    }
    if let Some(pp) = pred_expr {
        ck.set_level(steps.len() as u32);
        let last = &steps[steps.len() - 1].state;
        if !matches!(ck.eval_pred(pp, last, None), Ok(true)) {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------------------------
// Core witness search & covering suite synthesis
// ---------------------------------------------------------------------------------------------

fn js(s: &str) -> Json {
    Json::Str(s.to_string())
}

fn ju(n: usize) -> Json {
    Json::Int(n as i64)
}

/// Map each internal action index to a deduplicated observable `(part_name, params)` action ID.
/// Duplicate disjuncts in `Next` with identical observable action name and parameters share one ID.
fn observable_action_ids(model: &Model) -> (Vec<u32>, Vec<String>) {
    let mut by_key: HashMap<(String, String), u32> = HashMap::new();
    let mut labels: Vec<String> = vec![];
    let mut map = Vec::with_capacity(model.actions.len());
    for a in &model.actions {
        let params_key = Json::Arr(a.part_vals().iter().map(|(_, v)| to_json(v)).collect()).text();
        let key = (a.part_name().to_string(), params_key);
        let id = match by_key.get(&key) {
            Some(&id) => id,
            None => {
                let id = labels.len() as u32;
                by_key.insert(key, id);
                labels.push(format!("{}{}", a.part_name(), a.part_params()));
                id
            }
        };
        map.push(id);
    }
    (map, labels)
}

fn account_coverage(
    init_sid: u32,
    path_eids: &[usize],
    edges: &[(u32, u32, u32)],
    obs_act: &[u32],
    cov_actions: &mut BTreeSet<u32>,
    cov_edges: &mut BTreeSet<usize>,
    cov_states: &mut BTreeSet<u32>,
) -> (usize, usize, usize) {
    let mut new_a = 0usize;
    let mut new_e = 0usize;
    let mut new_s = 0usize;
    if cov_states.insert(init_sid) {
        new_s += 1;
    }
    for &eid in path_eids {
        let (_, ai, v) = edges[eid];
        let oai = obs_act.get(ai as usize).copied().unwrap_or(ai);
        if cov_actions.insert(oai) {
            new_a += 1;
        }
        if cov_edges.insert(eid) {
            new_e += 1;
        }
        if cov_states.insert(v) {
            new_s += 1;
        }
    }
    (new_a, new_e, new_s)
}

pub fn run_witness(
    model: &Model,
    pred_expr: Option<&Pred>,
    avoid_expr: Option<&Pred>,
    opts: &WitnessOptions,
    host: &HostRef,
) -> Result<WitnessReport, Box<Fail>> {
    // Stage 0: Build bounded BFS state graph once.
    let mut ck = Checker::new(
        model,
        CheckOptions { check_deadlock: false, record_graph: true, lncheck: LnCheck::Off, par: None, store: None, coverage: false, analyze: false },
    );
    ck.set_limits(opts.max_states, opts.max_depth);
    if opts.no_invariants {
        ck.skip_invariants();
    }
    if model.view.is_some() || model.symmetry.is_some() {
        ck.keep_real_steps();
    }
    let mut ev = NoEvents;
    let check_res = ck.run(&mut ev);
    match check_res.status {
        "ok" => {}
        "assumption" => {
            return Err(Box::new(Fail::Check {
                status: "assumption",
                message: check_res.message.unwrap_or_else(|| "ASSUMPTION violated.".into()),
            }));
        }
        "invariant" | "invariant-init" => {
            return Err(Box::new(Fail::Check {
                status: "invariant",
                message: format!(
                    "Spec violates invariant {} during state-space search (pass -noinvariants to search anyway).",
                    check_res.name.unwrap_or_default()
                ),
            }));
        }
        other => {
            let code = exit_of(&check_res);
            return Err(Box::new(Fail::Check {
                status: if code == 14 { "assert" } else if code == 75 { "eval" } else { other },
                message: check_res.message.unwrap_or_else(|| format!("Model check stopped with status {}", other)),
            }));
        }
    }

    let states = ck.states.len();
    let expanded = ck.head;
    let mut complete = !ck.truncated();
    let state_equivalence = match (model.view.is_some(), model.symmetry.is_some()) {
        (true, true) => "view+symmetry",
        (true, false) => "view",
        (false, true) => "symmetry",
        (false, false) => "exact",
    };
    let (obs_act, obs_action_names) = observable_action_ids(model);
    let actions_total = obs_action_names.len();
    let action_names: Vec<String> = model.actions.iter().map(|a| format!("{}{}", a.part_name(), a.part_params())).collect();

    // Index deduplicated directed labeled edges `(u, oai, v)` while retaining concrete internal `ai`.
    let mut edges: Vec<(u32, u32, u32)> = vec![];
    let mut edge_step_idx: Vec<usize> = vec![];
    let mut edge_map: HashMap<(u32, u32, u32), usize> = HashMap::new();
    let mut out_edges: Vec<Vec<usize>> = vec![vec![]; states];
    let mut graph_reachable_actions = vec![false; actions_total];

    for u in 0..expanded {
        let range = ck.steps.of(u);
        let tos = ck.steps.to(u);
        let acts = ck.steps.act(u);
        for (k, (&v, &ai)) in tos.iter().zip(acts.iter()).enumerate() {
            let step_j = range.start + k;
            let oai = obs_act.get(ai as usize).copied().unwrap_or(ai);
            if (oai as usize) < actions_total {
                graph_reachable_actions[oai as usize] = true;
            }
            let dedup_key = (u as u32, oai, v);
            if let std::collections::hash_map::Entry::Vacant(ent) = edge_map.entry(dedup_key) {
                let eid = edges.len();
                ent.insert(eid);
                edges.push((u as u32, ai, v));
                edge_step_idx.push(step_j);
                out_edges[u].push(eid);
            }
        }
    }

    // Classify fault actions by `part_name()`, full `part_name(params)`, or `a.name`
    // (with whitespace-normalized fallback outside strings so `Send(1, 2)` matches `Send(1,2)`).
    let fault_set: HashSet<&str> = opts.faults.iter().map(|s| s.as_str()).collect();
    let fault_norm: HashSet<String> = opts.faults.iter().map(|s| strip_outer_ws(s)).collect();
    let is_fault: Vec<bool> = model
        .actions
        .iter()
        .enumerate()
        .map(|(ai, a)| {
            fault_set.contains(a.part_name())
                || fault_set.contains(action_names[ai].as_str())
                || fault_set.contains(a.name.as_str())
                || fault_norm.contains(&strip_outer_ws(&action_names[ai]))
        })
        .collect();

    // Evaluate `-avoid` and `-pred` across all states in the graph, setting TLCGet("level")
    // to each state's BFS discovery level to match checker.rs.
    let mut avoided = vec![false; states];
    let mut avoided_count = 0usize;
    if let Some(ap) = avoid_expr {
        for sid in 0..states {
            ck.set_level(ck.level_of(sid));
            let st = ck.state_at(sid);
            if ck.eval_pred(ap, &st, None)? {
                avoided[sid] = true;
                avoided_count += 1;
            }
        }
    }

    let mut matches_pred = vec![false; states];
    if let Some(pp) = pred_expr {
        for sid in 0..states {
            ck.set_level(ck.level_of(sid));
            let st = ck.state_at(sid);
            if ck.eval_pred(pp, &st, None)? {
                matches_pred[sid] = true;
            }
        }
    }

    // Run single-pass O(V + E) layered 0-1 BFS.
    let sp = shortest_paths_01(states, &ck.inits, &edges, &out_edges, &avoided, &is_fault);

    // Track cumulative coverage across emitted witnesses.
    let mut cov_actions: BTreeSet<u32> = BTreeSet::new();
    let mut cov_edges: BTreeSet<usize> = BTreeSet::new();
    let mut cov_states: BTreeSet<u32> = BTreeSet::new();
    let mut witnesses: Vec<WitnessItem> = vec![];

    let uses_level = pred_expr.is_some_and(|p| crate::compile::reads_level(p.e, &p.ctx))
        || avoid_expr.is_some_and(|p| crate::compile::reads_level(p.e, &p.ctx));

    // Mode 1: Targeted reachability (`-pred`).
    let mut matching_reachable = 0usize;
    let mut pred_found = true;
    let mut level_reachable_edges: Option<BTreeSet<usize>> = None;
    if let Some(pred_str) = &opts.pred {
        let limit = opts.k.unwrap_or(1);
        let mut emitted_pred = 0usize;
        if uses_level {
            // Level-indexed search over `(state_id, level)` so `-pred`/`-avoid` reading
            // `TLCGet("level")` are evaluated at each path's actual 1-based level rather than
            // only a state's BFS discovery level.
            struct LevelNode {
                sid: u32,
                parent: Option<(usize, usize)>,
            }
            let max_level = opts.max_depth.unwrap_or_else(|| (states as u32).saturating_add(2).clamp(32, 256));
            let max_level_nodes = opts.max_states.filter(|&n| n > 0).unwrap_or(200_000);
            let mut level_nodes: Vec<LevelNode> = vec![];
            let mut best_faults: HashMap<(u32, u32), u32> = HashMap::new();
            let mut settled: HashSet<(u32, u32)> = HashSet::new();
            let mut avoid_cache: HashMap<(u32, u32), bool> = HashMap::new();
            let mut explored_edges: BTreeSet<usize> = BTreeSet::new();
            let mut heap: BinaryHeap<Reverse<(u32, u32, u32, u32, usize)>> = BinaryHeap::new();
            let mut level_truncated = false;

            let mut is_avoided_at = |ck: &mut Checker, sid: u32, lvl: u32| -> Result<bool, Box<Fail>> {
                let Some(ap) = avoid_expr else {
                    return Ok(false);
                };
                if let Some(&cached) = avoid_cache.get(&(sid, lvl)) {
                    return Ok(cached);
                }
                ck.set_level(lvl);
                let st = ck.state_at(sid as usize);
                let res = ck.eval_pred(ap, &st, None)?;
                avoid_cache.insert((sid, lvl), res);
                Ok(res)
            };

            let init_sids: Vec<u32> = ck.inits.iter().map(|&s| s as u32).collect();
            for s0 in init_sids {
                if is_avoided_at(&mut ck, s0, 1)? {
                    continue;
                }
                if best_faults.contains_key(&(s0, 1)) {
                    continue;
                }
                if level_nodes.len() >= max_level_nodes {
                    level_truncated = true;
                    break;
                }
                let nid = level_nodes.len();
                level_nodes.push(LevelNode { sid: s0, parent: None });
                best_faults.insert((s0, 1), 0);
                heap.push(Reverse((0, 0, s0, 1, nid)));
            }

            while let Some(Reverse((faults, hops, sid, lvl, nid))) = heap.pop() {
                if !settled.insert((sid, lvl)) {
                    continue;
                }
                let pred_ok = if let Some(pp) = pred_expr {
                    ck.set_level(lvl);
                    let st = ck.state_at(sid as usize);
                    ck.eval_pred(pp, &st, None)?
                } else {
                    false
                };
                if pred_ok {
                    matching_reachable += 1;
                    let mut path_eids: Vec<usize> = vec![];
                    let mut cur = nid;
                    while let Some((p_nid, eid)) = level_nodes[cur].parent {
                        path_eids.push(eid);
                        cur = p_nid;
                    }
                    path_eids.reverse();
                    let init_sid = level_nodes[cur].sid;
                    if let Some((steps, fault_steps)) =
                        materialize_trace(model, &mut ck, &edges, &edge_step_idx, &is_fault, init_sid, &path_eids)
                    {
                        if validate_concrete_trace(model, &mut ck, &steps, pred_expr, avoid_expr, &is_fault, faults, &fault_steps) {
                            let (new_a, new_e, new_s) =
                                account_coverage(init_sid, &path_eids, &edges, &obs_act, &mut cov_actions, &mut cov_edges, &mut cov_states);
                            let id = format!("witness_{:03}", witnesses.len() + 1);
                            witnesses.push(WitnessItem {
                                id,
                                kind: "pred",
                                target: pred_str.clone(),
                                target_sid: sid,
                                faults,
                                hops,
                                fault_steps,
                                file: None,
                                covers_new_actions: new_a,
                                covers_new_edges: new_e,
                                covers_new_states: new_s,
                                steps,
                            });
                            emitted_pred += 1;
                            if emitted_pred >= limit {
                                break;
                            }
                        }
                    }
                }
                let outs = &out_edges[sid as usize];
                if outs.is_empty() {
                    continue;
                }
                if lvl >= max_level {
                    level_truncated = true;
                    continue;
                }
                let next_lvl = lvl + 1;
                for &eid in outs {
                    let (_, ai, v) = edges[eid];
                    if is_avoided_at(&mut ck, v, next_lvl)? {
                        continue;
                    }
                    explored_edges.insert(eid);
                    let next_faults = faults + u32::from(is_fault.get(ai as usize).copied().unwrap_or(false));
                    if best_faults.get(&(v, next_lvl)).copied().unwrap_or(INF) <= next_faults {
                        continue;
                    }
                    if level_nodes.len() >= max_level_nodes {
                        level_truncated = true;
                        break;
                    }
                    let child_nid = level_nodes.len();
                    level_nodes.push(LevelNode { sid: v, parent: Some((nid, eid)) });
                    best_faults.insert((v, next_lvl), next_faults);
                    heap.push(Reverse((next_faults, hops + 1, v, next_lvl, child_nid)));
                }
            }
            if level_truncated {
                complete = false;
            }
            if emitted_pred == 0 {
                pred_found = false;
            }
            level_reachable_edges = Some(explored_edges);
        } else {
            let mut targets: Vec<(u32, u32, u32)> = vec![]; // (faults, hops, sid)
            for sid in 0..states {
                if !avoided[sid] && matches_pred[sid] && sp.dist[sid].0 != INF {
                    targets.push((sp.dist[sid].0, sp.dist[sid].1, sid as u32));
                }
            }
            matching_reachable = targets.len();
            targets.sort_unstable();

            if targets.is_empty() {
                pred_found = false;
            } else {
                for (faults, hops, sid) in targets {
                    if emitted_pred >= limit {
                        break;
                    }
                    let (init_sid, path_eids) = trace_edge_path(&sp, sid);
                    let Some((steps, fault_steps)) =
                        materialize_trace(model, &mut ck, &edges, &edge_step_idx, &is_fault, init_sid, &path_eids)
                    else {
                        continue;
                    };
                    if !validate_concrete_trace(model, &mut ck, &steps, pred_expr, avoid_expr, &is_fault, faults, &fault_steps) {
                        continue;
                    }
                    let (new_a, new_e, new_s) =
                        account_coverage(init_sid, &path_eids, &edges, &obs_act, &mut cov_actions, &mut cov_edges, &mut cov_states);
                    let id = format!("witness_{:03}", witnesses.len() + 1);
                    witnesses.push(WitnessItem {
                        id,
                        kind: "pred",
                        target: pred_str.clone(),
                        target_sid: sid,
                        faults,
                        hops,
                        fault_steps,
                        file: None,
                        covers_new_actions: new_a,
                        covers_new_edges: new_e,
                        covers_new_states: new_s,
                        steps,
                    });
                    emitted_pred += 1;
                }
                if emitted_pred == 0 {
                    pred_found = false;
                }
            }
        }
    }

    // Reachable universe (respecting `-avoid`) for `-cover-edges` / `-cover-actions` over `sp`.
    let reachable_edge_ids: Vec<usize> = (0..edges.len())
        .filter(|&eid| {
            let (u, _, v) = edges[eid];
            sp.dist[u as usize].0 != INF && !avoided[v as usize]
        })
        .collect();

    // Mode 2: Minimal covering suite over reachable edges (`-cover-edges`).
    if opts.cover_edges && pred_found {
        // Every non-tree edge is unique to its own shortest-path trace in the BFS tree family;
        // once non-tree edges are picked, the deepest remaining uncovered tree edges form the
        // exact minimum-cardinality cover over the shortest-path family.
        let mut is_tree_edge = vec![false; edges.len()];
        for pe in sp.pred.iter().flatten() {
            is_tree_edge[pe.eid] = true;
        }

        let mut must_cov_e: HashSet<usize> = cov_edges.iter().copied().collect();
        let mut selected_eids: Vec<usize> = vec![];

        let mark_path = |eid: usize, edges: &[(u32, u32, u32)], sp: &ShortestPaths, set: &mut HashSet<usize>| {
            set.insert(eid);
            let mut cur = edges[eid].0;
            while let Some(pe) = sp.pred[cur as usize] {
                if !set.insert(pe.eid) {
                    break;
                }
                cur = pe.from;
            }
        };

        let mut non_tree: Vec<usize> = vec![];
        let mut tree: Vec<usize> = vec![];
        for &eid in &reachable_edge_ids {
            if must_cov_e.contains(&eid) {
                continue;
            }
            if is_tree_edge[eid] {
                tree.push(eid);
            } else {
                non_tree.push(eid);
            }
        }

        for eid in non_tree {
            if !must_cov_e.contains(&eid) {
                selected_eids.push(eid);
                mark_path(eid, &edges, &sp, &mut must_cov_e);
            }
        }
        // Sort remaining tree edges deepest-first so leaves subsume all ancestor tree edges.
        tree.sort_unstable_by_key(|&eid| {
            let u = edges[eid].0 as usize;
            (Reverse(sp.dist[u].1), sp.dist[u].0, eid)
        });
        for eid in tree {
            if !must_cov_e.contains(&eid) {
                selected_eids.push(eid);
                mark_path(eid, &edges, &sp, &mut must_cov_e);
            }
        }

        // Order selected edge witnesses by greedy gain (highest newly-covered edges first).
        let ordered = order_edge_cover(&selected_eids, &edges, &sp, &is_fault, &cov_edges, opts.k.filter(|_| opts.pred.is_none()));
        for eid in ordered {
            let (u, ai, v) = edges[eid];
            let (init_sid, mut path_eids) = trace_edge_path(&sp, u);
            path_eids.push(eid);
            let faults = sp.dist[u as usize].0 + u32::from(is_fault.get(ai as usize).copied().unwrap_or(false));
            let hops = path_eids.len() as u32;
            let Some((steps, fault_steps)) =
                materialize_trace(model, &mut ck, &edges, &edge_step_idx, &is_fault, init_sid, &path_eids)
            else {
                continue;
            };
            if !validate_concrete_trace(model, &mut ck, &steps, None, avoid_expr, &is_fault, faults, &fault_steps) {
                continue;
            }
            let (new_a, new_e, new_s) =
                account_coverage(init_sid, &path_eids, &edges, &obs_act, &mut cov_actions, &mut cov_edges, &mut cov_states);
            let id = format!("witness_{:03}", witnesses.len() + 1);
            let act_label = action_names.get(ai as usize).cloned().unwrap_or_else(|| format!("action#{}", ai));
            witnesses.push(WitnessItem {
                id,
                kind: "cover-edge",
                target: format!("state#{} --{}--> state#{}", u, act_label, v),
                target_sid: v,
                faults,
                hops,
                fault_steps,
                file: None,
                covers_new_actions: new_a,
                covers_new_edges: new_e,
                covers_new_states: new_s,
                steps,
            });
        }
    }

    // Mode 3: Minimal covering suite over reachable observable actions (`-cover-actions`).
    if opts.cover_actions && pred_found {
        // Pick the minimum-(faults, hops) edge for each reachable observable action.
        let mut best_for_action: HashMap<u32, (u32, u32, usize)> = HashMap::new();
        for &eid in &reachable_edge_ids {
            let (u, ai, _) = edges[eid];
            let oai = obs_act.get(ai as usize).copied().unwrap_or(ai);
            let f = sp.dist[u as usize].0 + u32::from(is_fault.get(ai as usize).copied().unwrap_or(false));
            let h = sp.dist[u as usize].1 + 1;
            let cand = (f, h, eid);
            match best_for_action.get(&oai) {
                Some(&cur) if cur <= cand => {}
                _ => {
                    best_for_action.insert(oai, cand);
                }
            }
        }

        struct ActionCand {
            oai: u32,
            eid: usize,
            faults: u32,
            hops: u32,
            init_sid: u32,
            path_eids: Vec<usize>,
            acts: Vec<u32>,
        }

        let mut cands: Vec<ActionCand> = vec![];
        for (&oai, &(faults, hops, eid)) in &best_for_action {
            if cov_actions.contains(&oai) {
                continue;
            }
            let u = edges[eid].0;
            let (init_sid, mut path_eids) = trace_edge_path(&sp, u);
            path_eids.push(eid);
            let mut acts: Vec<u32> = path_eids
                .iter()
                .map(|&e| {
                    let ai = edges[e].1;
                    obs_act.get(ai as usize).copied().unwrap_or(ai)
                })
                .collect();
            acts.sort_unstable();
            acts.dedup();
            cands.push(ActionCand { oai, eid, faults, hops, init_sid, path_eids, acts });
        }
        cands.sort_unstable_by_key(|c| (c.faults, c.hops, c.eid));

        // Greedy set cover: pick the trace covering the most uncovered observable actions first.
        let mut used = vec![false; cands.len()];
        let cap = if opts.pred.is_none() && !opts.cover_edges { opts.k } else { None };
        let mut emitted = 0usize;
        loop {
            if cap.is_some_and(|lim| emitted >= lim) {
                break;
            }
            let mut best_idx: Option<usize> = None;
            let mut best_key: (usize, Reverse<u32>, Reverse<u32>, Reverse<usize>) = (0, Reverse(INF), Reverse(INF), Reverse(usize::MAX));
            for (ci, c) in cands.iter().enumerate() {
                if used[ci] {
                    continue;
                }
                let gain = c.acts.iter().filter(|a| !cov_actions.contains(a)).count();
                if gain == 0 {
                    continue;
                }
                let key = (gain, Reverse(c.faults), Reverse(c.hops), Reverse(c.eid));
                if best_idx.is_none() || key > best_key {
                    best_idx = Some(ci);
                    best_key = key;
                }
            }
            let Some(ci) = best_idx else { break };
            used[ci] = true;
            let c = &cands[ci];
            let v = edges[c.eid].2;
            let Some((steps, fault_steps)) =
                materialize_trace(model, &mut ck, &edges, &edge_step_idx, &is_fault, c.init_sid, &c.path_eids)
            else {
                continue;
            };
            if !validate_concrete_trace(model, &mut ck, &steps, None, avoid_expr, &is_fault, c.faults, &fault_steps) {
                continue;
            }
            let (new_a, new_e, new_s) =
                account_coverage(c.init_sid, &c.path_eids, &edges, &obs_act, &mut cov_actions, &mut cov_edges, &mut cov_states);
            let id = format!("witness_{:03}", witnesses.len() + 1);
            let target = obs_action_names.get(c.oai as usize).cloned().unwrap_or_else(|| format!("action#{}", c.oai));
            witnesses.push(WitnessItem {
                id,
                kind: "cover-action",
                target,
                target_sid: v,
                faults: c.faults,
                hops: c.hops,
                fault_steps,
                file: None,
                covers_new_actions: new_a,
                covers_new_edges: new_e,
                covers_new_states: new_s,
                steps,
            });
            emitted += 1;
        }
    }

    // Write JSONL files when `-out DIR` is specified.
    if let Some(dir) = &opts.out_dir {
        for w in &mut witnesses {
            let p = path_join(dir, &format!("{}.jsonl", w.id));
            host.make_parent(&p);
            let data = witness_to_jsonl(model, &w.steps);
            if let Err(e) = host.write_file(&p, data.as_bytes()) {
                return err("error", format!("failed to write witness {}: {}", p, e));
            }
            w.file = Some(p);
        }
    }

    let (status, exit_code) = if !pred_found {
        if complete {
            ("unreachable", EXIT_UNREACHABLE)
        } else {
            ("truncated", EXIT_TRUNCATED)
        }
    } else if (opts.cover_actions || opts.cover_edges) && !complete {
        ("truncated", EXIT_TRUNCATED)
    } else {
        ("found", 0)
    };
    let mode = match (opts.pred.is_some(), opts.cover_actions, opts.cover_edges) {
        (true, false, false) => "pred",
        (false, true, false) => "cover-actions",
        (false, false, true) => "cover-edges",
        (false, true, true) => "cover-edges",
        (true, true, false) => "pred+cover-actions",
        (true, _, true) => "pred+cover-edges",
        (false, false, false) => "none",
    };

    // Compute final reachable coverage denominator from the actual explored universe,
    // unioning emitted witness edges/actions so covered <= total always holds (including
    // level-dependent `-pred`/`-avoid` searches).
    let mut report_reachable_edges: BTreeSet<usize> = if let Some(lvl_edges) = level_reachable_edges {
        let mut s = lvl_edges;
        if opts.cover_edges || opts.cover_actions {
            s.extend(reachable_edge_ids.iter().copied());
        }
        s
    } else {
        reachable_edge_ids.iter().copied().collect()
    };
    report_reachable_edges.extend(cov_edges.iter().copied());
    let mut report_reachable_actions: BTreeSet<u32> = BTreeSet::new();
    for &eid in &report_reachable_edges {
        let ai = edges[eid].1;
        report_reachable_actions.insert(obs_act.get(ai as usize).copied().unwrap_or(ai));
    }
    report_reachable_actions.extend(cov_actions.iter().copied());

    let graph_actions_reachable = graph_reachable_actions.iter().filter(|&&b| b).count();
    let json = build_json_report(
        model,
        opts,
        status,
        mode,
        complete,
        states,
        expanded,
        edges.len(),
        ck.inits.len(),
        ck.depth,
        state_equivalence,
        actions_total,
        graph_actions_reachable,
        matching_reachable,
        avoided_count,
        cov_actions.len(),
        report_reachable_actions.len(),
        cov_edges.len(),
        report_reachable_edges.len(),
        &witnesses,
    );
    let text = build_text_report(
        model,
        opts,
        status,
        complete,
        states,
        edges.len(),
        actions_total,
        graph_actions_reachable,
        matching_reachable,
        avoided_count,
        cov_actions.len(),
        report_reachable_actions.len(),
        cov_edges.len(),
        report_reachable_edges.len(),
        &witnesses,
    );

    Ok(WitnessReport { exit_code, json, text })
}

fn order_edge_cover(
    selected_eids: &[usize],
    edges: &[(u32, u32, u32)],
    sp: &ShortestPaths,
    is_fault: &[bool],
    already_covered: &BTreeSet<usize>,
    cap: Option<usize>,
) -> Vec<usize> {
    if selected_eids.is_empty() {
        return vec![];
    }
    let limit = cap.unwrap_or(selected_eids.len()).min(selected_eids.len());
    if selected_eids.len() > 4096 {
        let mut out = selected_eids.to_vec();
        out.sort_unstable_by_key(|&eid| {
            let (u, ai, _) = edges[eid];
            let f = sp.dist[u as usize].0 + u32::from(is_fault.get(ai as usize).copied().unwrap_or(false));
            (Reverse(sp.dist[u as usize].1), f, eid)
        });
        out.truncate(limit);
        return out;
    }

    // Exact greedy ordering by newly-covered edge count.
    struct EdgeCand {
        eid: usize,
        faults: u32,
        hops: u32,
        path_eids: Vec<usize>,
    }
    let cands: Vec<EdgeCand> = selected_eids
        .iter()
        .map(|&eid| {
            let (u, ai, _) = edges[eid];
            let (_, mut path_eids) = trace_edge_path(sp, u);
            path_eids.push(eid);
            let faults = sp.dist[u as usize].0 + u32::from(is_fault.get(ai as usize).copied().unwrap_or(false));
            let hops = path_eids.len() as u32;
            EdgeCand { eid, faults, hops, path_eids }
        })
        .collect();

    let mut cov: HashSet<usize> = already_covered.iter().copied().collect();
    let mut used = vec![false; cands.len()];
    let mut out = Vec::with_capacity(limit);

    while out.len() < limit {
        let mut best_idx: Option<usize> = None;
        let mut best_key: (usize, Reverse<u32>, Reverse<u32>, Reverse<usize>) = (0, Reverse(INF), Reverse(INF), Reverse(usize::MAX));
        for (ci, c) in cands.iter().enumerate() {
            if used[ci] {
                continue;
            }
            let gain = c.path_eids.iter().filter(|e| !cov.contains(e)).count();
            let key = (gain, Reverse(c.faults), Reverse(c.hops), Reverse(c.eid));
            if best_idx.is_none() || key > best_key {
                best_idx = Some(ci);
                best_key = key;
            }
        }
        let Some(ci) = best_idx else { break };
        used[ci] = true;
        for &e in &cands[ci].path_eids {
            cov.insert(e);
        }
        out.push(cands[ci].eid);
    }
    out
}

// ---------------------------------------------------------------------------------------------
// Report formatting (JSON & text)
// ---------------------------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn build_json_report(
    model: &Model,
    opts: &WitnessOptions,
    status: &'static str,
    mode: &'static str,
    complete: bool,
    states: usize,
    expanded: usize,
    transitions: usize,
    initial_states: usize,
    depth: u32,
    state_equivalence: &'static str,
    actions_total: usize,
    actions_reachable: usize,
    matching_states: usize,
    avoided_states: usize,
    cov_actions: usize,
    total_reachable_actions: usize,
    cov_edges: usize,
    total_reachable_edges: usize,
    witnesses: &[WitnessItem],
) -> String {
    let graph_obj = Json::Obj(vec![
        ("complete".into(), Json::Bool(complete)),
        ("states".into(), ju(states)),
        ("expanded".into(), ju(expanded)),
        ("transitions".into(), ju(transitions)),
        ("initialStates".into(), ju(initial_states)),
        ("depth".into(), ju(depth as usize)),
        ("stateEquivalence".into(), js(state_equivalence)),
        ("actionsTotal".into(), ju(actions_total)),
        ("actionsReachable".into(), ju(actions_reachable)),
        ("matchingStates".into(), ju(matching_states)),
        ("avoidedStates".into(), ju(avoided_states)),
    ]);

    let cov_obj = Json::Obj(vec![
        (
            "actions".into(),
            Json::Obj(vec![("covered".into(), ju(cov_actions)), ("total".into(), ju(total_reachable_actions))]),
        ),
        (
            "transitions".into(),
            Json::Obj(vec![("covered".into(), ju(cov_edges)), ("total".into(), ju(total_reachable_edges))]),
        ),
    ]);

    let witnesses_arr = Json::Arr(
        witnesses
            .iter()
            .map(|w| {
                Json::Obj(vec![
                    ("id".into(), js(&w.id)),
                    ("kind".into(), js(w.kind)),
                    ("target".into(), js(&w.target)),
                    ("targetStateId".into(), ju(w.target_sid as usize)),
                    ("faults".into(), ju(w.faults as usize)),
                    ("hops".into(), ju(w.hops as usize)),
                    ("length".into(), ju(w.steps.len())),
                    ("faultSteps".into(), Json::Arr(w.fault_steps.iter().map(|&i| ju(i)).collect())),
                    ("file".into(), w.file.as_deref().map(js).unwrap_or(Json::Null)),
                    (
                        "coversNew".into(),
                        Json::Obj(vec![
                            ("actions".into(), ju(w.covers_new_actions)),
                            ("transitions".into(), ju(w.covers_new_edges)),
                            ("states".into(), ju(w.covers_new_states)),
                        ]),
                    ),
                    ("steps".into(), Json::Arr(w.steps.iter().map(|s| witness_step_json(model, s)).collect())),
                ])
            })
            .collect(),
    );

    Json::Obj(vec![
        ("schemaVersion".into(), Json::Int(1)),
        ("status".into(), js(status)),
        ("spec".into(), js(&model.root_name)),
        ("mode".into(), js(mode)),
        ("pred".into(), opts.pred.as_deref().map(js).unwrap_or(Json::Null)),
        ("avoid".into(), opts.avoid.as_deref().map(js).unwrap_or(Json::Null)),
        ("faultActions".into(), Json::Arr(opts.faults.iter().map(|s| js(s)).collect())),
        ("graph".into(), graph_obj),
        ("coverage".into(), cov_obj),
        ("witnessCount".into(), ju(witnesses.len())),
        ("witnesses".into(), witnesses_arr),
    ])
    .text()
}

#[allow(clippy::too_many_arguments)]
fn build_text_report(
    model: &Model,
    opts: &WitnessOptions,
    status: &'static str,
    complete: bool,
    states: usize,
    transitions: usize,
    actions_total: usize,
    actions_reachable: usize,
    matching_states: usize,
    avoided_states: usize,
    cov_actions: usize,
    total_reachable_actions: usize,
    cov_edges: usize,
    total_reachable_edges: usize,
    witnesses: &[WitnessItem],
) -> String {
    let mut o = String::new();
    o += &format!(
        "Witness search on {} ({} states, {} transitions, {}/{} reachable actions{})\n",
        model.root_name,
        states,
        transitions,
        actions_reachable,
        actions_total,
        if complete { "" } else { ", TRUNCATED" }
    );
    if let Some(p) = &opts.pred {
        o += &format!("  pred: {} ({} reachable matching states)\n", p, matching_states);
    }
    if let Some(a) = &opts.avoid {
        o += &format!("  avoid: {} ({} avoided states)\n", a, avoided_states);
    }
    if !opts.faults.is_empty() {
        o += &format!("  faults: {}\n", opts.faults.join(", "));
    }
    if status == "unreachable" {
        o += &format!(
            "No reachable witness found for predicate: {}\n",
            opts.pred.as_deref().unwrap_or(""),
        );
        return o;
    }
    if status == "truncated" {
        o += &format!(
            "Search truncated before finding witness for predicate: {} (reachability unknown; increase -max-states or -max-depth)\n",
            opts.pred.as_deref().unwrap_or(""),
        );
        return o;
    }
    if opts.cover_actions || opts.cover_edges {
        o += &format!(
            "Coverage: actions {}/{}, transitions {}/{} ({} witness traces)\n",
            cov_actions,
            total_reachable_actions,
            cov_edges,
            total_reachable_edges,
            witnesses.len()
        );
    }
    for w in witnesses {
        o += &format!(
            "\nWitness {} [{}] {} (length {}, {} hops, {} fault{}):\n",
            w.id,
            w.kind,
            w.target,
            w.steps.len(),
            w.hops,
            w.faults,
            if w.faults == 1 { "" } else { "s" }
        );
        let fault_set: HashSet<usize> = w.fault_steps.iter().copied().collect();
        for (idx, step) in w.steps.iter().enumerate() {
            let label = match step.action_idx {
                None => "<Init>".to_string(),
                Some(ai) => {
                    let a = &model.actions[ai];
                    let base = format!("{}{}", a.part_name(), a.part_params());
                    if fault_set.contains(&idx) {
                        format!("{} [FAULT]", base)
                    } else {
                        base
                    }
                }
            };
            o += &format!("  {}. {}\n", idx + 1, label);
            let vals: Vec<String> = model
                .vars
                .iter()
                .enumerate()
                .map(|(vi, v)| format!("{} = {}", v.name, fmt(&step.state.get(vi))))
                .collect();
            o += &format!("     {}\n", vals.join(", "));
        }
        if let Some(f) = &w.file {
            o += &format!("  written: {}\n", f);
        }
    }
    o
}

// ---------------------------------------------------------------------------------------------
// CLI driver
// ---------------------------------------------------------------------------------------------

/// `everystate witness ...` (arguments after `witness`).
pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut opts = WitnessOptions::default();
    let mut spec: Option<String> = None;
    let mut config: Option<String> = None;
    let mut json = false;

    let usage_error = |m: &str| -> i32 {
        host.print(&format!("Error: {}\n\n{}", m, USAGE));
        1
    };

    let mut i = 0usize;
    while i < argv.len() {
        let a = argv[i].as_str();
        let mut number = |what: &str| -> Result<u64, String> {
            i += 1;
            argv.get(i).and_then(|v| v.parse::<u64>().ok()).ok_or_else(|| format!("{} needs a non-negative integer", what))
        };
        match a {
            "-pred" => {
                i += 1;
                match argv.get(i) {
                    Some(v) if !v.trim().is_empty() => opts.pred = Some(v.clone()),
                    Some(_) => return usage_error("-pred requires a non-empty TLA+ predicate expression"),
                    None => return usage_error("-pred requires a TLA+ predicate expression"),
                }
            }
            "-avoid" => {
                i += 1;
                match argv.get(i) {
                    Some(v) if !v.trim().is_empty() => opts.avoid = Some(v.clone()),
                    Some(_) => return usage_error("-avoid requires a non-empty TLA+ predicate expression"),
                    None => return usage_error("-avoid requires a TLA+ predicate expression"),
                }
            }
            "-faults" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => {
                        for item in parse_fault_list(v) {
                            if !opts.faults.iter().any(|x| x == &item) {
                                opts.faults.push(item);
                            }
                        }
                    }
                    None => return usage_error("-faults requires a comma-separated list of action names"),
                }
            }
            "-k" => match number("-k") {
                Ok(0) => return usage_error("-k must be at least 1"),
                Ok(n) => opts.k = Some(n as usize),
                Err(m) => return usage_error(&m),
            },
            "-cover-actions" => opts.cover_actions = true,
            "-cover-edges" => opts.cover_edges = true,
            "-out" => {
                i += 1;
                match argv.get(i) {
                    Some(v) if !v.is_empty() => opts.out_dir = Some(v.clone()),
                    _ => return usage_error("-out requires a directory path"),
                }
            }
            "-config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => config = Some(v.clone()),
                    None => return usage_error("-config requires a file path"),
                }
            }
            "-max-states" => match number("-max-states") {
                Ok(0) => opts.max_states = None,
                Ok(n) => opts.max_states = Some(n as usize),
                Err(m) => return usage_error(&m),
            },
            "-max-depth" => match number("-max-depth") {
                Ok(n) => opts.max_depth = Some(n as u32),
                Err(m) => return usage_error(&m),
            },
            "-noinvariants" => opts.no_invariants = true,
            "-json" => json = true,
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            _ if a.starts_with('-') => return usage_error(&format!("unknown option {}", a)),
            _ => {
                if spec.is_none() {
                    spec = Some(a.to_string());
                } else {
                    return usage_error(&format!("unexpected argument {}", a));
                }
            }
        }
        i += 1;
    }

    let spec = match spec {
        Some(s) => s,
        None => return usage_error("Missing input TLA+ module."),
    };
    if opts.pred.is_none() && !opts.cover_actions && !opts.cover_edges {
        return usage_error("Specify at least one of -pred EXPR, -cover-actions, or -cover-edges.");
    }

    let spec_path = if spec.ends_with(".tla") { spec.clone() } else { format!("{}.tla", spec) };
    let dir = dirname(&path_resolve(&host.cwd(), &spec_path));
    let root_name = basename(&spec_path, ".tla").to_string();
    let mut cfg_path = config.clone().unwrap_or_else(|| format!("{}.cfg", root_name));
    if !cfg_path.ends_with(".cfg") && !host.exists(&cfg_path) && !host.exists(&path_join(&dir, &cfg_path)) {
        cfg_path.push_str(".cfg");
    }
    if !host.exists(&cfg_path) || config.is_none() {
        let in_dir = path_join(&dir, &cfg_path);
        if host.exists(&in_dir) {
            cfg_path = in_dir;
        }
    }

    let mut libs = vec![dir];
    libs.extend(library_paths.iter().cloned());
    let base_resolve = file_resolver(host.clone(), libs, Rc::new(RefCell::new(vec![])));
    let root_for_wrap = root_name.clone();
    let pred_for_wrap = opts.pred.clone();
    let avoid_for_wrap = opts.avoid.clone();
    let resolve: SourceResolver = Box::new(move |mod_name: &str| {
        let text = base_resolve(mod_name)?;
        if mod_name == root_for_wrap {
            Some(inject_predicates(&text, pred_for_wrap.as_deref(), avoid_for_wrap.as_deref()))
        } else {
            Some(text)
        }
    });

    let setup: R<(Model, Option<Pred>, Option<Pred>)> = (|| {
        if !host.exists(&cfg_path) {
            return err("config", format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path));
        }
        let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
        let mut cfg = parse_config(&text)?;
        // Always explore exact concrete states in witness so lossy VIEW or SYMMETRY
        // reductions cannot hide reachable actions/edges or mis-evaluate predicates.
        cfg.view = None;
        cfg.symmetry = None;
        let model = build_model(&root_name, resolve, &cfg, host.clone())?;
        let pred_p = match opts.pred.as_deref() {
            Some(_) => Some(resolve_injected_pred(&model, PRED_DEF_NAME, "-pred")?),
            None => None,
        };
        let avoid_p = match opts.avoid.as_deref() {
            Some(_) => Some(resolve_injected_pred(&model, AVOID_DEF_NAME, "-avoid")?),
            None => None,
        };
        Ok((model, pred_p, avoid_p))
    })();

    let (model, pred_p, avoid_p) = match setup {
        Ok(x) => x,
        Err(e) => {
            let (o, code) = setup_error_json(&e);
            if json {
                host.print(&format!("{}\n", o));
            } else {
                let msg = match &*e {
                    Fail::Tla(t) => t.msg.clone(),
                    Fail::Check { message, .. } => message.clone(),
                    Fail::Found => "internal error during setup".into(),
                };
                host.print(&format!(
                    "{}\nError: {}\n",
                    msg,
                    if code == 151 { "The configuration could not be read." } else { "Parsing or semantic analysis failed." }
                ));
            }
            return code;
        }
    };

    match run_witness(&model, pred_p.as_ref(), avoid_p.as_ref(), &opts, &host) {
        Ok(rep) => {
            if json {
                host.print(&format!("{}\n", rep.json));
            } else {
                host.print(&rep.text);
            }
            rep.exit_code
        }
        Err(e) => {
            let code = match &*e {
                Fail::Check { status: "assumption", .. } => 10,
                Fail::Check { status: "invariant", .. } => 12,
                Fail::Check { status: "assert", .. } => 14,
                Fail::Check { status: "eval", .. } => 75,
                Fail::Tla(t) if t.kind == "assert" => 14,
                Fail::Tla(_) => 75,
                _ => 255,
            };
            let msg = match &*e {
                Fail::Check { message, .. } => message.clone(),
                Fail::Tla(t) => t.msg.clone(),
                Fail::Found => "internal error".into(),
            };
            if json {
                host.print(&format!("{{\"status\":\"error\",\"message\":{}}}\n", Json::Str(msg).text()));
            } else {
                host.print(&format!("Error: {}\n", msg));
            }
            code
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inject_handles_comments_strings_and_nested_submodules() {
        let src = "\
Some prelude text before the module
---- MODULE Outer ----
VARIABLES x
\\* ==== fake end in line comment
(* ==== fake end in block comment (* nested ==== *) *)
S == \"====\"
---- MODULE Inner ----
Helper == 1
====
LOCAL Secret == x = 2
====
Trailing notes after module
";
        let out = inject_predicates(src, Some("Secret \\* inline comment"), Some("x = 1"));
        let pred_pos = out.find("___WitnessPred ==").expect("pred injected");
        let avoid_pos = out.find("___WitnessAvoid ==").expect("avoid injected");
        let inner_end = out.find("Helper == 1\n====").expect("inner end");
        let outer_end = out.rfind("====").expect("outer end");
        assert!(pred_pos > inner_end, "must inject after nested submodule end");
        assert!(avoid_pos > pred_pos);
        assert!(avoid_pos < outer_end, "must inject before outer module end");
        assert!(out.ends_with("Trailing notes after module\n"));
    }

    #[test]
    fn layered_01_bfs_minimizes_faults_then_hops_and_avoids_states() {
        // Graph:
        //   0 -> 1 (fault, action 1) -> 4 (fault, action 1)       : 2 faults, 2 hops
        //   0 -> 2 (normal, action 0) -> 3 (normal) -> 4 (fault) : 1 fault,  3 hops  <-- optimal!
        //   0 -> 5 (normal) -> 6 (normal) -> 7 (normal) -> 4 (normal) : 0 faults, 4 hops (if 6 not avoided)
        let edges = vec![
            (0, 1, 1), // e0: fault
            (1, 1, 4), // e1: fault
            (0, 0, 2), // e2: normal
            (2, 0, 3), // e3: normal
            (3, 1, 4), // e4: fault
            (0, 0, 5), // e5: normal
            (5, 0, 6), // e6: normal
            (6, 0, 7), // e7: normal
            (7, 0, 4), // e8: normal
        ];
        let mut out_edges = vec![vec![]; 8];
        for (eid, &(u, _, _)) in edges.iter().enumerate() {
            out_edges[u as usize].push(eid);
        }
        let is_fault = vec![false, true];

        // Without avoid: 0-fault 4-hop path beats 1-fault 3-hop and 2-fault 2-hop.
        let sp0 = shortest_paths_01(8, &[0], &edges, &out_edges, &[false; 8], &is_fault);
        assert_eq!(sp0.dist[4], (0, 4));

        // Avoid state 6: 0-fault path is blocked, so 1-fault 3-hop beats 2-fault 2-hop.
        let mut avoided = [false; 8];
        avoided[6] = true;
        let sp1 = shortest_paths_01(8, &[0], &edges, &out_edges, &avoided, &is_fault);
        assert_eq!(sp1.dist[4], (1, 3));
        let (init, path) = trace_edge_path(&sp1, 4);
        assert_eq!(init, 0);
        assert_eq!(path, vec![2, 3, 4]);
    }

    #[test]
    fn layered_01_bfs_handles_0_edge_diamond_hop_optimality() {
        // Ensures 0-fault edges are explored in BFS (shortest hops), never DFS!
        // 0 -> 1 -> 2 -> 4 (3 hops, 0 faults)
        // 0 -> 3 -> 4      (2 hops, 0 faults) <-- must win!
        let edges = vec![(0, 0, 1), (1, 0, 2), (2, 0, 4), (0, 0, 3), (3, 0, 4)];
        let mut out_edges = vec![vec![]; 5];
        for (eid, &(u, _, _)) in edges.iter().enumerate() {
            out_edges[u as usize].push(eid);
        }
        let sp = shortest_paths_01(5, &[0], &edges, &out_edges, &[false; 5], &[false]);
        assert_eq!(sp.dist[4], (0, 2));
        let (_, path) = trace_edge_path(&sp, 4);
        assert_eq!(path, vec![3, 4]);
    }

    #[test]
    fn layered_01_bfs_handles_stale_seed_relaxation_in_fault_layer() {
        // Layer 1 has two entries into state 5:
        //   0 -0-> 1 -0-> 2 -0-> 3 -fault-> 5  (1 fault, 4 hops) -> seed (4, 5)
        //   0 -fault-> 4 -0-> 5                (1 fault, 2 hops) -> seed (1, 4) -> bfs (2, 5)!
        // State 5 must end up at (1, 2) even though (1, 4) was also in next_seeds.
        let edges = vec![
            (0, 0, 1), // e0
            (1, 0, 2), // e1
            (2, 0, 3), // e2
            (3, 1, 5), // e3: fault (1, 4)
            (0, 1, 4), // e4: fault (1, 1)
            (4, 0, 5), // e5: normal from layer 1 -> (1, 2)
        ];
        let mut out_edges = vec![vec![]; 6];
        for (eid, &(u, _, _)) in edges.iter().enumerate() {
            out_edges[u as usize].push(eid);
        }
        let sp = shortest_paths_01(6, &[0], &edges, &out_edges, &[false; 6], &[false, true]);
        assert_eq!(sp.dist[5], (1, 2));
        let (_, path) = trace_edge_path(&sp, 5);
        assert_eq!(path, vec![4, 5]);
    }
}
