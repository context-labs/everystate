//! Deterministic interleaving and fault schedule export for DST harnesses
//! (turmoil, madsim, Go/TS simulators).
//!
//! `everystate schedule [options] SPEC[.tla]` builds the bounded reachable state graph once,
//! computes minimum-fault shortest paths (0-1 Dijkstra minimizing fault count first, then hops),
//! and selects a minimal covering set of deterministic schedules for the chosen target:
//!   - `actions`: cover every reachable action
//!   - `pairs`: cover every reachable consecutive action pair (A -> B)
//!   - `boundaries`: hit explored min/max values for integer variables and min/max cardinalities
//!     for set/sequence variables
use crate::cfg::parse_config;
use crate::checker::{CheckOptions, Checker, LnCheck, NoEvents};
use crate::cli::{basename, dirname, file_resolver, path_join, path_resolve, setup_error_json};
use crate::conform::{to_json, Json};
use crate::eval::StateRef;
use crate::host::HostRef;
use crate::intern::{err, Fail, R};
use crate::model::{build_model, Model};
use crate::value::{val_eq, Value};
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap};
use std::rc::Rc;

pub const USAGE: &str = concat!(
    "everystate schedule - export deterministic interleaving and fault schedules for DST\n\n",
    "Usage: everystate schedule [options] SPEC[.tla]\n\n",
    "Options:\n",
    "  -config FILE         TLC configuration file (default: SPEC.cfg)\n",
    "  -target TARGET       actions | pairs | boundaries (default: actions)\n",
    "  -faults A,B          comma-separated fault action names (tagged isFault:true, minimized)\n",
    "  -max-schedules N     cap number of exported schedules (default: 64)\n",
    "  -max-states N        cap BFS graph states (default: 200000; 0 = unlimited)\n",
    "  -max-depth N         cap BFS graph depth\n",
    "  -noinvariants        keep exploring even if the spec violates an INVARIANT\n",
    "  -json                emit structured JSON report\n",
    "  -h, -help            show this help\n\n",
    "Exit status: 0 success, 1 usage error, 10 assumption, 12 spec invariant violation,\n",
    "150 parse error, 151 config error.\n"
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Actions,
    Pairs,
    Boundaries,
}

impl Target {
    pub fn as_str(self) -> &'static str {
        match self {
            Target::Actions => "actions",
            Target::Pairs => "pairs",
            Target::Boundaries => "boundaries",
        }
    }
}

#[derive(Clone, Debug)]
pub struct ScheduleOptions {
    pub target: Target,
    pub faults: Vec<String>,
    pub max_schedules: usize,
    pub max_states: Option<usize>,
    pub max_depth: Option<u32>,
    pub no_invariants: bool,
}

impl Default for ScheduleOptions {
    fn default() -> Self {
        ScheduleOptions {
            target: Target::Actions,
            faults: vec![],
            max_schedules: 64,
            max_states: Some(200_000),
            max_depth: None,
            no_invariants: false,
        }
    }
}

#[derive(Clone)]
pub struct ScheduleStep {
    pub step: usize,
    pub action_idx: usize,
    pub is_fault: bool,
    pub state: StateRef,
}

#[derive(Clone)]
pub struct ExportedSchedule {
    pub id: String,
    pub goal: String,
    pub fault_count: usize,
    pub initial_state: StateRef,
    pub steps: Vec<ScheduleStep>,
}

pub struct ScheduleReport {
    pub spec: String,
    pub target: Target,
    pub explored_states: usize,
    pub complete: bool,
    pub covered: usize,
    pub total: usize,
    pub schedules: Vec<ExportedSchedule>,
    pub json: String,
    pub text: String,
}

fn state_to_json(model: &Model, s: &StateRef) -> Json {
    Json::Obj(
        model
            .vars
            .iter()
            .enumerate()
            .map(|(i, v)| (v.name.to_string(), to_json(&s.get(i))))
            .collect(),
    )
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

fn action_display_name(model: &Model, ai: usize) -> String {
    let a = &model.actions[ai];
    format!("{}{}", a.part_name(), a.part_params())
}

/// Maps each internal action index to a deduplicated observable `(action, params)` ID and label,
/// matching the exact `(action, params)` fields emitted in exported JSON schedules.
fn observable_action_ids(model: &Model) -> (Vec<usize>, Vec<String>) {
    let mut key_to_id: HashMap<String, usize> = HashMap::new();
    let mut obs_ids = Vec::with_capacity(model.actions.len());
    let mut labels: Vec<String> = vec![];
    for (ai, a) in model.actions.iter().enumerate() {
        let pvals = a.part_vals();
        let params_key = Json::Arr(pvals.iter().map(|(_, v)| to_json(v)).collect()).text();
        let key = format!("{}\0{}", a.part_name(), params_key);
        let oid = match key_to_id.get(&key) {
            Some(&id) => id,
            None => {
                let id = labels.len();
                key_to_id.insert(key, id);
                labels.push(action_display_name(model, ai));
                id
            }
        };
        obs_ids.push(oid);
    }
    (obs_ids, labels)
}

fn matches_fault_name(model: &Model, ai: usize, faults: &[String]) -> bool {
    if faults.is_empty() {
        return false;
    }
    let a = &model.actions[ai];
    let part = a.part_name();
    let full = format!("{}{}", part, a.part_params());
    let full_norm = strip_outer_ws(&full);
    faults
        .iter()
        .any(|f| f == part || f == &full || f == &a.name || strip_outer_ws(f) == full_norm)
}

struct Graph {
    states: usize,
    complete: bool,
    inits: Vec<u32>,
    /// Distinct directed labeled edges `(u, ai, v)`.
    edges: Vec<(u32, u32, u32)>,
    out_edges: Vec<Vec<usize>>,
    in_edges: Vec<Vec<usize>>,
    is_fault: Vec<bool>,
    /// Minimum `(fault_count, hop_count)` from any initial state to `u`.
    dist: Vec<Option<(usize, usize)>>,
    /// Edge id along the minimum-cost path to `u` (`None` for initial states).
    prev_edge: Vec<Option<usize>>,
}

impl Graph {
    fn build(model: &Model, ck: &Checker<'_>, faults: &[String]) -> Graph {
        let states = ck.states.len();
        let expanded = ck.head;
        let complete = !ck.truncated();
        let is_fault: Vec<bool> = (0..model.actions.len())
            .map(|ai| matches_fault_name(model, ai, faults))
            .collect();

        let mut edges: Vec<(u32, u32, u32)> = vec![];
        let mut edge_map: HashMap<(u32, u32, u32), usize> = HashMap::new();
        let mut out_edges: Vec<Vec<usize>> = vec![vec![]; states];
        let mut in_edges: Vec<Vec<usize>> = vec![vec![]; states];

        for u in 0..expanded {
            let tos = ck.steps.to(u);
            let acts = ck.steps.act(u);
            for (&v, &ai) in tos.iter().zip(acts.iter()) {
                if (ai as usize) >= model.actions.len() || (v as usize) >= states {
                    continue;
                }
                let key = (u as u32, ai, v);
                if let std::collections::hash_map::Entry::Vacant(ent) = edge_map.entry(key) {
                    let eid = edges.len();
                    ent.insert(eid);
                    edges.push(key);
                    out_edges[u].push(eid);
                    in_edges[v as usize].push(eid);
                }
            }
        }

        // Lexicographic Dijkstra minimizing (fault_count, hop_count) from all initial states.
        let mut dist: Vec<Option<(usize, usize)>> = vec![None; states];
        let mut prev_edge: Vec<Option<usize>> = vec![None; states];
        let mut heap: BinaryHeap<Reverse<(usize, usize, u32)>> = BinaryHeap::new();
        for &init_id in &ck.inits {
            if (init_id as usize) < states && dist[init_id as usize].is_none() {
                dist[init_id as usize] = Some((0, 0));
                heap.push(Reverse((0, 0, init_id)));
            }
        }
        while let Some(Reverse((fc, hops, u))) = heap.pop() {
            if dist[u as usize] != Some((fc, hops)) {
                continue;
            }
            for &eid in &out_edges[u as usize] {
                let (_, ai, v) = edges[eid];
                let nf = fc + usize::from(is_fault[ai as usize]);
                let nh = hops + 1;
                let better = match dist[v as usize] {
                    None => true,
                    Some((of, oh)) => (nf, nh) < (of, oh),
                };
                if better {
                    dist[v as usize] = Some((nf, nh));
                    prev_edge[v as usize] = Some(eid);
                    heap.push(Reverse((nf, nh, v)));
                }
            }
        }

        Graph {
            states,
            complete,
            inits: ck.inits.clone(),
            edges,
            out_edges,
            in_edges,
            is_fault,
            dist,
            prev_edge,
        }
    }

    fn path_edges_to(&self, target: u32) -> Option<(u32, Vec<usize>)> {
        self.dist[target as usize]?;
        let mut rev_edges: Vec<usize> = vec![];
        let mut cur = target;
        while let Some(eid) = self.prev_edge[cur as usize] {
            rev_edges.push(eid);
            cur = self.edges[eid].0;
        }
        rev_edges.reverse();
        Some((cur, rev_edges))
    }
}

fn same_state(a: &StateRef, b: &StateRef, nvars: usize) -> bool {
    for i in 0..nvars {
        if !matches!(val_eq(&a.get(i), &b.get(i)), Ok(true)) {
            return false;
        }
    }
    true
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

fn validate_schedule(
    model: &Model,
    ck: &mut Checker<'_>,
    init_state: &StateRef,
    steps: &[ScheduleStep],
) -> bool {
    ck.set_level(1);
    for c in &model.constraints {
        if !matches!(ck.eval_pred(c, init_state, None), Ok(true)) {
            return false;
        }
    }
    let mut cur = init_state;
    for (idx, st) in steps.iter().enumerate() {
        if !is_legal_concrete_step(model, ck, cur, st.action_idx, &st.state, (idx + 1) as u32) {
            return false;
        }
        cur = &st.state;
    }
    true
}

/// Strictly fallible concrete realization of an edge path.
/// Never substitutes an unrelated successor or stored representative transition on replay failure.
fn realize_path(
    model: &Model,
    ck: &mut Checker<'_>,
    graph: &Graph,
    init_sid: u32,
    path_edges: &[usize],
) -> Option<(StateRef, Vec<ScheduleStep>)> {
    let init_state = ck.state_at(init_sid as usize);
    let exact = model.view.is_none() && model.symmetry.is_none();
    let mut cur_state = init_state.clone();
    let mut steps = Vec::with_capacity(path_edges.len());

    for (idx, &eid) in path_edges.iter().enumerate() {
        let (_, ai, v) = graph.edges[eid];
        let ai_usize = ai as usize;
        let from_level = (idx + 1) as u32;
        let next_state = if exact {
            ck.state_at(v as usize)
        } else {
            let act_slice = model.actions.get(ai_usize..ai_usize + 1)?;
            let (mut succs, mut acts) = (vec![], vec![]);
            ck.set_level(from_level);
            ck.successors_for_actions(&cur_state, act_slice, &mut succs, &mut acts).ok()?;
            let mut chosen: Option<StateRef> = None;
            for t in &succs {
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
                        if !matches!(ck.eval_pred(c, &cur_state, Some(t)), Ok(true)) {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && matches!(ck.state_id_of(t), Ok(Some(id)) if id == v) {
                    chosen = Some(t.clone());
                    break;
                }
            }
            chosen?
        };

        steps.push(ScheduleStep {
            step: idx + 1,
            action_idx: ai_usize,
            is_fault: graph.is_fault[ai_usize],
            state: next_state.clone(),
        });
        cur_state = next_state;
    }

    Some((init_state, steps))
}

struct RealizedCandidate {
    goal: String,
    initial_state: StateRef,
    steps: Vec<ScheduleStep>,
    fault_count: usize,
    covers: BTreeSet<usize>,
}

/// Greedy set cover selecting at most `max_schedules` validated realized candidates maximizing
/// newly covered items, breaking ties by fewer faults, shorter length, then deterministic order.
fn greedy_set_cover(
    candidates: &[RealizedCandidate],
    total_items: usize,
    max_schedules: usize,
) -> (Vec<usize>, usize) {
    if total_items == 0 || max_schedules == 0 || candidates.is_empty() {
        return (vec![], 0);
    }
    let mut covered = vec![false; total_items];
    let mut covered_count = 0usize;
    let mut selected: Vec<usize> = vec![];
    let mut used = vec![false; candidates.len()];

    while covered_count < total_items && selected.len() < max_schedules {
        let mut best: Option<(usize, usize, usize, usize)> = None; // (gain, fault_count, len, idx)
        for (ci, cand) in candidates.iter().enumerate() {
            if used[ci] {
                continue;
            }
            let gain = cand.covers.iter().filter(|&&it| it < total_items && !covered[it]).count();
            if gain == 0 {
                continue;
            }
            let better = match best {
                None => true,
                Some((bg, bf, bl, bi)) => {
                    gain > bg
                        || (gain == bg
                            && (cand.fault_count < bf
                                || (cand.fault_count == bf
                                    && (cand.steps.len() < bl || (cand.steps.len() == bl && ci < bi)))))
                }
            };
            if better {
                best = Some((gain, cand.fault_count, cand.steps.len(), ci));
            }
        }
        let Some((gain, _, _, ci)) = best else {
            break;
        };
        used[ci] = true;
        selected.push(ci);
        for &it in &candidates[ci].covers {
            if it < total_items && !covered[it] {
                covered[it] = true;
            }
        }
        covered_count += gain;
    }

    (selected, covered_count)
}

fn build_action_candidates(model: &Model, ck: &mut Checker<'_>, graph: &Graph) -> (Vec<RealizedCandidate>, usize) {
    let (obs_act, obs_label) = observable_action_ids(model);
    let exact = model.view.is_none() && model.symmetry.is_none();
    // Map each reachable observable (action, params) ID to candidate (faults, len, eid).
    let mut act_cands: BTreeMap<usize, Vec<(usize, usize, usize)>> = BTreeMap::new();
    for (eid, &(u, ai, _)) in graph.edges.iter().enumerate() {
        let Some((fc, hops)) = graph.dist[u as usize] else {
            continue;
        };
        let ai_u = ai as usize;
        let oid = obs_act[ai_u];
        let nf = fc + usize::from(graph.is_fault[ai_u]);
        let nh = hops + 1;
        let entry = act_cands.entry(oid).or_default();
        if exact {
            if entry.first().is_none_or(|&(bf, bl, _)| (nf, nh) < (bf, bl)) {
                entry.clear();
                entry.push((nf, nh, eid));
            }
        } else {
            entry.push((nf, nh, eid));
        }
    }

    let reachable_actions: Vec<usize> = act_cands.keys().copied().collect();
    let item_of_action: HashMap<usize, usize> = reachable_actions
        .iter()
        .enumerate()
        .map(|(item, &oid)| (oid, item))
        .collect();

    let mut candidates = Vec::with_capacity(reachable_actions.len());
    for &oid in &reachable_actions {
        let mut options = act_cands.remove(&oid).unwrap_or_default();
        options.sort_unstable();
        for (_, _, eid) in options {
            let u = graph.edges[eid].0;
            let Some((init_sid, mut edges)) = graph.path_edges_to(u) else {
                continue;
            };
            edges.push(eid);
            let Some((initial_state, steps)) = realize_path(model, ck, graph, init_sid, &edges) else {
                continue;
            };
            if !validate_schedule(model, ck, &initial_state, &steps) {
                continue;
            }
            let fault_count = steps.iter().filter(|s| s.is_fault).count();
            let mut covers = BTreeSet::new();
            for st in &steps {
                if let Some(&item) = item_of_action.get(&obs_act[st.action_idx]) {
                    covers.insert(item);
                }
            }
            candidates.push(RealizedCandidate {
                goal: format!("action:{}", obs_label[oid]),
                initial_state,
                steps,
                fault_count,
                covers,
            });
            break;
        }
    }

    (candidates, reachable_actions.len())
}

fn build_pair_candidates(model: &Model, ck: &mut Checker<'_>, graph: &Graph) -> (Vec<RealizedCandidate>, usize) {
    // Key pairs by observable (action, params) IDs so duplicate internal action definitions
    // (e.g. an action appearing in multiple disjuncts) do not inflate reported pair coverage.
    let (obs_act, obs_label) = observable_action_ids(model);
    let exact = model.view.is_none() && model.symmetry.is_none();
    let mut pair_cands: BTreeMap<(usize, usize), Vec<(usize, usize, usize, usize)>> = BTreeMap::new();
    for v in 0..graph.states {
        if graph.in_edges[v].is_empty() || graph.out_edges[v].is_empty() {
            continue;
        }
        let mut best_in: BTreeMap<usize, (usize, usize, usize)> = BTreeMap::new();
        for &e1 in &graph.in_edges[v] {
            let (u, a1, _) = graph.edges[e1];
            let Some((fc, hops)) = graph.dist[u as usize] else {
                continue;
            };
            let a1_u = a1 as usize;
            let oa1 = obs_act[a1_u];
            let nf = fc + usize::from(graph.is_fault[a1_u]);
            let nh = hops + 1;
            let replace = match best_in.get(&oa1) {
                None => true,
                Some(&(bf, bl, _)) => (nf, nh) < (bf, bl),
            };
            if replace {
                best_in.insert(oa1, (nf, nh, e1));
            }
        }
        let mut out_by_act: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for &e2 in &graph.out_edges[v] {
            let oa2 = obs_act[graph.edges[e2].1 as usize];
            let entry = out_by_act.entry(oa2).or_default();
            if exact {
                if entry.is_empty() {
                    entry.push(e2);
                }
            } else {
                entry.push(e2);
            }
        }
        for (&oa1, &(f1, h1, e1)) in &best_in {
            for (&oa2, e2s) in &out_by_act {
                let key = (oa1, oa2);
                if exact {
                    let a2_u = graph.edges[e2s[0]].1 as usize;
                    let nf = f1 + usize::from(graph.is_fault[a2_u]);
                    let nh = h1 + 1;
                    let entry = pair_cands.entry(key).or_default();
                    let replace = entry.first().is_none_or(|&(bf, bl, _, _)| (nf, nh) < (bf, bl));
                    if replace {
                        entry.clear();
                        entry.push((nf, nh, e1, e2s[0]));
                    }
                } else {
                    let entry = pair_cands.entry(key).or_default();
                    for &e2 in e2s {
                        let a2_u = graph.edges[e2].1 as usize;
                        let nf = f1 + usize::from(graph.is_fault[a2_u]);
                        let nh = h1 + 1;
                        entry.push((nf, nh, e1, e2));
                    }
                }
            }
        }
    }

    let pairs: Vec<(usize, usize)> = pair_cands.keys().copied().collect();
    let item_of_pair: HashMap<(usize, usize), usize> = pairs
        .iter()
        .enumerate()
        .map(|(item, &pair)| (pair, item))
        .collect();

    let mut candidates = Vec::with_capacity(pairs.len());
    for &pair in &pairs {
        let mut options = pair_cands.remove(&pair).unwrap_or_default();
        options.sort_unstable();
        for (_, _, e1, e2) in options {
            let u = graph.edges[e1].0;
            let Some((init_sid, mut edges)) = graph.path_edges_to(u) else {
                continue;
            };
            edges.push(e1);
            edges.push(e2);
            let Some((initial_state, steps)) = realize_path(model, ck, graph, init_sid, &edges) else {
                continue;
            };
            if !validate_schedule(model, ck, &initial_state, &steps) {
                continue;
            }
            let fault_count = steps.iter().filter(|s| s.is_fault).count();
            let mut covers = BTreeSet::new();
            for w in steps.windows(2) {
                let p = (obs_act[w[0].action_idx], obs_act[w[1].action_idx]);
                if let Some(&item) = item_of_pair.get(&p) {
                    covers.insert(item);
                }
            }
            candidates.push(RealizedCandidate {
                goal: format!("pair:{}->{}", obs_label[pair.0], obs_label[pair.1]),
                initial_state,
                steps,
                fault_count,
                covers,
            });
            break;
        }
    }

    (candidates, pairs.len())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BoundaryKind {
    IntMin,
    IntMax,
    CardMin,
    CardMax,
}

struct BoundaryGoal {
    var_idx: usize,
    kind: BoundaryKind,
    val: i64,
    target_sid: u32,
    label: String,
}

fn value_int(v: &Value) -> Option<i64> {
    match v {
        Value::Int(i) => Some(*i),
        _ => None,
    }
}

fn value_card(v: &Value) -> Option<i64> {
    match v {
        Value::Tuple(t) => Some(t.len() as i64),
        Value::Set(s) if s.enumerable() => s.size().ok(),
        _ => None,
    }
}

fn state_hits_boundary(st: &StateRef, g: &BoundaryGoal) -> bool {
    let v = st.get(g.var_idx);
    match g.kind {
        BoundaryKind::IntMin | BoundaryKind::IntMax => value_int(&v) == Some(g.val),
        BoundaryKind::CardMin | BoundaryKind::CardMax => value_card(&v) == Some(g.val),
    }
}

fn build_boundary_candidates(model: &Model, ck: &mut Checker<'_>, graph: &Graph) -> (Vec<RealizedCandidate>, usize) {
    let nvars = model.vars.len();
    let mut int_min: Vec<Option<(i64, usize, usize, u32)>> = vec![None; nvars]; // (val, faults, hops, sid)
    let mut int_max: Vec<Option<(i64, usize, usize, u32)>> = vec![None; nvars];
    let mut card_min: Vec<Option<(i64, usize, usize, u32)>> = vec![None; nvars];
    let mut card_max: Vec<Option<(i64, usize, usize, u32)>> = vec![None; nvars];

    for sid in 0..graph.states {
        let Some((fc, hops)) = graph.dist[sid] else {
            continue;
        };
        let st = ck.state_at(sid);
        let sid_u32 = sid as u32;
        for vi in 0..nvars {
            let v = st.get(vi);
            if let Some(n) = value_int(&v) {
                let take_min = match int_min[vi] {
                    None => true,
                    Some((bv, bf, bh, _)) => n < bv || (n == bv && (fc, hops) < (bf, bh)),
                };
                if take_min {
                    int_min[vi] = Some((n, fc, hops, sid_u32));
                }
                let take_max = match int_max[vi] {
                    None => true,
                    Some((bv, bf, bh, _)) => n > bv || (n == bv && (fc, hops) < (bf, bh)),
                };
                if take_max {
                    int_max[vi] = Some((n, fc, hops, sid_u32));
                }
            }
            if let Some(c) = value_card(&v) {
                let take_min = match card_min[vi] {
                    None => true,
                    Some((bv, bf, bh, _)) => c < bv || (c == bv && (fc, hops) < (bf, bh)),
                };
                if take_min {
                    card_min[vi] = Some((c, fc, hops, sid_u32));
                }
                let take_max = match card_max[vi] {
                    None => true,
                    Some((bv, bf, bh, _)) => c > bv || (c == bv && (fc, hops) < (bf, bh)),
                };
                if take_max {
                    card_max[vi] = Some((c, fc, hops, sid_u32));
                }
            }
        }
    }

    let mut goals: Vec<BoundaryGoal> = vec![];
    for vi in 0..nvars {
        let vname = model.vars[vi].name.to_string();
        if let Some((min_v, _, _, min_sid)) = int_min[vi] {
            goals.push(BoundaryGoal {
                var_idx: vi,
                kind: BoundaryKind::IntMin,
                val: min_v,
                target_sid: min_sid,
                label: format!("boundary:{}:min={}", vname, min_v),
            });
            if let Some((max_v, _, _, max_sid)) = int_max[vi] {
                if max_v != min_v {
                    goals.push(BoundaryGoal {
                        var_idx: vi,
                        kind: BoundaryKind::IntMax,
                        val: max_v,
                        target_sid: max_sid,
                        label: format!("boundary:{}:max={}", vname, max_v),
                    });
                }
            }
        }
        if let Some((min_c, _, _, min_sid)) = card_min[vi] {
            goals.push(BoundaryGoal {
                var_idx: vi,
                kind: BoundaryKind::CardMin,
                val: min_c,
                target_sid: min_sid,
                label: format!("boundary:{}:min_len={}", vname, min_c),
            });
            if let Some((max_c, _, _, max_sid)) = card_max[vi] {
                if max_c != min_c {
                    goals.push(BoundaryGoal {
                        var_idx: vi,
                        kind: BoundaryKind::CardMax,
                        val: max_c,
                        target_sid: max_sid,
                        label: format!("boundary:{}:max_len={}", vname, max_c),
                    });
                }
            }
        }
    }

    let mut candidates = Vec::with_capacity(goals.len());
    for g in &goals {
        let Some((init_sid, edges)) = graph.path_edges_to(g.target_sid) else {
            continue;
        };
        let Some((initial_state, steps)) = realize_path(model, ck, graph, init_sid, &edges) else {
            continue;
        };
        if !validate_schedule(model, ck, &initial_state, &steps) {
            continue;
        }
        let fault_count = steps.iter().filter(|s| s.is_fault).count();
        let mut covers = BTreeSet::new();
        for (gi, bg) in goals.iter().enumerate() {
            if state_hits_boundary(&initial_state, bg)
                || steps.iter().any(|st| state_hits_boundary(&st.state, bg))
            {
                covers.insert(gi);
            }
        }
        candidates.push(RealizedCandidate {
            goal: g.label.clone(),
            initial_state,
            steps,
            fault_count,
            covers,
        });
    }

    (candidates, goals.len())
}

pub fn generate_schedules(model: &Model, opts: &ScheduleOptions) -> R<ScheduleReport> {
    let mut ck = Checker::new(
        model,
        CheckOptions {
            check_deadlock: false,
            record_graph: true,
            lncheck: LnCheck::Off,
            par: None,
            store: None,
            coverage: false,
            analyze: false,
        },
    );
    ck.set_limits(opts.max_states, opts.max_depth);
    if opts.no_invariants {
        ck.skip_invariants();
    }
    let res = ck.run(&mut NoEvents);
    match res.status {
        "ok" => {}
        "assumption" => {
            return Err(Box::new(Fail::Check {
                status: "assumption",
                message: res.message.unwrap_or_else(|| "Assumption violated.".into()),
            }));
        }
        "invariant" | "invariant-init" => {
            let name = res.name.unwrap_or_else(|| "INVARIANT".into());
            return Err(Box::new(Fail::Check {
                status: "invariant",
                message: format!(
                    "Invariant {} is violated by the specification (pass -noinvariants to export schedules anyway).",
                    name
                ),
            }));
        }
        other => {
            return Err(Box::new(Fail::Check {
                status: other,
                message: res.message.unwrap_or_else(|| format!("Model check stopped with status {}.", other)),
            }));
        }
    }

    let graph = Graph::build(model, &ck, &opts.faults);
    let _ = &graph.inits;

    let (candidates, total) = match opts.target {
        Target::Actions => build_action_candidates(model, &mut ck, &graph),
        Target::Pairs => build_pair_candidates(model, &mut ck, &graph),
        Target::Boundaries => build_boundary_candidates(model, &mut ck, &graph),
    };

    let (selected, _greedy_covered) = greedy_set_cover(&candidates, total, opts.max_schedules);
    let mut schedules = Vec::with_capacity(selected.len());
    let mut covered_items: BTreeSet<usize> = BTreeSet::new();
    for (idx, &ci) in selected.iter().enumerate() {
        let cand = &candidates[ci];
        for &it in &cand.covers {
            if it < total {
                covered_items.insert(it);
            }
        }
        schedules.push(ExportedSchedule {
            id: format!("sched-{}", idx + 1),
            goal: cand.goal.clone(),
            fault_count: cand.fault_count,
            initial_state: cand.initial_state.clone(),
            steps: cand.steps.clone(),
        });
    }
    let covered = covered_items.len();

    let json = format_report_json(model, opts.target, graph.states, graph.complete, covered, total, &schedules);
    let text = format_report_text(model, opts.target, graph.states, graph.complete, covered, total, &schedules);

    Ok(ScheduleReport {
        spec: model.root_name.clone(),
        target: opts.target,
        explored_states: graph.states,
        complete: graph.complete,
        covered,
        total,
        schedules,
        json,
        text,
    })
}

fn format_report_json(
    model: &Model,
    target: Target,
    explored_states: usize,
    complete: bool,
    covered: usize,
    total: usize,
    schedules: &[ExportedSchedule],
) -> String {
    let sched_arr: Vec<Json> = schedules
        .iter()
        .map(|s| {
            let step_arr: Vec<Json> = s
                .steps
                .iter()
                .map(|st| {
                    let a = &model.actions[st.action_idx];
                    let mut fields: Vec<(String, Json)> = vec![
                        ("step".into(), Json::Int(st.step as i64)),
                        ("action".into(), Json::Str(a.part_name().to_string())),
                    ];
                    let pvals = a.part_vals();
                    if !pvals.is_empty() {
                        fields.push((
                            "params".into(),
                            Json::Arr(pvals.iter().map(|(_, v)| to_json(v)).collect()),
                        ));
                    }
                    fields.push(("isFault".into(), Json::Bool(st.is_fault)));
                    fields.push(("expectedState".into(), state_to_json(model, &st.state)));
                    Json::Obj(fields)
                })
                .collect();
            Json::Obj(vec![
                ("id".into(), Json::Str(s.id.clone())),
                ("goal".into(), Json::Str(s.goal.clone())),
                ("faultCount".into(), Json::Int(s.fault_count as i64)),
                ("length".into(), Json::Int(s.steps.len() as i64)),
                ("initialState".into(), state_to_json(model, &s.initial_state)),
                ("steps".into(), Json::Arr(step_arr)),
            ])
        })
        .collect();

    Json::Obj(vec![
        ("spec".into(), Json::Str(model.root_name.clone())),
        ("target".into(), Json::Str(target.as_str().into())),
        ("exploredStates".into(), Json::Int(explored_states as i64)),
        ("complete".into(), Json::Bool(complete)),
        (
            "coverage".into(),
            Json::Obj(vec![
                ("covered".into(), Json::Int(covered as i64)),
                ("total".into(), Json::Int(total as i64)),
            ]),
        ),
        ("schedules".into(), Json::Arr(sched_arr)),
    ])
    .text()
}

fn format_report_text(
    model: &Model,
    target: Target,
    explored_states: usize,
    complete: bool,
    covered: usize,
    total: usize,
    schedules: &[ExportedSchedule],
) -> String {
    let mut out = String::new();
    out += &format!(
        "everystate schedule: {} (target={}, states={}, complete={})\n",
        model.root_name,
        target.as_str(),
        explored_states,
        complete
    );
    out += &format!(
        "Coverage: {}/{} targets covered across {} schedule(s)\n",
        covered,
        total,
        schedules.len()
    );
    for s in schedules {
        let seq: Vec<String> = s
            .steps
            .iter()
            .map(|st| {
                let nm = action_display_name(model, st.action_idx);
                if st.is_fault { format!("{}[fault]", nm) } else { nm }
            })
            .collect();
        out += &format!(
            "  {} (len={}, faults={}, goal={}): {}\n",
            s.id,
            s.steps.len(),
            s.fault_count,
            s.goal,
            if seq.is_empty() { "<init>".to_string() } else { seq.join(" -> ") }
        );
    }
    out
}

pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut config: Option<String> = None;
    let mut spec: Option<String> = None;
    let mut json = false;
    let mut opts = ScheduleOptions::default();

    let usage_error = |is_json: bool, msg: &str| -> i32 {
        if is_json {
            host.print(&format!("{{\"status\":\"error\",\"message\":{}}}\n", Json::Str(msg.into()).text()));
        } else {
            host.print(&format!("Error: {}\n{}", msg, USAGE));
        }
        1
    };

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        let mut number = |flag: &str| -> Result<u64, String> {
            i += 1;
            match argv.get(i).and_then(|s| s.parse::<u64>().ok()) {
                Some(n) => Ok(n),
                None => Err(format!("{} expects a nonnegative integer", flag)),
            }
        };
        match a {
            "-config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => config = Some(v.clone()),
                    None => return usage_error(json, "-config needs a file path"),
                }
            }
            "-target" => {
                i += 1;
                match argv.get(i).map(|s| s.as_str()) {
                    Some("actions") => opts.target = Target::Actions,
                    Some("pairs") => opts.target = Target::Pairs,
                    Some("boundaries") => opts.target = Target::Boundaries,
                    _ => return usage_error(json, "-target must be actions, pairs, or boundaries"),
                }
            }
            "-faults" => {
                i += 1;
                match argv.get(i) {
                    Some(list) => {
                        for item in parse_fault_list(list) {
                            if !opts.faults.iter().any(|x| x == &item) {
                                opts.faults.push(item);
                            }
                        }
                    }
                    None => return usage_error(json, "-faults needs a comma-separated list of action names"),
                }
            }
            "-max-schedules" => match number("-max-schedules") {
                Ok(n) => opts.max_schedules = n as usize,
                Err(m) => return usage_error(json, &m),
            },
            "-max-states" => match number("-max-states") {
                Ok(0) => opts.max_states = None,
                Ok(n) => opts.max_states = Some(n as usize),
                Err(m) => return usage_error(json, &m),
            },
            "-max-depth" => match number("-max-depth") {
                Ok(n) => opts.max_depth = Some(n as u32),
                Err(m) => return usage_error(json, &m),
            },
            "-noinvariants" => opts.no_invariants = true,
            "-json" => json = true,
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            _ if a.starts_with('-') => return usage_error(json, &format!("unknown option {}", a)),
            _ => {
                if spec.is_none() {
                    spec = Some(a.to_string());
                } else {
                    return usage_error(json, &format!("unexpected argument {}", a));
                }
            }
        }
        i += 1;
    }

    let spec = match spec {
        Some(s) => s,
        None => return usage_error(json, "Missing input TLA+ module."),
    };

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
    let resolve = file_resolver(host.clone(), libs, Rc::new(RefCell::new(vec![])));
    let setup: R<Model> = (|| {
        if !host.exists(&cfg_path) {
            return err(
                "config",
                format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path),
            );
        }
        let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
        let mut cfg = parse_config(&text)?;
        // Explore exact concrete states for schedule synthesis so lossy VIEW or SYMMETRY
        // reductions cannot invent impossible action pairs or hide reachable transitions.
        cfg.view = None;
        cfg.symmetry = None;
        build_model(&root_name, resolve, &cfg, host.clone())
    })();

    let model = match setup {
        Ok(m) => m,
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
                    if code == 151 {
                        "The configuration could not be read."
                    } else {
                        "Parsing or semantic analysis failed."
                    }
                ));
            }
            return code;
        }
    };

    match generate_schedules(&model, &opts) {
        Ok(rep) => {
            if json {
                host.print(&format!("{}\n", rep.json));
            } else {
                host.print(&rep.text);
            }
            0
        }
        Err(e) => {
            let code = match &*e {
                Fail::Check { status: "assumption", .. } => 10,
                Fail::Check { status: "invariant", .. } => 12,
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
    use crate::host::NullHost;

    fn build_mem_model(spec_name: &str, tla: &str, cfg_text: &str) -> Model {
        let target = spec_name.to_string();
        let src = tla.to_string();
        let host: HostRef = Rc::new(NullHost);
        let cfg = parse_config(cfg_text).expect("valid cfg");
        let resolve: crate::modules::SourceResolver =
            Box::new(move |name: &str| if name == target { Some(src.clone()) } else { None });
        build_model(spec_name, resolve, &cfg, host).expect("valid model")
    }

    #[test]
    fn view_enabled_model_never_emits_impossible_pair_schedules() {
        let tla = r#"---- MODULE ViewPair ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Flip == x = 0 /\ y = 0 /\ x' = 0 /\ y' = 1
Step == x = 0 /\ x' = 1 /\ y' = y
End  == x = 1 /\ x' = 2 /\ y' = y
Next == Flip \/ Step \/ End
V == x
====
"#;
        let cfg = "INIT Init\nNEXT Next\nVIEW V\n";
        let model = build_mem_model("ViewPair", tla, cfg);
        assert!(model.view.is_some());

        let opts = ScheduleOptions {
            target: Target::Pairs,
            max_schedules: 20,
            ..ScheduleOptions::default()
        };
        let rep = generate_schedules(&model, &opts).expect("schedule generation succeeds");

        // Under VIEW V, Flip looks like a self-loop x=0 -> x=0 so the quotient graph has
        // pair (Flip, Flip), which is concretely impossible because Flip requires y=0 and sets y=1,
        // while (Flip, Step) and (Step, End) remain concretely realizable.
        assert!(!rep.schedules.is_empty());
        let mut saw_step_end = false;
        let mut saw_flip_step = false;
        for s in &rep.schedules {
            let names: Vec<String> = s
                .steps
                .iter()
                .map(|st| action_display_name(&model, st.action_idx))
                .collect();
            for win in names.windows(2) {
                assert!(
                    !(win[0] == "Flip" && win[1] == "Flip"),
                    "emitted impossible Flip -> Flip schedule: {:?}",
                    names
                );
                if win[0] == "Step" && win[1] == "End" {
                    saw_step_end = true;
                }
                if win[0] == "Flip" && win[1] == "Step" {
                    saw_flip_step = true;
                }
            }
        }
        assert!(saw_step_end, "expected realizable Step -> End pair");
        assert!(saw_flip_step, "expected realizable Flip -> Step pair");
        // Reported coverage must be strictly less than total because (Flip, Flip) was unrealizable.
        assert_eq!(rep.total, 3);
        assert_eq!(rep.covered, 2);
    }

    #[test]
    fn parse_fault_list_respects_balanced_delimiters() {
        let parsed = parse_fault_list(
            r#"Send(1,2), Recv([src |-> 1, dst |-> 2, vc |-> <<1, 0>>]), Move({1, 2}, "a,b"), Crash"#,
        );
        assert_eq!(
            parsed,
            vec![
                "Send(1,2)",
                "Recv([src |-> 1, dst |-> 2, vc |-> <<1, 0>>])",
                r#"Move({1, 2}, "a,b")"#,
                "Crash",
            ]
        );
    }
}
