//! Multi-trace test suite auditing against a TLA+ specification.
//!
//! `everystate audit [options] SPEC[.tla]` builds the spec's reachable state graph once and audits
//! a suite of recorded test traces (JSONL / JSON) for:
//!   1. Dead / impossible-state / vacuous tests (and dead unreachable spec actions)
//!   2. Exact `may`/`must` behavioral coverage and sound subsumption set cover (redundant tests)
//!   3. Coverage gaps with synthesized minimal `conform`-compatible witness traces
//!   4. Spec-level AST mutation testing (`-mutate`) with separated positive/negative kill scores
use crate::ast::{Bound, DefNode, E, InstNode, K, LetDef, N, Node, Wrap};
use crate::cfg::parse_config;
use crate::checker::{CheckOptions, Checker, LnCheck, NoEvents};
use crate::cli::{basename, dirname, file_resolver, path_join, path_resolve, setup_error_json};
use crate::conform::{
    ACT_INIT, ACT_STUTTER, ConformOptions, EXIT_LIMIT, EXIT_MISMATCH, EXIT_TRACE_ERROR,
    Json, NONE, Observation, Report, TraceAnalysis, analyze_trace_with_checker, check_obs_with_actions,
    matches, parse_json, report_json, to_json,
};
use crate::eval::StateRef;
use crate::host::HostRef;
use crate::intern::{Fail, Loc, R, err, name_str};
use crate::model::{Action, Model, build_model};
use crate::value::Hasher;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

// ---------------------------------------------------------------------------------------------
// CLI options & usage
// ---------------------------------------------------------------------------------------------

pub const USAGE: &str = concat!(
    "everystate audit - audit a suite of test traces against a TLA+ spec\n\n",
    "Usage: everystate audit [options] SPEC[.tla]\n\n",
    "Inputs (repeatable; omit all traces to synthesize a covering test suite from scratch):\n",
    "  -trace [ID=]FILE       conforming (positive) trace JSONL/JSON; repeatable\n",
    "  -traces PATH           directory of *.jsonl/*.json files or @manifest.json\n",
    "  -negative-trace [ID=]FILE  expected-mismatch (negative) trace; repeatable\n",
    "  -config FILE           TLC configuration file (default: SPEC.cfg)\n\n",
    "Conform & state-graph options:\n",
    "  -hidden N              unlogged steps allowed before each observation (default 0)\n",
    "  -stutter               allow actionless snapshots without a step\n",
    "  -limit N               max conform candidate states per observation (default 100000)\n",
    "  -noconstraints         ignore CONSTRAINT / ACTION_CONSTRAINT\n",
    "  -noinvariants          keep building state graph even if spec violates an INVARIANT\n",
    "  -max-states N          cap BFS graph states (default 200000)\n",
    "  -max-depth N           cap BFS graph depth\n\n",
    "Audit phases & output:\n",
    "  -checks LIST           comma list: dead,redundant,coverage,mutation (default: dead,redundant,coverage)\n",
    "  -granularity LEVEL     actions | transitions | pairs (default: transitions)\n",
    "  -attribution MODE      must | may (default: must)\n",
    "  -witnesses N           max synthesized witness traces for coverage gaps (default 50; 0 disables)\n",
    "  -witness-dir DIR       write synthesized witnesses as conform-ready JSONL files\n",
    "  -consolidate           chain uncovered outgoing edges into fewer witness traces\n",
    "  -max-witness-len N     max length of a consolidated witness trace (default 32)\n",
    "  -mutate                enable spec-level AST mutation testing (adds mutation to -checks)\n",
    "  -mutants OPS           comma list: action-drop,effect-unchanged,effect-op,guard-negate,guard-boundary,guard-drop\n",
    "  -max-mutants N         cap generated mutants (default 200)\n",
    "  -check-equiv           filter equivalent mutants on reachable graph (auto when graphComplete && states<=20000)\n",
    "  -no-check-equiv        disable equivalent-mutant filtering\n",
    "  -json                  print a single JSON report object\n\n",
    "Exit status: 0 clean, 20 dead test(s) found, 21 trace error, 22 conform limit hit,\n",
    "10 assumption, 12 spec invariant violation, 150 parse error, 151 config error.\n"
);

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Granularity {
    Actions,
    Transitions,
    Pairs,
}

impl Granularity {
    fn as_str(self) -> &'static str {
        match self {
            Granularity::Actions => "actions",
            Granularity::Transitions => "transitions",
            Granularity::Pairs => "pairs",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Attribution {
    Must,
    May,
}

impl Attribution {
    fn as_str(self) -> &'static str {
        match self {
            Attribution::Must => "must",
            Attribution::May => "may",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TraceKind {
    Positive,
    Negative,
}

impl TraceKind {
    fn as_str(self) -> &'static str {
        match self {
            TraceKind::Positive => "positive",
            TraceKind::Negative => "negative",
        }
    }
}

#[derive(Clone)]
pub struct TraceInput {
    pub id: String,
    pub path: String,
    pub kind: TraceKind,
    pub content: Result<String, String>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum MutOp {
    ActionDrop,
    EffectUnchanged,
    EffectOp,
    GuardNegate,
    GuardBoundary,
    GuardDrop,
}

impl MutOp {
    fn as_str(self) -> &'static str {
        match self {
            MutOp::ActionDrop => "action-drop",
            MutOp::EffectUnchanged => "effect-unchanged",
            MutOp::EffectOp => "effect-op",
            MutOp::GuardNegate => "guard-negate",
            MutOp::GuardBoundary => "guard-boundary",
            MutOp::GuardDrop => "guard-drop",
        }
    }
    fn all() -> Vec<MutOp> {
        vec![
            MutOp::ActionDrop,
            MutOp::EffectUnchanged,
            MutOp::EffectOp,
            MutOp::GuardNegate,
            MutOp::GuardBoundary,
            MutOp::GuardDrop,
        ]
    }
}

#[derive(Clone)]
pub struct AuditOptions {
    pub conform: ConformOptions,
    pub no_invariants: bool,
    pub max_states: Option<usize>,
    pub max_depth: Option<u32>,
    pub check_dead: bool,
    pub check_redundant: bool,
    pub check_coverage: bool,
    pub check_mutation: bool,
    pub granularity: Granularity,
    pub attribution: Attribution,
    pub max_witnesses: usize,
    pub witness_dir: Option<String>,
    pub consolidate: bool,
    pub max_witness_len: usize,
    pub mutant_ops: Vec<MutOp>,
    pub max_mutants: usize,
    pub check_equiv: Option<bool>,
}

impl Default for AuditOptions {
    fn default() -> Self {
        AuditOptions {
            conform: ConformOptions::default(),
            no_invariants: false,
            max_states: Some(200_000),
            max_depth: None,
            check_dead: true,
            check_redundant: true,
            check_coverage: true,
            check_mutation: false,
            granularity: Granularity::Transitions,
            attribution: Attribution::Must,
            max_witnesses: 50,
            witness_dir: None,
            consolidate: false,
            max_witness_len: 32,
            mutant_ops: MutOp::all(),
            max_mutants: 200,
            check_equiv: None,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Stage 0: Reachable state graph index
// ---------------------------------------------------------------------------------------------

const MAX_EXACT_EDGE_PAIRS: usize = 2_000_000;

struct CoverageGraph {
    complete: bool,
    states: usize,
    expanded: usize,
    initial_states: usize,
    depth: u32,
    state_equivalence: &'static str,
    actions_total: usize,
    action_names: Vec<String>,
    action_to_part: Vec<usize>,
    reachable_actions: Vec<bool>,
    reachable_parts: Vec<bool>,
    terminal_states: Vec<u32>,
    /// Distinct directed labeled edges `(u, act, v)`.
    edges: Vec<(u32, u32, u32)>,
    edge_map: HashMap<(u32, u32, u32), usize>,
    out_edges: Vec<Vec<usize>>,
    /// Reachable action bigrams `(a1, a2)`.
    bigrams: Vec<(u32, u32)>,
    bigram_map: HashMap<(u32, u32), usize>,
    /// Optional exact 2-step edge pairs `(e1, e2)` when granularity == Pairs and within cap.
    edge_pairs: Option<Vec<(usize, usize)>>,
    edge_pair_map: HashMap<(usize, usize), usize>,
    pairs_fallback_note: Option<String>,
}

impl CoverageGraph {
    fn build(model: &Model, ck: &Checker<'_>, want_pairs: bool) -> CoverageGraph {
        let states = ck.states.len();
        let expanded = ck.head;
        let complete = !ck.truncated();
        let state_equivalence = match (model.view.is_some(), model.symmetry.is_some()) {
            (true, true) => "view+symmetry",
            (true, false) => "view",
            (false, true) => "symmetry",
            (false, false) => "exact",
        };
        let actions_total = model.actions.len();
        let action_names: Vec<String> = model.actions.iter().map(|a| format!("{}{}", a.part_name(), a.part_params())).collect();
        let mut part_names: Vec<String> = vec![];
        let mut part_index: HashMap<String, usize> = HashMap::new();
        let mut action_to_part: Vec<usize> = Vec::with_capacity(actions_total);
        for a in &model.actions {
            let pn = a.part_name().to_string();
            let idx = match part_index.get(&pn) {
                Some(&i) => i,
                None => {
                    let i = part_names.len();
                    part_names.push(pn.clone());
                    part_index.insert(pn, i);
                    i
                }
            };
            action_to_part.push(idx);
        }

        let mut reachable_actions = vec![false; actions_total];
        let mut reachable_parts = vec![false; part_names.len()];
        let mut terminal_states: Vec<u32> = vec![];
        let mut edges: Vec<(u32, u32, u32)> = vec![];
        let mut edge_map: HashMap<(u32, u32, u32), usize> = HashMap::new();
        let mut out_edges: Vec<Vec<usize>> = vec![vec![]; states];
        let mut in_actions: Vec<Vec<u32>> = vec![vec![]; states];
        let mut in_edges_cnt: Vec<usize> = vec![0; states];

        for u in 0..expanded {
            let tos = ck.steps.to(u);
            let acts = ck.steps.act(u);
            if tos.is_empty() {
                terminal_states.push(u as u32);
                continue;
            }
            for (&v, &ai) in tos.iter().zip(acts.iter()) {
                if (ai as usize) < actions_total {
                    reachable_actions[ai as usize] = true;
                    reachable_parts[action_to_part[ai as usize]] = true;
                }
                let key = (u as u32, ai, v);
                if let std::collections::hash_map::Entry::Vacant(ent) = edge_map.entry(key) {
                    let eid = edges.len();
                    ent.insert(eid);
                    edges.push(key);
                    out_edges[u].push(eid);
                    if (v as usize) < states {
                        in_edges_cnt[v as usize] += 1;
                        if !in_actions[v as usize].contains(&ai) {
                            in_actions[v as usize].push(ai);
                        }
                    }
                }
            }
        }

        // Action bigrams (a1, a2) where u -a1-> v -a2-> w.
        let mut bigrams: Vec<(u32, u32)> = vec![];
        let mut bigram_map: HashMap<(u32, u32), usize> = HashMap::new();
        for v in 0..states {
            if in_actions[v].is_empty() || out_edges[v].is_empty() {
                continue;
            }
            let mut out_acts: Vec<u32> = vec![];
            for &eid in &out_edges[v] {
                let a2 = edges[eid].1;
                if !out_acts.contains(&a2) {
                    out_acts.push(a2);
                }
            }
            for &a1 in &in_actions[v] {
                for &a2 in &out_acts {
                    if let std::collections::hash_map::Entry::Vacant(ent) = bigram_map.entry((a1, a2)) {
                        let id = bigrams.len();
                        ent.insert(id);
                        bigrams.push((a1, a2));
                    }
                }
            }
        }

        // Optional exact 2-step edge pairs (e1, e2).
        let mut edge_pairs: Option<Vec<(usize, usize)>> = None;
        let mut edge_pair_map: HashMap<(usize, usize), usize> = HashMap::new();
        let mut pairs_fallback_note: Option<String> = None;
        if want_pairs {
            let mut total_pairs: usize = 0;
            let mut overflow = false;
            for v in 0..states {
                match in_edges_cnt[v].checked_mul(out_edges[v].len()) {
                    Some(p) => {
                        total_pairs = total_pairs.saturating_add(p);
                        if total_pairs > MAX_EXACT_EDGE_PAIRS {
                            overflow = true;
                            break;
                        }
                    }
                    None => {
                        overflow = true;
                        break;
                    }
                }
            }
            if overflow {
                pairs_fallback_note = Some(format!(
                    "Exact 2-step edge pairs exceed {} ({}+); falling back to action bigrams for pair granularity.",
                    MAX_EXACT_EDGE_PAIRS, total_pairs
                ));
            } else {
                let mut in_edges_of: Vec<Vec<usize>> = vec![vec![]; states];
                for (eid, &(_, _, v)) in edges.iter().enumerate() {
                    if (v as usize) < states {
                        in_edges_of[v as usize].push(eid);
                    }
                }
                let mut pairs = Vec::with_capacity(total_pairs);
                for v in 0..states {
                    for &e1 in &in_edges_of[v] {
                        for &e2 in &out_edges[v] {
                            let id = pairs.len();
                            edge_pair_map.insert((e1, e2), id);
                            pairs.push((e1, e2));
                        }
                    }
                }
                edge_pairs = Some(pairs);
            }
        }

        CoverageGraph {
            complete,
            states,
            expanded,
            initial_states: ck.inits.len(),
            depth: ck.depth,
            state_equivalence,
            actions_total,
            action_names,
            action_to_part,
            reachable_actions,
            reachable_parts,
            terminal_states,
            edges,
            edge_map,
            out_edges,
            bigrams,
            bigram_map,
            edge_pairs,
            edge_pair_map,
            pairs_fallback_note,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Pillar 1 & 2: Trace analysis, DAG attribution (may / must), and subsumption set cover
// ---------------------------------------------------------------------------------------------

#[derive(Default, Clone)]
struct CovSet {
    states: BTreeSet<u32>,
    actions: BTreeSet<u32>,
    parts: BTreeSet<usize>,
    edges: BTreeSet<usize>,
    bigrams: BTreeSet<usize>,
    pairs: BTreeSet<usize>,
}

impl CovSet {
    fn universe_keys(&self, gran: Granularity, has_exact_pairs: bool) -> BTreeSet<u64> {
        let mut out = BTreeSet::new();
        // Namespace tags in upper 8 bits so distinct item kinds never collide.
        const TAG_STATE: u64 = 1 << 56;
        const TAG_ACT: u64 = 2 << 56;
        const TAG_EDGE: u64 = 3 << 56;
        const TAG_BIGRAM: u64 = 4 << 56;
        const TAG_PAIR: u64 = 5 << 56;
        match gran {
            Granularity::Actions => {
                for &a in &self.actions {
                    out.insert(TAG_ACT | (a as u64));
                }
            }
            Granularity::Transitions => {
                for &s in &self.states {
                    out.insert(TAG_STATE | (s as u64));
                }
                for &a in &self.actions {
                    out.insert(TAG_ACT | (a as u64));
                }
                for &e in &self.edges {
                    out.insert(TAG_EDGE | (e as u64));
                }
            }
            Granularity::Pairs => {
                for &s in &self.states {
                    out.insert(TAG_STATE | (s as u64));
                }
                for &a in &self.actions {
                    out.insert(TAG_ACT | (a as u64));
                }
                for &e in &self.edges {
                    out.insert(TAG_EDGE | (e as u64));
                }
                if has_exact_pairs {
                    for &p in &self.pairs {
                        out.insert(TAG_PAIR | (p as u64));
                    }
                } else {
                    for &b in &self.bigrams {
                        out.insert(TAG_BIGRAM | (b as u64));
                    }
                }
            }
        }
        out
    }
}

struct TraceOutcome {
    id: String,
    path: String,
    kind: TraceKind,
    verdict: &'static str,
    reason: Option<String>,
    observations: usize,
    effective_steps: usize,
    stutter_steps: usize,
    self_loop_only: bool,
    max_candidates: usize,
    final_candidates: usize,
    ambiguous_steps: usize,
    has_ungraphed: bool,
    may: CovSet,
    must: CovSet,
    unique_states: usize,
    unique_actions: usize,
    unique_edges: usize,
    unique_pairs: usize,
    obs: Vec<Observation>,
    report: Report,
    dead_message: Option<String>,
}

/// Checks whether `init_nodes` can still reach any node in `final_nodes` in the active accepting DAG
/// while excluding edges/nodes matching the predicate `skip`.
fn dag_reaches_without<F>(
    active_children: &[Vec<(u32, i32)>],
    init_nodes: &[u32],
    final_set: &[bool],
    node_skip: &[bool],
    edge_skip: F,
) -> bool
where
    F: Fn(u32, u32, i32) -> bool,
{
    let mut visited = vec![false; active_children.len()];
    let mut q = VecDeque::new();
    for &s in init_nodes {
        let su = s as usize;
        if !node_skip[su] && !visited[su] {
            if final_set[su] {
                return true;
            }
            visited[su] = true;
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &(v, act) in &active_children[u as usize] {
            let vu = v as usize;
            if node_skip[vu] || visited[vu] || edge_skip(u, v, act) {
                continue;
            }
            if final_set[vu] {
                return true;
            }
            visited[vu] = true;
            q.push_back(v);
        }
    }
    false
}

/// Checks whether `init_nodes` can reach `final_set` without traversing a 2-step sequence
/// matching `skip_pair(prev_act, prev_edge, cur_act, cur_edge)`.
fn dag_reaches_without_2step<F>(
    active_children: &[Vec<(u32, i32)>],
    init_nodes: &[u32],
    final_set: &[bool],
    node_sid: &[Option<u32>],
    edge_map: &HashMap<(u32, u32, u32), usize>,
    skip_pair: F,
) -> bool
where
    F: Fn(i32, Option<usize>, i32, Option<usize>) -> bool,
{
    // State in product search: (node_id, last_non_stutter_act, last_non_stutter_edge)
    let mut visited: HashSet<(u32, i32, Option<usize>)> = HashSet::new();
    let mut q: VecDeque<(u32, i32, Option<usize>)> = VecDeque::new();
    for &s in init_nodes {
        if final_set[s as usize] {
            return true;
        }
        let st = (s, ACT_INIT, None);
        if visited.insert(st) {
            q.push_back(st);
        }
    }
    while let Some((u, prev_act, prev_edge)) = q.pop_front() {
        for &(v, act) in &active_children[u as usize] {
            let cur_edge = if act >= 0 {
                match (node_sid[u as usize], node_sid[v as usize]) {
                    (Some(su), Some(sv)) => edge_map.get(&(su, act as u32, sv)).copied(),
                    _ => None,
                }
            } else {
                None
            };
            let (next_act, next_edge) = if act >= 0 {
                if prev_act >= 0 && skip_pair(prev_act, prev_edge, act, cur_edge) {
                    continue;
                }
                (act, cur_edge)
            } else {
                (prev_act, prev_edge)
            };
            if final_set[v as usize] {
                return true;
            }
            let nxt = (v, next_act, next_edge);
            if visited.insert(nxt) {
                q.push_back(nxt);
            }
        }
    }
    false
}

fn attribute_dag(
    analysis: &TraceAnalysis,
    ck: &Checker<'_>,
    graph: &CoverageGraph,
    want_pairs: bool,
) -> (CovSet, CovSet, usize, usize, bool, bool) {
    let n = analysis.nodes.len();
    if n == 0 || analysis.final_frontier.is_empty() {
        return (CovSet::default(), CovSet::default(), 0, 0, false, false);
    }
    // Prefer clean (non-violating) final nodes when any exist.
    let clean_finals: Vec<u32> = analysis
        .final_frontier
        .iter()
        .copied()
        .filter(|&f| analysis.nodes[f as usize].bad == NONE)
        .collect();
    let require_clean = !clean_finals.is_empty();
    let finals = if require_clean { clean_finals } else { analysis.final_frontier.clone() };

    // Backward BFS from `finals` to isolate the accepting DAG.
    let mut active = vec![false; n];
    let mut q = VecDeque::new();
    for &f in &finals {
        if !active[f as usize] {
            active[f as usize] = true;
            q.push_back(f);
        }
    }
    while let Some(v) = q.pop_front() {
        for &(p, _act) in &analysis.nodes[v as usize].parents {
            if p == NONE {
                continue;
            }
            if require_clean && analysis.nodes[p as usize].bad != NONE {
                continue;
            }
            if !active[p as usize] {
                active[p as usize] = true;
                q.push_back(p);
            }
        }
    }

    // Build forward adjacency, topological order, and map active nodes to graph state IDs.
    let mut active_children: Vec<Vec<(u32, i32)>> = vec![vec![]; n];
    let mut in_deg: Vec<usize> = vec![0; n];
    let mut init_nodes: Vec<u32> = vec![];
    let mut node_sid: Vec<Option<u32>> = vec![None; n];
    let mut final_set = vec![false; n];
    for &f in &finals {
        final_set[f as usize] = true;
    }

    let mut has_non_stutter = false;
    let mut has_stutter = false;
    let mut all_non_stutter_self_loop = true;
    let mut max_in_deg = 0usize;
    let mut active_count = 0usize;

    for v in 0..n {
        if !active[v] {
            continue;
        }
        active_count += 1;
        node_sid[v] = ck.state_id_of(&analysis.nodes[v].state).ok().flatten();
        let mut active_parents = 0usize;
        for &(p, act) in &analysis.nodes[v].parents {
            if p == NONE {
                init_nodes.push(v as u32);
            } else if active[p as usize] {
                active_parents += 1;
                active_children[p as usize].push((v as u32, act));
                in_deg[v] += 1;
                if act >= 0 {
                    has_non_stutter = true;
                } else if act == ACT_STUTTER {
                    has_stutter = true;
                }
            }
        }
        if active_parents > max_in_deg {
            max_in_deg = active_parents;
        }
    }

    // Kahn's topological order over the active DAG (nodes may be created out of topological order
    // when hidden paths at greater depth merge into an earlier-created matched observation node).
    let mut topo: Vec<usize> = Vec::with_capacity(active_count);
    {
        let mut tq: VecDeque<usize> = VecDeque::new();
        for v in 0..n {
            if active[v] && in_deg[v] == 0 {
                tq.push_back(v);
            }
        }
        let mut rem_in = in_deg;
        while let Some(u) = tq.pop_front() {
            topo.push(u);
            for &(v, _act) in &active_children[u] {
                let vu = v as usize;
                rem_in[vu] -= 1;
                if rem_in[vu] == 0 {
                    tq.push_back(vu);
                }
            }
        }
        debug_assert_eq!(topo.len(), active_count, "attribution DAG must be acyclic");
    }

    // Compute longest effective / stutter counts along accepting paths (exact DP in topological order).
    let mut eff_steps = 0usize;
    let mut stut_steps = 0usize;
    {
        let mut eff_dp = vec![0usize; n];
        let mut stut_dp = vec![0usize; n];
        for &u in &topo {
            for &(v, act) in &active_children[u] {
                let de = if act >= 0 { 1 } else { 0 };
                let ds = if act == ACT_STUTTER { 1 } else { 0 };
                eff_dp[v as usize] = eff_dp[v as usize].max(eff_dp[u] + de);
                stut_dp[v as usize] = stut_dp[v as usize].max(stut_dp[u] + ds);
            }
        }
        for &f in &finals {
            eff_steps = eff_steps.max(eff_dp[f as usize]);
            stut_steps = stut_steps.max(stut_dp[f as usize]);
        }
    }

    // Compute `may` sets across all active nodes and edges.
    let mut may = CovSet::default();
    let mut has_ungraphed = false;
    for &u in &topo {
        if let Some(su) = node_sid[u] {
            may.states.insert(su);
        } else {
            has_ungraphed = true;
        }
        for &(v, act) in &active_children[u] {
            if act >= 0 {
                let au = act as u32;
                may.actions.insert(au);
                if (au as usize) < graph.action_to_part.len() {
                    may.parts.insert(graph.action_to_part[au as usize]);
                }
                if let (Some(su), Some(sv)) = (node_sid[u], node_sid[v as usize]) {
                    if su != sv {
                        all_non_stutter_self_loop = false;
                    }
                    if let Some(&eid) = graph.edge_map.get(&(su, au, sv)) {
                        may.edges.insert(eid);
                    } else {
                        has_ungraphed = true;
                    }
                } else {
                    all_non_stutter_self_loop = false;
                    has_ungraphed = true;
                }
            }
        }
    }

    // Collect 2-step `may` action bigrams and optional exact edge pairs along accepting paths.
    // Track per node: set of (last_non_stutter_act, last_non_stutter_edge) reachable from init.
    let mut incoming_steps: Vec<HashSet<(u32, Option<usize>)>> = vec![HashSet::new(); n];
    for &u in &topo {
        let prevs: Vec<(u32, Option<usize>)> = incoming_steps[u].iter().copied().collect();
        for &(v, act) in &active_children[u] {
            if act >= 0 {
                let a2 = act as u32;
                let e2 = match (node_sid[u], node_sid[v as usize]) {
                    (Some(su), Some(sv)) => graph.edge_map.get(&(su, a2, sv)).copied(),
                    _ => None,
                };
                for &(a1, e1) in &prevs {
                    if let Some(&bid) = graph.bigram_map.get(&(a1, a2)) {
                        may.bigrams.insert(bid);
                    }
                    if want_pairs && graph.edge_pairs.is_some() {
                        if let (Some(e1), Some(e2)) = (e1, e2) {
                            if let Some(&pid) = graph.edge_pair_map.get(&(e1, e2)) {
                                may.pairs.insert(pid);
                            }
                        }
                    }
                }
                incoming_steps[v as usize].insert((a2, e2));
            } else {
                // Stutter preserves previous non-stutter step.
                for &p in &prevs {
                    incoming_steps[v as usize].insert(p);
                }
            }
        }
    }

    let self_loop_only = has_non_stutter && all_non_stutter_self_loop;
    let _ = has_stutter;

    // Fast path: deterministic single linear trace (`init_nodes.len() == 1`, `finals.len() == 1`,
    // every node has outdegree <= 1 and indegree <= 1). Then `must == may`.
    let linear = init_nodes.len() == 1
        && finals.len() == 1
        && max_in_deg <= 1
        && active_children.iter().all(|c| c.len() <= 1);
    if linear {
        return (may.clone(), may, eff_steps, stut_steps, self_loop_only, has_ungraphed);
    }

    // Exact `must` attribution on general accepting DAG:
    // item x is `must`-covered iff init cannot reach final in D_t \ {x}.
    let mut must = CovSet::default();
    let no_node_skip = vec![false; n];

    for &sid in &may.states {
        let mut skip = vec![false; n];
        for i in 0..n {
            if node_sid[i] == Some(sid) {
                skip[i] = true;
            }
        }
        if !dag_reaches_without(&active_children, &init_nodes, &final_set, &skip, |_, _, _| false) {
            must.states.insert(sid);
        }
    }
    for &ai in &may.actions {
        if !dag_reaches_without(&active_children, &init_nodes, &final_set, &no_node_skip, |_, _, act| act == ai as i32) {
            must.actions.insert(ai);
        }
    }
    for &pi in &may.parts {
        if !dag_reaches_without(&active_children, &init_nodes, &final_set, &no_node_skip, |_, _, act| {
            act >= 0 && (act as usize) < graph.action_to_part.len() && graph.action_to_part[act as usize] == pi
        }) {
            must.parts.insert(pi);
        }
    }
    for &eid in &may.edges {
        let target = graph.edges[eid];
        if !dag_reaches_without(&active_children, &init_nodes, &final_set, &no_node_skip, |u, v, act| {
            act == target.1 as i32 && node_sid[u as usize] == Some(target.0) && node_sid[v as usize] == Some(target.2)
        }) {
            must.edges.insert(eid);
        }
    }
    for &bid in &may.bigrams {
        let (ta1, ta2) = graph.bigrams[bid];
        if !dag_reaches_without_2step(&active_children, &init_nodes, &final_set, &node_sid, &graph.edge_map, |a1, _, a2, _| {
            a1 == ta1 as i32 && a2 == ta2 as i32
        }) {
            must.bigrams.insert(bid);
        }
    }
    if want_pairs && graph.edge_pairs.is_some() {
        let pairs_vec = graph.edge_pairs.as_ref().unwrap();
        for &pid in &may.pairs {
            let (te1, te2) = pairs_vec[pid];
            if !dag_reaches_without_2step(&active_children, &init_nodes, &final_set, &node_sid, &graph.edge_map, |_, e1, _, e2| {
                e1 == Some(te1) && e2 == Some(te2)
            }) {
                must.pairs.insert(pid);
            }
        }
    }

    (may, must, eff_steps, stut_steps, self_loop_only, has_ungraphed)
}

/// Checks if observation 0 matches any non-initial reachable state in `ck`.
fn count_reachable_matches(ck: &Checker<'_>, obs: &Observation) -> usize {
    let mut init_set: HashSet<usize> = HashSet::new();
    for &i in &ck.inits {
        init_set.insert(i as usize);
    }
    let mut count = 0usize;
    for sid in 0..ck.states.len() {
        if init_set.contains(&sid) {
            continue;
        }
        let s = ck.state_at(sid);
        if obs.state.iter().all(|(vi, j)| matches(j, &s.get(*vi))) {
            count += 1;
        }
    }
    count
}

// ---------------------------------------------------------------------------------------------
// Redundancy & Minimal Set Cover (Kernelization + Exact Branch-and-Bound / Greedy)
// ---------------------------------------------------------------------------------------------

struct RedundantCandidate {
    id: String,
    rank: usize,
    relation: &'static str,
    subsumed_by: Vec<String>,
    unique_items: usize,
    unique_mutation_kills: Option<usize>,
    observations: usize,
}

struct AmbiguousTrace {
    id: String,
    reason: &'static str,
    detail: String,
    may_items: usize,
    must_items: usize,
}

struct RedundancyResult {
    solver: &'static str,
    core_set: Vec<String>,
    equivalent_groups: Vec<Vec<String>>,
    ranked_candidates: Vec<RedundantCandidate>,
    insufficient_evidence: Vec<AmbiguousTrace>,
}

const TAG_MUTANT: u64 = 6 << 56;

fn solve_set_cover(
    trace_ids: &[String],
    trace_obs_len: &[usize],
    trace_max_cands: &[usize],
    may_keys: &[BTreeSet<u64>],
    must_keys: &[BTreeSet<u64>],
    ungraphed: &[bool],
    attribution: Attribution,
    unique_mut_kills: Option<&[usize]>,
    pos_kills_per_trace: Option<&[Vec<usize>]>,
) -> RedundancyResult {
    let m = trace_ids.len();
    if m == 0 {
        return RedundancyResult {
            solver: "exact",
            core_set: vec![],
            equivalent_groups: vec![],
            ranked_candidates: vec![],
            insufficient_evidence: vec![],
        };
    }

    // When mutation testing is enabled, include killed positive mutant IDs directly in both
    // `may` and `must` coverage universes (indexed by trace position, never by string ID) so
    // unique or shared mutant killers are preserved by set cover and never misclassified.
    let mut eff_may_keys: Vec<BTreeSet<u64>> = may_keys.to_vec();
    let mut eff_must_keys: Vec<BTreeSet<u64>> = must_keys.to_vec();
    if let Some(m_kills) = pos_kills_per_trace {
        for i in 0..m {
            for &mi in &m_kills[i] {
                let k = TAG_MUTANT | (mi as u64);
                eff_may_keys[i].insert(k);
                eff_must_keys[i].insert(k);
            }
        }
    }

    // Active cover sets used for set-cover minimization.
    let cover_sets: &[BTreeSet<u64>] = match attribution {
        Attribution::Must => &eff_must_keys,
        Attribution::May => &eff_may_keys,
    };

    // Map universe items to dense indices 0..U.
    let mut item_to_idx: HashMap<u64, usize> = HashMap::new();
    let mut sets: Vec<Vec<usize>> = vec![vec![]; m];
    for i in 0..m {
        for &k in &cover_sets[i] {
            let idx = match item_to_idx.get(&k) {
                Some(&v) => v,
                None => {
                    let v = item_to_idx.len();
                    item_to_idx.insert(k, v);
                    v
                }
            };
            sets[i].push(idx);
        }
        sets[i].sort_unstable();
    }
    let u = item_to_idx.len();

    // Equivalence groups (exact deterministic match: may_i == must_i == may_j == must_j, non-empty,
    // and neither trace leaves the explored graph at the active granularity).
    let mut equiv_groups: Vec<Vec<String>> = vec![];
    {
        let mut grouped = vec![false; m];
        for i in 0..m {
            if grouped[i] || ungraphed[i] || eff_may_keys[i].is_empty() || eff_may_keys[i] != eff_must_keys[i] {
                continue;
            }
            let mut grp = vec![trace_ids[i].clone()];
            for j in (i + 1)..m {
                if !grouped[j] && !ungraphed[j] && eff_may_keys[j] == eff_must_keys[j] && eff_may_keys[j] == eff_may_keys[i] {
                    grouped[j] = true;
                    grp.push(trace_ids[j].clone());
                }
            }
            if grp.len() > 1 {
                grouped[i] = true;
                grp.sort();
                equiv_groups.push(grp);
            }
        }
    }

    // Sound pairwise subsumption: i subsumed by j iff may_i <= must_j (with tie-breaking on equal).
    let mut subsumed_by_single: Vec<Option<usize>> = vec![None; m];
    for i in 0..m {
        if ungraphed[i] || eff_may_keys[i].is_empty() {
            continue;
        }
        for j in 0..m {
            if i == j {
                continue;
            }
            if eff_may_keys[i].is_subset(&eff_must_keys[j]) {
                let mutual = !ungraphed[j] && eff_may_keys[j].is_subset(&eff_must_keys[i]);
                if !mutual || prefer_keep(j, i, trace_obs_len, trace_max_cands, trace_ids) {
                    subsumed_by_single[i] = Some(j);
                    break;
                }
            }
        }
    }

    // Kernelization for minimal set cover.
    let mut covered = vec![false; u];
    let mut forced_core: BTreeSet<usize> = BTreeSet::new();
    let mut active: Vec<usize> = (0..m).filter(|&i| !sets[i].is_empty()).collect();

    loop {
        let mut changed = false;
        // 1. Essential items: covered by exactly 1 active trace.
        let mut item_owners: Vec<Vec<usize>> = vec![vec![]; u];
        for &t in &active {
            for &it in &sets[t] {
                if !covered[it] {
                    item_owners[it].push(t);
                }
            }
        }
        let mut newly_forced = vec![];
        for owners in &item_owners {
            if owners.len() == 1 {
                newly_forced.push(owners[0]);
            }
        }
        if !newly_forced.is_empty() {
            newly_forced.sort_unstable();
            newly_forced.dedup();
            for t in newly_forced {
                if forced_core.insert(t) {
                    for &it in &sets[t] {
                        covered[it] = true;
                    }
                    changed = true;
                }
            }
        }

        // Rebuild remaining uncovered sets for active traces.
        let rem_sets: Vec<(usize, Vec<usize>)> = active
            .iter()
            .copied()
            .filter(|t| !forced_core.contains(t))
            .map(|t| {
                let r: Vec<usize> = sets[t].iter().copied().filter(|&it| !covered[it]).collect();
                (t, r)
            })
            .filter(|(_, r)| !r.is_empty())
            .collect();

        // 2. Dominance pruning: drop t_a if rem(t_a) <= rem(t_b).
        let mut next_active = vec![];
        for (idx_a, (ta, ra)) in rem_sets.iter().enumerate() {
            let mut dominated = false;
            for (idx_b, (tb, rb)) in rem_sets.iter().enumerate() {
                if idx_a == idx_b {
                    continue;
                }
                if is_sorted_subset(ra, rb) {
                    let equal = ra.len() == rb.len();
                    if !equal || prefer_keep(*tb, *ta, trace_obs_len, trace_max_cands, trace_ids) {
                        dominated = true;
                        break;
                    }
                }
            }
            if !dominated {
                next_active.push(*ta);
            } else {
                changed = true;
            }
        }
        active = next_active;
        if !changed {
            break;
        }
    }

    // Solve reduced instance.
    let rem_items: Vec<usize> = (0..u).filter(|&i| !covered[i]).collect();
    let mut chosen = forced_core.clone();
    let solver_name: &'static str;

    if rem_items.is_empty() {
        solver_name = "exact";
    } else {
        // Compress remaining items to 0..R.
        let mut item_remap = HashMap::new();
        for (ri, &it) in rem_items.iter().enumerate() {
            item_remap.insert(it, ri);
        }
        let r_len = rem_items.len();
        let red_sets: Vec<Vec<usize>> = active
            .iter()
            .map(|&t| sets[t].iter().filter_map(|it| item_remap.get(it).copied()).collect())
            .collect();

        // Greedy baseline (also serves as upper bound for branch-and-bound).
        let greedy_sel = greedy_cover(&red_sets, &active, r_len, trace_obs_len, trace_max_cands, trace_ids);

        if active.len() <= 40 {
            let mut best = greedy_sel.clone();
            let mut nodes_left = 100_000usize;
            let mut cur_cov = vec![0u16; r_len];
            let mut cur_sel = vec![];
            bnb_cover(&red_sets, r_len, 0, &mut cur_cov, &mut cur_sel, &mut best, &mut nodes_left);
            if nodes_left > 0 {
                solver_name = "exact";
            } else {
                solver_name = "greedy";
            }
            for idx in best {
                chosen.insert(active[idx]);
            }
        } else {
            solver_name = "greedy";
            for idx in greedy_sel {
                chosen.insert(active[idx]);
            }
        }
    }

    // Verify the proposed reduced core preserves 100% of the full suite's killed positive mutants
    // before marking any trace removable/redundant.
    if let Some(m_kills) = pos_kills_per_trace {
        let mut core_kills: BTreeSet<usize> = BTreeSet::new();
        for &c in &chosen {
            core_kills.extend(m_kills[c].iter().copied());
        }
        for i in 0..m {
            if chosen.contains(&i) {
                continue;
            }
            if m_kills[i].iter().any(|k| !core_kills.contains(k)) {
                chosen.insert(i);
                core_kills.extend(m_kills[i].iter().copied());
            }
        }
    }

    // Fail closed on ambiguous or truncated-frontier traces: never mark a trace redundant when it
    // executes states/transitions outside the truncated graph, when `may` contains items not
    // `must`-covered by the core set, or when its cover set is empty (which would falsely claim
    // `group-subsumed` by `[]`). Protect such traces in `core_set` and report `insufficient_evidence`.
    let mut insufficient_evidence: Vec<AmbiguousTrace> = vec![];
    {
        let mut union_core_proven: BTreeSet<u64> = BTreeSet::new();
        for &c in &chosen {
            let src = match attribution {
                Attribution::Must => &eff_must_keys[c],
                Attribution::May => &eff_may_keys[c],
            };
            union_core_proven.extend(src.iter().copied());
        }
        let mut protect: Vec<usize> = vec![];
        for i in 0..m {
            if chosen.contains(&i) {
                continue;
            }
            let target = &eff_may_keys[i];
            let covered_by_core = !ungraphed[i] && !target.is_empty() && target.is_subset(&union_core_proven);
            if !covered_by_core {
                protect.push(i);
                let detail = if ungraphed[i] {
                    "Trace visits states or transitions beyond the truncated graph frontier; protected from deletion.".to_string()
                } else if eff_must_keys[i].is_empty() && !eff_may_keys[i].is_empty() {
                    format!(
                        "Ambiguous trace has 0 must-covered items and {} may-covered item(s); protected from deletion.",
                        eff_may_keys[i].len()
                    )
                } else if eff_may_keys[i].is_empty() {
                    "Trace has 0 graph-attributed coverage items at this granularity; protected from deletion.".to_string()
                } else {
                    format!(
                        "Ambiguous trace has {} may-covered item(s) not must-covered by the core set; protected from deletion.",
                        eff_may_keys[i].difference(&union_core_proven).count()
                    )
                };
                insufficient_evidence.push(AmbiguousTrace {
                    id: trace_ids[i].clone(),
                    reason: "insufficient_evidence",
                    detail,
                    may_items: eff_may_keys[i].len(),
                    must_items: eff_must_keys[i].len(),
                });
            }
        }
        for i in protect {
            chosen.insert(i);
        }
        insufficient_evidence.sort_by(|a, b| a.id.cmp(&b.id));
    }

    let mut core_set: Vec<String> = chosen.iter().map(|&i| trace_ids[i].clone()).collect();
    core_set.sort();

    // Rank redundant candidates (live traces not in core_set).
    let mut candidates: Vec<RedundantCandidate> = vec![];
    for i in 0..m {
        if chosen.contains(&i) {
            continue;
        }
        // Compute unique items relative to all other traces in cover_sets.
        let mut unique_items = 0usize;
        for &it in &sets[i] {
            if !(0..m).any(|j| j != i && sets[j].binary_search(&it).is_ok()) {
                unique_items += 1;
            }
        }
        let (relation, subsumed_by) = if let Some(j) = subsumed_by_single[i] {
            let is_eq = eff_may_keys[i] == eff_must_keys[i]
                && eff_may_keys[j] == eff_must_keys[j]
                && eff_may_keys[i] == eff_may_keys[j];
            (if is_eq { "equivalent" } else { "subsumed" }, vec![trace_ids[j].clone()])
        } else {
            // Find minimal non-empty subset of chosen core traces covering i's may items.
            let mut witnesses: Vec<String> = vec![];
            let mut need: BTreeSet<u64> = eff_may_keys[i].clone();
            for &c in &chosen {
                let c_set = match attribution {
                    Attribution::Must => &eff_must_keys[c],
                    Attribution::May => &eff_may_keys[c],
                };
                if c_set.iter().any(|it| need.contains(it)) {
                    for it in c_set {
                        need.remove(it);
                    }
                    witnesses.push(trace_ids[c].clone());
                    if need.is_empty() {
                        break;
                    }
                }
            }
            witnesses.sort();
            ("group-subsumed", witnesses)
        };
        let umk = unique_mut_kills.map(|v| v[i]);
        candidates.push(RedundantCandidate {
            id: trace_ids[i].clone(),
            rank: 0,
            relation,
            subsumed_by,
            unique_items,
            unique_mutation_kills: umk,
            observations: trace_obs_len[i],
        });
    }

    candidates.sort_by(|a, b| {
        let rel_ord = |r: &str| match r {
            "equivalent" => 0,
            "subsumed" => 1,
            _ => 2,
        };
        rel_ord(a.relation)
            .cmp(&rel_ord(b.relation))
            .then_with(|| a.unique_mutation_kills.unwrap_or(0).cmp(&b.unique_mutation_kills.unwrap_or(0)))
            .then_with(|| b.observations.cmp(&a.observations))
            .then_with(|| a.id.cmp(&b.id))
    });
    for (idx, c) in candidates.iter_mut().enumerate() {
        c.rank = idx + 1;
    }

    RedundancyResult {
        solver: solver_name,
        core_set,
        equivalent_groups: equiv_groups,
        ranked_candidates: candidates,
        insufficient_evidence,
    }
}

fn prefer_keep(a: usize, b: usize, obs_len: &[usize], max_cands: &[usize], ids: &[String]) -> bool {
    (obs_len[a], max_cands[a], &ids[a], a) < (obs_len[b], max_cands[b], &ids[b], b)
}

fn is_sorted_subset(a: &[usize], b: &[usize]) -> bool {
    if a.len() > b.len() {
        return false;
    }
    let mut j = 0;
    for &x in a {
        while j < b.len() && b[j] < x {
            j += 1;
        }
        if j == b.len() || b[j] != x {
            return false;
        }
    }
    true
}

fn greedy_cover(
    red_sets: &[Vec<usize>],
    active: &[usize],
    r_len: usize,
    obs_len: &[usize],
    max_cands: &[usize],
    ids: &[String],
) -> Vec<usize> {
    let mut cov = vec![false; r_len];
    let mut rem = r_len;
    let mut used = vec![false; red_sets.len()];
    let mut out = vec![];
    while rem > 0 {
        let mut best_i = None;
        let mut best_gain = 0usize;
        for (i, s) in red_sets.iter().enumerate() {
            if used[i] {
                continue;
            }
            let gain = s.iter().filter(|&&it| !cov[it]).count();
            if gain > best_gain
                || (gain > 0 && gain == best_gain && best_i.is_some_and(|bi| prefer_keep(active[i], active[bi], obs_len, max_cands, ids)))
            {
                best_gain = gain;
                best_i = Some(i);
            }
        }
        match best_i {
            Some(bi) => {
                used[bi] = true;
                out.push(bi);
                for &it in &red_sets[bi] {
                    if !cov[it] {
                        cov[it] = true;
                        rem -= 1;
                    }
                }
            }
            None => break,
        }
    }
    out
}

fn bnb_cover(
    red_sets: &[Vec<usize>],
    r_len: usize,
    cov_count: usize,
    cur_cov: &mut [u16],
    cur_sel: &mut Vec<usize>,
    best: &mut Vec<usize>,
    nodes_left: &mut usize,
) {
    if *nodes_left == 0 {
        return;
    }
    *nodes_left -= 1;
    if cov_count == r_len {
        if cur_sel.len() < best.len() {
            *best = cur_sel.clone();
        }
        return;
    }
    if cur_sel.len() + 1 >= best.len() {
        return;
    }
    // Lower bound: ceil(remaining / max_gain).
    let rem = r_len - cov_count;
    let mut max_gain = 0usize;
    let mut min_item = None;
    let mut min_deg = usize::MAX;
    let mut item_cands: Vec<Vec<usize>> = vec![vec![]; r_len];
    for (si, s) in red_sets.iter().enumerate() {
        let mut gain = 0usize;
        for &it in s {
            if cur_cov[it] == 0 {
                gain += 1;
                item_cands[it].push(si);
            }
        }
        if gain > max_gain {
            max_gain = gain;
        }
    }
    if max_gain == 0 {
        return;
    }
    let lb = (rem + max_gain - 1) / max_gain;
    if cur_sel.len() + lb >= best.len() {
        return;
    }
    // Branch on most-constrained uncovered item (minimum number of covering sets).
    for it in 0..r_len {
        if cur_cov[it] == 0 && item_cands[it].len() < min_deg {
            min_deg = item_cands[it].len();
            min_item = Some(it);
            if min_deg <= 1 {
                break;
            }
        }
    }
    let branch_item = match min_item {
        Some(it) => it,
        None => return,
    };
    let mut cands = std::mem::take(&mut item_cands[branch_item]);
    // Order candidates by descending gain for fast incumbent pruning.
    cands.sort_by_key(|&si| std::cmp::Reverse(red_sets[si].iter().filter(|&&it| cur_cov[it] == 0).count()));
    for si in cands {
        let mut added = 0usize;
        for &it in &red_sets[si] {
            if cur_cov[it] == 0 {
                added += 1;
            }
            cur_cov[it] += 1;
        }
        cur_sel.push(si);
        bnb_cover(red_sets, r_len, cov_count + added, cur_cov, cur_sel, best, nodes_left);
        cur_sel.pop();
        for &it in &red_sets[si] {
            cur_cov[it] -= 1;
        }
        if *nodes_left == 0 {
            return;
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Pillar 3: Coverage gaps & minimal witness synthesis
// ---------------------------------------------------------------------------------------------

struct WitnessStep {
    action_idx: Option<usize>,
    state: StateRef,
}

struct SynthesizedWitness {
    id: String,
    kind: &'static str,
    target: String,
    covers_new_actions: usize,
    covers_new_edges: usize,
    covers_new_states: usize,
    steps: Vec<WitnessStep>,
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

fn witness_to_jsonl(model: &Model, w: &SynthesizedWitness) -> String {
    let mut out = String::new();
    for s in &w.steps {
        out.push_str(&witness_step_json(model, s).text());
        out.push('\n');
    }
    out
}

fn state_satisfies_invariants(model: &Model, ck: &Checker<'_>, st: &StateRef) -> bool {
    for inv in &model.invariants {
        if !matches!(ck.eval_pred(inv, st, None), Ok(true)) {
            return false;
        }
    }
    true
}

fn init_satisfies_properties(model: &Model, ck: &Checker<'_>, st: &StateRef) -> bool {
    for p in &model.implied_inits {
        if !matches!(ck.eval_pred(p, st, None), Ok(true)) {
            return false;
        }
    }
    true
}

fn step_satisfies_properties(model: &Model, ck: &Checker<'_>, prev: &StateRef, next: &StateRef) -> bool {
    for p in &model.implied_actions {
        if !matches!(ck.eval_pred(p, prev, Some(next)), Ok(true)) {
            return false;
        }
    }
    true
}

fn step_satisfies_constraints(model: &Model, ck: &Checker<'_>, prev: &StateRef, next: &StateRef, check_constraints: bool) -> bool {
    if !check_constraints {
        return true;
    }
    for c in &model.constraints {
        if !matches!(ck.eval_pred(c, next, None), Ok(true)) {
            return false;
        }
    }
    for c in &model.action_constraints {
        if !matches!(ck.eval_pred(c, prev, Some(next)), Ok(true)) {
            return false;
        }
    }
    true
}

/// Evaluates action `ai` concretely from `cur` and returns a successor state that satisfies
/// constraints, invariants, and implied action properties and maps to `expected_sid` in `ck`,
/// failing closed (`None`) if none exists.
fn concrete_step(
    model: &Model,
    ck: &Checker<'_>,
    cur: &StateRef,
    ai: usize,
    expected_sid: u32,
    check_constraints: bool,
) -> Option<StateRef> {
    let mut succs: Vec<StateRef> = vec![];
    let mut acts: Vec<u32> = vec![];
    if ck.successors_for_actions(cur, &model.actions[ai..ai + 1], &mut succs, &mut acts).is_err() {
        return None;
    }
    for st in succs {
        if !step_satisfies_constraints(model, ck, cur, &st, check_constraints) {
            continue;
        }
        if !state_satisfies_invariants(model, ck, &st) || !step_satisfies_properties(model, ck, cur, &st) {
            continue;
        }
        if matches!(ck.state_id_of(&st), Ok(Some(sid)) if sid == expected_sid) {
            return Some(st);
        }
    }
    None
}

/// Reconstructs and concretely validates the BFS path to `target` step-by-step from the concrete
/// initial state. Fails closed (`None`) on invariant/property/constraint violations or non-concrete
/// transitions instead of substituting unrelated representative states.
fn concrete_trace_to(model: &Model, ck: &Checker<'_>, target: usize, check_constraints: bool) -> Option<Vec<WitnessStep>> {
    let raw = ck.trace_to(target);
    if raw.is_empty() {
        return None;
    }
    if check_constraints {
        for c in &model.constraints {
            if !matches!(ck.eval_pred(c, &raw[0].state, None), Ok(true)) {
                return None;
            }
        }
    }
    if !state_satisfies_invariants(model, ck, &raw[0].state) || !init_satisfies_properties(model, ck, &raw[0].state) {
        return None;
    }
    let mut steps = Vec::with_capacity(raw.len());
    steps.push(WitnessStep { action_idx: None, state: raw[0].state.clone() });
    for ts in &raw[1..] {
        let ai = ts.action?;
        let expected_sid = ts.id as u32;
        let prev = &steps.last().unwrap().state;
        let next_st = concrete_step(model, ck, prev, ai, expected_sid, check_constraints)?;
        steps.push(WitnessStep { action_idx: Some(ai), state: next_st });
    }
    Some(steps)
}

fn synthesize_witnesses(
    model: &Model,
    ck: &Checker<'_>,
    graph: &CoverageGraph,
    covered_states: &BTreeSet<u32>,
    covered_actions: &BTreeSet<u32>,
    covered_edges: &BTreeSet<usize>,
    opts: &AuditOptions,
) -> Vec<SynthesizedWitness> {
    if opts.max_witnesses == 0 || graph.states == 0 {
        return vec![];
    }

    let check_constraints = opts.conform.constraints;
    let mut seen_states = covered_states.clone();
    let mut seen_actions = covered_actions.clone();
    let mut seen_edges = covered_edges.clone();
    let mut out: Vec<SynthesizedWitness> = vec![];

    let extend_and_record = |base_steps: Vec<WitnessStep>,
                             end_sid: u32,
                             kind: &'static str,
                             target: String,
                             seen_s: &mut BTreeSet<u32>,
                             seen_a: &mut BTreeSet<u32>,
                             seen_e: &mut BTreeSet<usize>,
                             out: &mut Vec<SynthesizedWitness>| {
        let mut steps = base_steps;
        let mut cur_sid = end_sid;

        let mut new_s = 0usize;
        let mut new_a = 0usize;
        let mut new_e = 0usize;

        // Account for items covered by the base prefix.
        let mut prev_sid: Option<u32> = None;
        for st in &steps {
            if let Ok(Some(sid)) = ck.state_id_of(&st.state) {
                if seen_s.insert(sid) {
                    new_s += 1;
                }
                if let (Some(ps), Some(ai)) = (prev_sid, st.action_idx) {
                    if seen_a.insert(ai as u32) {
                        new_a += 1;
                    }
                    if let Some(&eid) = graph.edge_map.get(&(ps, ai as u32, sid)) {
                        if seen_e.insert(eid) {
                            new_e += 1;
                        }
                    }
                }
                prev_sid = Some(sid);
            }
        }

        // Optional greedy consolidation along concretely realizable uncovered outgoing edges.
        if opts.consolidate {
            while steps.len() < opts.max_witness_len {
                let outs = &graph.out_edges[cur_sid as usize];
                let mut cands: Vec<(usize, usize)> = outs
                    .iter()
                    .copied()
                    .filter(|eid| !seen_e.contains(eid))
                    .map(|eid| {
                        let (_, ai, v) = graph.edges[eid];
                        let a_score = if !seen_a.contains(&ai) { 4 } else { 0 };
                        let s_score = if !seen_s.contains(&v) { 2 } else { 0 };
                        (a_score + s_score, eid)
                    })
                    .collect();
                cands.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
                let cur_state = steps.last().unwrap().state.clone();
                let mut picked: Option<(usize, StateRef)> = None;
                for (_, eid) in cands {
                    let (_, ai, v) = graph.edges[eid];
                    if let Some(st) = concrete_step(model, ck, &cur_state, ai as usize, v, check_constraints) {
                        picked = Some((eid, st));
                        break;
                    }
                }
                let (eid, st) = match picked {
                    Some(p) => p,
                    None => break,
                };
                let (_, ai, v) = graph.edges[eid];
                steps.push(WitnessStep { action_idx: Some(ai as usize), state: st });
                if seen_e.insert(eid) {
                    new_e += 1;
                }
                if seen_a.insert(ai) {
                    new_a += 1;
                }
                if seen_s.insert(v) {
                    new_s += 1;
                }
                cur_sid = v;
            }
        }

        let id = format!("witness_{:03}", out.len() + 1);
        out.push(SynthesizedWitness {
            id,
            kind,
            target,
            covers_new_actions: new_a,
            covers_new_edges: new_e,
            covers_new_states: new_s,
            steps,
        });
    };

    // Priority 1: Uncovered reachable actions (shortest concretely realizable BFS path per action).
    let mut edges_for_action: Vec<Vec<(u32, usize)>> = vec![vec![]; graph.actions_total];
    for (eid, &(u, ai, _v)) in graph.edges.iter().enumerate() {
        let lvl = ck.level_of(u as usize);
        if (ai as usize) < graph.actions_total {
            edges_for_action[ai as usize].push((lvl, eid));
        }
    }
    let mut act_targets: Vec<(u32, usize)> = vec![];
    for (ai, list) in edges_for_action.iter_mut().enumerate() {
        if graph.reachable_actions[ai] && !seen_actions.contains(&(ai as u32)) && !list.is_empty() {
            list.sort_unstable();
            act_targets.push((list[0].0, ai));
        }
    }
    act_targets.sort_unstable();
    for (_lvl, ai) in act_targets {
        if out.len() >= opts.max_witnesses {
            return out;
        }
        if seen_actions.contains(&(ai as u32)) {
            continue;
        }
        for &(_elvl, eid) in &edges_for_action[ai] {
            let (u, _, v) = graph.edges[eid];
            let Some(mut steps) = concrete_trace_to(model, ck, u as usize, check_constraints) else {
                continue;
            };
            let Some(next_st) = concrete_step(model, ck, &steps.last().unwrap().state, ai, v, check_constraints) else {
                continue;
            };
            steps.push(WitnessStep { action_idx: Some(ai), state: next_st });
            extend_and_record(
                steps,
                v,
                "uncovered-action",
                graph.action_names[ai].clone(),
                &mut seen_states,
                &mut seen_actions,
                &mut seen_edges,
                &mut out,
            );
            break;
        }
    }

    // Priority 2: Uncovered terminal (deadlock) states.
    let mut term_targets: Vec<(u32, u32)> = graph
        .terminal_states
        .iter()
        .copied()
        .filter(|s| !seen_states.contains(s))
        .map(|s| (ck.level_of(s as usize), s))
        .collect();
    term_targets.sort_unstable();
    for (_lvl, sid) in term_targets {
        if out.len() >= opts.max_witnesses {
            return out;
        }
        if seen_states.contains(&sid) {
            continue;
        }
        let Some(steps) = concrete_trace_to(model, ck, sid as usize, check_constraints) else {
            continue;
        };
        extend_and_record(
            steps,
            sid,
            "uncovered-terminal-state",
            format!("state#{}", sid),
            &mut seen_states,
            &mut seen_actions,
            &mut seen_edges,
            &mut out,
        );
    }

    // Priority 3: Uncovered reachable transitions (shortest first).
    let mut edge_targets: Vec<(u32, usize)> = (0..graph.edges.len())
        .filter(|eid| !seen_edges.contains(eid))
        .map(|eid| (ck.level_of(graph.edges[eid].0 as usize), eid))
        .collect();
    edge_targets.sort_unstable();
    for (_lvl, eid) in edge_targets {
        if out.len() >= opts.max_witnesses {
            return out;
        }
        if seen_edges.contains(&eid) {
            continue;
        }
        let (u, ai, v) = graph.edges[eid];
        let Some(mut steps) = concrete_trace_to(model, ck, u as usize, check_constraints) else {
            continue;
        };
        let Some(next_st) = concrete_step(model, ck, &steps.last().unwrap().state, ai as usize, v, check_constraints) else {
            continue;
        };
        steps.push(WitnessStep { action_idx: Some(ai as usize), state: next_st });
        extend_and_record(
            steps,
            v,
            "uncovered-transition",
            format!("state#{} --{}--> state#{}", u, graph.action_names[ai as usize], v),
            &mut seen_states,
            &mut seen_actions,
            &mut seen_edges,
            &mut out,
        );
    }

    out
}

// ---------------------------------------------------------------------------------------------
// Pillar 4: Spec-level AST Mutation Testing
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum MutDir {
    Strengthen,
    Effect,
    Weaken,
}

impl MutDir {
    fn as_str(self) -> &'static str {
        match self {
            MutDir::Strengthen => "strengthen",
            MutDir::Effect => "effect",
            MutDir::Weaken => "weaken",
        }
    }
}

struct MutantSpec {
    id: String,
    op: MutOp,
    direction: MutDir,
    action_name: String,
    affected_actions: Vec<usize>,
    loc: Loc,
    module: String,
    description: String,
    mutated_var: Option<String>,
    actions: Vec<Action>,
}

struct MutantSurvivor {
    id: String,
    op: &'static str,
    direction: &'static str,
    action: String,
    loc: Loc,
    module: String,
    description: String,
    touches_covered_action: bool,
    diagnosis: String,
}

struct MutationReport {
    mutants_generated: usize,
    equivalent: usize,
    equiv_check_skipped: bool,
    equiv_check_skip_reason: Option<String>,
    invalid: usize,
    inconclusive: usize,
    pos_tested: usize,
    pos_killed: usize,
    pos_invalid: usize,
    pos_inconclusive: usize,
    neg_tested: usize,
    neg_killed: usize,
    neg_invalid: usize,
    neg_inconclusive: usize,
    survivors: Vec<MutantSurvivor>,
    unique_kills_by_outcome: Vec<usize>,
    pos_kills_by_outcome: Vec<Vec<usize>>,
}

fn has_prime(n: &Node) -> bool {
    match &n.e {
        E::Op(K::Prime | K::Unchanged, _) => true,
        E::Op(_, args) => args.iter().any(has_prime),
        E::App { args, .. } => args.iter().any(has_prime),
        E::Case { arms, other } => {
            arms.iter().any(|(c, e)| has_prime(c) || has_prime(e)) || other.as_deref().is_some_and(has_prime)
        }
        E::Let { body, .. } => has_prime(body),
        E::Quant { bounds, body, .. } | E::SetMap { bounds, e: body } => {
            bounds.iter().any(|b| b.set.as_deref().is_some_and(has_prime)) || has_prime(body)
        }
        E::Choose { bound, body } | E::SetFilter { bound, pred: body } => {
            bound.set.as_deref().is_some_and(has_prime) || has_prime(body)
        }
        E::FnDef { bounds, body, .. } => {
            bounds.iter().any(|b| b.set.as_deref().is_some_and(has_prime)) || has_prime(body)
        }
        E::Rec(fs, _) | E::RecSet(fs) => fs.iter().any(|(_, v)| has_prime(v)),
        E::Except { base, updates } => {
            has_prime(base) || updates.iter().any(|(ks, v)| ks.iter().any(has_prime) || has_prime(v))
        }
        E::FnApp { f, args } => has_prime(f) || args.iter().any(has_prime),
        E::Dot { e, .. } | E::Lambda { body: e, .. } | E::TQuant { body: e, .. } => has_prime(e),
        _ => false,
    }
}

fn clone_wrap(w: &Wrap) -> Wrap {
    match w {
        Wrap::Label(n, ps) => Wrap::Label(*n, ps.clone()),
        Wrap::Bullet(b, l) => Wrap::Bullet(*b, *l),
    }
}

fn clone_bound(b: &Bound) -> Bound {
    Bound {
        names: b.names.clone(),
        tuple: b.tuple.clone(),
        set: b.set.as_deref().map(|s| Box::new(clone_node(s))),
    }
}

fn clone_node(n: &Node) -> Node {
    let e = match &n.e {
        E::Num(v) => E::Num(*v),
        E::Str(s, id) => E::Str(s.clone(), Cell::new(id.get())),
        E::Bool(b) => E::Bool(*b),
        E::At => E::At,
        E::StepRef => E::StepRef,
        E::AssumeProve => E::AssumeProve,
        E::App { name, args, sel: _, r, implicit } => E::App {
            name: *name,
            args: args.iter().map(clone_node).collect(),
            sel: None,
            r: Cell::new(r.get()),
            implicit: *implicit,
        },
        E::Op(k, args) => E::Op(*k, args.iter().map(clone_node).collect()),
        E::Case { arms, other } => E::Case {
            arms: arms.iter().map(|(c, b)| (clone_node(c), clone_node(b))).collect(),
            other: other.as_deref().map(|o| Box::new(clone_node(o))),
        },
        E::Let { defs, body } => E::Let { defs: *defs, body: *body },
        E::Quant { forall, bounds, body } => E::Quant {
            forall: *forall,
            bounds: bounds.iter().map(clone_bound).collect(),
            body: Box::new(clone_node(body)),
        },
        E::Choose { bound, body } => E::Choose { bound: clone_bound(bound), body: Box::new(clone_node(body)) },
        E::SetFilter { bound, pred } => E::SetFilter { bound: clone_bound(bound), pred: Box::new(clone_node(pred)) },
        E::SetMap { e, bounds } => E::SetMap { e: Box::new(clone_node(e)), bounds: bounds.iter().map(clone_bound).collect() },
        E::FnDef { bounds, body, recname, is_rec } => E::FnDef {
            bounds: bounds.iter().map(clone_bound).collect(),
            body: Box::new(clone_node(body)),
            recname: *recname,
            is_rec: Cell::new(is_rec.get()),
        },
        E::Rec(fs, _) => E::Rec(fs.iter().map(|(k, v)| (*k, clone_node(v))).collect(), OnceCell::new()),
        E::RecSet(fs) => E::RecSet(fs.iter().map(|(k, v)| (*k, clone_node(v))).collect()),
        E::Except { base, updates } => E::Except {
            base: Box::new(clone_node(base)),
            updates: updates.iter().map(|(ks, v)| (ks.iter().map(clone_node).collect(), clone_node(v))).collect(),
        },
        E::FnApp { f, args } => E::FnApp { f: Box::new(clone_node(f)), args: args.iter().map(clone_node).collect() },
        E::Dot { e, field } => E::Dot { e: Box::new(clone_node(e)), field: *field },
        E::Lambda { params, body } => E::Lambda { params: params.clone(), body: Box::new(clone_node(body)) },
        E::TQuant { names, body } => E::TQuant { names: names.clone(), body: Box::new(clone_node(body)) },
    };
    Node {
        loc: n.loc,
        module: Cell::new(n.module.get()),
        lvl: Cell::new(-1),
        tf: Cell::new(-1),
        op_arg: Cell::new(n.op_arg.get()),
        ld: Cell::new(n.ld.get()),
        junction: n.junction,
        paren: n.paren,
        wraps: n.wraps.iter().map(clone_wrap).collect(),
        e,
    }
}

/// Clones `root`, replacing the single target node `target_ptr` with `replacement`.
fn replace_node(root: &Node, target_ptr: usize, replacement: &Node) -> (Node, bool) {
    if (root as *const Node as usize) == target_ptr {
        return (clone_node(replacement), true);
    }
    let mut hit = false;
    let mut rec = |c: &Node| -> Node {
        if hit {
            clone_node(c)
        } else {
            let (nc, h) = replace_node(c, target_ptr, replacement);
            if h {
                hit = true;
            }
            nc
        }
    };
    let e = match &root.e {
        E::Op(k, args) => E::Op(*k, args.iter().map(&mut rec).collect()),
        E::App { name, args, sel: _, r, implicit } => E::App {
            name: *name,
            args: args.iter().map(&mut rec).collect(),
            sel: None,
            r: Cell::new(r.get()),
            implicit: *implicit,
        },
        E::Case { arms, other } => E::Case {
            arms: arms.iter().map(|(c, b)| (rec(c), rec(b))).collect(),
            other: other.as_deref().map(|o| Box::new(rec(o))),
        },
        E::Quant { forall, bounds, body } => {
            let nb = bounds
                .iter()
                .map(|b| Bound { names: b.names.clone(), tuple: b.tuple.clone(), set: b.set.as_deref().map(|s| Box::new(rec(s))) })
                .collect();
            E::Quant { forall: *forall, bounds: nb, body: Box::new(rec(body)) }
        }
        E::Let { defs, body } => {
            let (nb, h) = replace_node(body, target_ptr, replacement);
            if h {
                hit = true;
                E::Let { defs: *defs, body: Box::leak(Box::new(nb)) }
            } else {
                E::Let { defs: *defs, body: *body }
            }
        }
        E::Except { base, updates } => E::Except {
            base: Box::new(rec(base)),
            updates: updates.iter().map(|(ks, v)| (ks.iter().map(&mut rec).collect(), rec(v))).collect(),
        },
        E::FnApp { f, args } => E::FnApp { f: Box::new(rec(f)), args: args.iter().map(&mut rec).collect() },
        E::Dot { e, field } => E::Dot { e: Box::new(rec(e)), field: *field },
        E::Rec(fs, _) => E::Rec(fs.iter().map(|(k, v)| (*k, rec(v))).collect(), OnceCell::new()),
        _ => return (clone_node(root), false),
    };
    let node = Node {
        loc: root.loc,
        module: Cell::new(root.module.get()),
        lvl: Cell::new(-1),
        tf: Cell::new(-1),
        op_arg: Cell::new(root.op_arg.get()),
        ld: Cell::new(root.ld.get()),
        junction: root.junction,
        paren: root.paren,
        wraps: root.wraps.iter().map(clone_wrap).collect(),
        e,
    };
    // Keep unused imports silent if LetDef/DefNode/InstNode aren't constructed.
    let _ = (std::any::TypeId::of::<DefNode>(), std::any::TypeId::of::<InstNode>(), std::any::TypeId::of::<LetDef>());
    if !hit {
        node.lvl.set(root.lvl.get());
    }
    (node, hit)
}

fn var_name_of(n: &Node) -> Option<String> {
    match &n.e {
        E::App { name, args, .. } if args.is_empty() => Some(name_str(*name).to_string()),
        _ => None,
    }
}

struct AstMutSite {
    target_ptr: usize,
    op: MutOp,
    direction: MutDir,
    loc: Loc,
    module: String,
    description: String,
    mutated_var: Option<String>,
    replacement: Node,
}

fn collect_mut_sites(n: &Node, in_rhs_of_prime: bool, enabled: &[MutOp], out: &mut Vec<AstMutSite>) {
    let mod_str = n.module_str().unwrap_or_default();
    match &n.e {
        E::Op(K::And, args) => {
            for a in args {
                let primed = has_prime(a);
                if !primed {
                    if enabled.contains(&MutOp::GuardNegate) {
                        let repl = Node::new(a.loc, E::Op(K::Not, vec![clone_node(a)]));
                        out.push(AstMutSite {
                            target_ptr: a as *const Node as usize,
                            op: MutOp::GuardNegate,
                            direction: MutDir::Strengthen,
                            loc: a.loc,
                            module: mod_str.clone(),
                            description: format!("Negated guard conjunct at line {}", a.loc[0]),
                            mutated_var: None,
                            replacement: repl,
                        });
                    }
                    if enabled.contains(&MutOp::GuardDrop) {
                        let repl = Node::new(a.loc, E::Bool(true));
                        out.push(AstMutSite {
                            target_ptr: a as *const Node as usize,
                            op: MutOp::GuardDrop,
                            direction: MutDir::Weaken,
                            loc: a.loc,
                            module: mod_str.clone(),
                            description: format!("Dropped guard conjunct at line {}", a.loc[0]),
                            mutated_var: None,
                            replacement: repl,
                        });
                    }
                }
                collect_mut_sites(a, in_rhs_of_prime, enabled, out);
            }
            if !has_prime(n) && enabled.contains(&MutOp::GuardBoundary) && args.len() == 2 {
                let repl = Node::new(n.loc, E::Op(K::Or, args.iter().map(clone_node).collect()));
                out.push(AstMutSite {
                    target_ptr: n as *const Node as usize,
                    op: MutOp::GuardBoundary,
                    direction: MutDir::Weaken,
                    loc: n.loc,
                    module: mod_str,
                    description: format!("Weakened /\\ to \\/ in guard at line {}", n.loc[0]),
                    mutated_var: None,
                    replacement: repl,
                });
            }
        }
        E::Op(K::Or, args) => {
            if !has_prime(n) && enabled.contains(&MutOp::GuardBoundary) && args.len() == 2 {
                let repl = Node::new(n.loc, E::Op(K::And, args.iter().map(clone_node).collect()));
                out.push(AstMutSite {
                    target_ptr: n as *const Node as usize,
                    op: MutOp::GuardBoundary,
                    direction: MutDir::Strengthen,
                    loc: n.loc,
                    module: mod_str,
                    description: format!("Strengthened \\/ to /\\ in guard at line {}", n.loc[0]),
                    mutated_var: None,
                    replacement: repl,
                });
            }
            for a in args {
                collect_mut_sites(a, in_rhs_of_prime, enabled, out);
            }
        }
        E::Op(k @ (K::Eq | K::In), args) if args.len() == 2 => {
            if let E::Op(K::Prime, p_args) = &args[0].e {
                if p_args.len() == 1 && enabled.contains(&MutOp::EffectUnchanged) {
                    let vname = var_name_of(&p_args[0]);
                    let repl = Node::new(n.loc, E::Op(K::Unchanged, vec![clone_node(&p_args[0])]));
                    out.push(AstMutSite {
                        target_ptr: n as *const Node as usize,
                        op: MutOp::EffectUnchanged,
                        direction: MutDir::Effect,
                        loc: n.loc,
                        module: mod_str.clone(),
                        description: format!(
                            "Replaced update to {}' with UNCHANGED at line {}",
                            vname.as_deref().unwrap_or("var"),
                            n.loc[0]
                        ),
                        mutated_var: vname,
                        replacement: repl,
                    });
                }
                collect_mut_sites(&args[1], true, enabled, out);
            } else {
                if !has_prime(n) && enabled.contains(&MutOp::GuardBoundary) {
                    let (swapped, desc) = match k {
                        K::Eq => (K::Ne, "Swapped = to /= in guard"),
                        K::In => (K::NotIn, "Swapped \\in to \\notin in guard"),
                        _ => unreachable!(),
                    };
                    let repl = Node::new(n.loc, E::Op(swapped, args.iter().map(clone_node).collect()));
                    out.push(AstMutSite {
                        target_ptr: n as *const Node as usize,
                        op: MutOp::GuardBoundary,
                        direction: MutDir::Strengthen,
                        loc: n.loc,
                        module: mod_str,
                        description: format!("{} at line {}", desc, n.loc[0]),
                        mutated_var: None,
                        replacement: repl,
                    });
                }
                for a in args {
                    collect_mut_sites(a, in_rhs_of_prime, enabled, out);
                }
            }
        }
        E::Op(k @ (K::Ne | K::NotIn), args) if args.len() == 2 && !has_prime(n) => {
            if enabled.contains(&MutOp::GuardBoundary) {
                let (swapped, desc) = match k {
                    K::Ne => (K::Eq, "Swapped /= to = in guard"),
                    K::NotIn => (K::In, "Swapped \\notin to \\in in guard"),
                    _ => unreachable!(),
                };
                let repl = Node::new(n.loc, E::Op(swapped, args.iter().map(clone_node).collect()));
                out.push(AstMutSite {
                    target_ptr: n as *const Node as usize,
                    op: MutOp::GuardBoundary,
                    direction: MutDir::Strengthen,
                    loc: n.loc,
                    module: mod_str,
                    description: format!("{} at line {}", desc, n.loc[0]),
                    mutated_var: None,
                    replacement: repl,
                });
            }
        }
        E::Op(k @ (K::Cup | K::Diff), args) if in_rhs_of_prime && enabled.contains(&MutOp::EffectOp) && args.len() == 2 => {
            let swapped = if *k == K::Cup { K::Diff } else { K::Cup };
            let repl = Node::new(n.loc, E::Op(swapped, args.iter().map(clone_node).collect()));
            out.push(AstMutSite {
                target_ptr: n as *const Node as usize,
                op: MutOp::EffectOp,
                direction: MutDir::Effect,
                loc: n.loc,
                module: mod_str,
                description: format!("Swapped set operator in primed RHS at line {}", n.loc[0]),
                mutated_var: None,
                replacement: repl,
            });
            for a in args {
                collect_mut_sites(a, in_rhs_of_prime, enabled, out);
            }
        }
        E::Bool(b) if in_rhs_of_prime && enabled.contains(&MutOp::EffectOp) => {
            let repl = Node::new(n.loc, E::Bool(!b));
            out.push(AstMutSite {
                target_ptr: n as *const Node as usize,
                op: MutOp::EffectOp,
                direction: MutDir::Effect,
                loc: n.loc,
                module: mod_str,
                description: format!("Flipped boolean literal {} -> {} in primed RHS at line {}", b, !b, n.loc[0]),
                mutated_var: None,
                replacement: repl,
            });
        }
        E::Op(_, args) => {
            for a in args {
                collect_mut_sites(a, in_rhs_of_prime, enabled, out);
            }
        }
        E::Quant { body, .. } => collect_mut_sites(body, in_rhs_of_prime, enabled, out),
        E::Let { body, .. } => collect_mut_sites(body, in_rhs_of_prime, enabled, out),
        _ => {}
    }
}

fn generate_mutants(model: &Model, opts: &AuditOptions) -> Vec<MutantSpec> {
    let mut mutants: Vec<MutantSpec> = vec![];

    // 1. action-drop grouped by part_name().
    if opts.mutant_ops.contains(&MutOp::ActionDrop) {
        let mut by_part: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (ai, a) in model.actions.iter().enumerate() {
            by_part.entry(a.part_name().to_string()).or_default().push(ai);
        }
        for (pname, indices) in by_part {
            if mutants.len() >= opts.max_mutants {
                return mutants;
            }
            let first = &model.actions[indices[0]];
            let remaining: Vec<Action> = model
                .actions
                .iter()
                .enumerate()
                .filter(|(i, _)| !indices.contains(i))
                .map(|(_, a)| a.clone())
                .collect();
            let id = format!("M{:03}", mutants.len() + 1);
            mutants.push(MutantSpec {
                id,
                op: MutOp::ActionDrop,
                direction: MutDir::Strengthen,
                action_name: pname.clone(),
                affected_actions: indices,
                loc: first.loc,
                module: first.module.clone(),
                description: format!("Dropped action {}", pname),
                mutated_var: None,
                actions: remaining,
            });
        }
    }

    // 2. AST-level mutations deduplicated by (target_ptr, op) across parameterized actions.
    let mut seen_sites: HashSet<(usize, MutOp)> = HashSet::new();
    // Group actions by root AST pointer so parameterized instances share one spec-level mutant.
    let mut by_root: Vec<(usize, Vec<usize>)> = vec![];
    let mut root_pos: HashMap<usize, usize> = HashMap::new();
    for (ai, a) in model.actions.iter().enumerate() {
        let ptr = a.e as *const Node as usize;
        match root_pos.get(&ptr) {
            Some(&idx) => by_root[idx].1.push(ai),
            None => {
                let idx = by_root.len();
                root_pos.insert(ptr, idx);
                by_root.push((ptr, vec![ai]));
            }
        }
    }

    for (_root_ptr, action_indices) in by_root {
        let rep_action = &model.actions[action_indices[0]];
        let mut sites = vec![];
        collect_mut_sites(rep_action.e, false, &opts.mutant_ops, &mut sites);
        for site in sites {
            if mutants.len() >= opts.max_mutants {
                return mutants;
            }
            if !seen_sites.insert((site.target_ptr, site.op)) {
                continue;
            }
            let (mutated_root, hit) = replace_node(rep_action.e, site.target_ptr, &site.replacement);
            if !hit {
                continue;
            }
            let leaked: N = Box::leak(Box::new(mutated_root));
            let mut new_actions = model.actions.clone();
            for &ai in &action_indices {
                new_actions[ai].e = leaked;
            }
            let id = format!("M{:03}", mutants.len() + 1);
            mutants.push(MutantSpec {
                id,
                op: site.op,
                direction: site.direction,
                action_name: rep_action.part_name().to_string(),
                affected_actions: action_indices.clone(),
                loc: site.loc,
                module: if site.module.is_empty() { rep_action.module.clone() } else { site.module },
                description: site.description,
                mutated_var: site.mutated_var,
                actions: new_actions,
            });
        }
    }

    mutants
}

fn state_hash_raw(s: &StateRef, nvars: usize) -> R<u64> {
    let mut h = Hasher::new();
    s.with(|vals| -> R<()> {
        for v in &vals[..nvars] {
            h.value(v)?;
        }
        Ok(())
    })?;
    Ok(h.finish())
}

fn is_equivalent_mutant(model: &Model, ck_mut: &Checker<'_>, ck_graph: &Checker<'_>, m: &MutantSpec) -> bool {
    let n = model.vars.len();
    let mut orig_s = vec![];
    let mut orig_a = vec![];
    let mut mut_s = vec![];
    let mut mut_a = vec![];
    for sid in 0..ck_graph.head {
        let s = ck_graph.state_at(sid);
        orig_s.clear();
        orig_a.clear();
        mut_s.clear();
        mut_a.clear();
        if ck_mut.successors_for_actions(&s, &model.actions, &mut orig_s, &mut orig_a).is_err() {
            return false;
        }
        if ck_mut.successors_for_actions(&s, &m.actions, &mut mut_s, &mut mut_a).is_err() {
            return false;
        }
        // Compare action-labeled transition sets (part_name, part_params, successor_hash) so
        // removing or altering a distinct action is never misclassified as equivalent even when
        // another action produces the same successor states.
        let mut h_orig: Vec<(&str, &str, u64)> = Vec::with_capacity(orig_s.len());
        for (st, &ai) in orig_s.iter().zip(orig_a.iter()) {
            let act = &model.actions[ai as usize];
            match state_hash_raw(st, n) {
                Ok(h) => h_orig.push((act.part_name(), act.part_params(), h)),
                Err(_) => return false,
            }
        }
        let mut h_mut: Vec<(&str, &str, u64)> = Vec::with_capacity(mut_s.len());
        for (st, &ai) in mut_s.iter().zip(mut_a.iter()) {
            let act = &m.actions[ai as usize];
            match state_hash_raw(st, n) {
                Ok(h) => h_mut.push((act.part_name(), act.part_params(), h)),
                Err(_) => return false,
            }
        }
        h_orig.sort_unstable();
        h_orig.dedup();
        h_mut.sort_unstable();
        h_mut.dedup();
        if h_orig != h_mut {
            return false;
        }
    }
    true
}

const AUTO_EQUIV_MAX_STATES: usize = 20_000;

fn run_mutation_testing(
    model: &Model,
    ck_graph: &Checker<'_>,
    graph: &CoverageGraph,
    outcomes: &[TraceOutcome],
    covered_actions: &BTreeSet<u32>,
    opts: &AuditOptions,
) -> MutationReport {
    let mutants = generate_mutants(model, opts);
    // Reuse `ck_graph` directly: `successors_for_actions` and `check_obs_with_actions` use the
    // tree-walker and avoid creating a second `Checker::new` (which would reset thread-local `hashcons`).
    let ck_mut = ck_graph;

    let constraint_mismatch = !opts.conform.constraints && (!model.constraints.is_empty() || !model.action_constraints.is_empty());
    let lossy_reduction = model.view.is_some() || model.symmetry.is_some() || constraint_mismatch;
    let (do_equiv, equiv_check_skipped, equiv_check_skip_reason) = if opts.check_equiv == Some(false) {
        (false, true, Some("disabled via -no-check-equiv".to_string()))
    } else if lossy_reduction {
        let why = if constraint_mismatch {
            "skipped because -noconstraints differs from model CONSTRAINT/ACTION_CONSTRAINT on the state graph; equivalence cannot be proven"
        } else {
            "skipped because VIEW/SYMMETRY state reduction is active; equivalence cannot be proven on quotient states"
        };
        (false, true, Some(why.to_string()))
    } else if !graph.complete {
        (
            false,
            true,
            Some(format!(
                "skipped because state graph is truncated ({} states explored); equivalence cannot be proven on an incomplete graph",
                graph.states
            )),
        )
    } else if opts.check_equiv.is_none() && graph.states > AUTO_EQUIV_MAX_STATES {
        (
            false,
            true,
            Some(format!(
                "auto-disabled above {} state threshold ({} states; pass -check-equiv to force)",
                AUTO_EQUIV_MAX_STATES, graph.states
            )),
        )
    } else {
        (true, false, None)
    };

    // Build inverted index: action_idx -> indices of live positive traces touching that action.
    let mut action_to_pos: Vec<Vec<usize>> = vec![vec![]; model.actions.len()];
    let mut live_neg: Vec<usize> = vec![];
    for (ti, o) in outcomes.iter().enumerate() {
        if o.kind == TraceKind::Positive && o.verdict == "live" {
            for &ai in &o.may.actions {
                if (ai as usize) < action_to_pos.len() {
                    action_to_pos[ai as usize].push(ti);
                }
            }
        } else if o.kind == TraceKind::Negative && o.verdict == "live-negative" {
            live_neg.push(ti);
        }
    }

    let mut equivalent = 0usize;
    let mut pos_tested = 0usize;
    let mut pos_killed = 0usize;
    let mut pos_invalid = 0usize;
    let mut pos_inconclusive = 0usize;
    let mut neg_tested = 0usize;
    let mut neg_killed = 0usize;
    let mut neg_invalid = 0usize;
    let mut neg_inconclusive = 0usize;
    let mut survivors: Vec<MutantSurvivor> = vec![];
    let mut unique_kills_by_outcome: Vec<usize> = vec![0; outcomes.len()];
    let mut pos_kills_by_outcome: Vec<Vec<usize>> = vec![vec![]; outcomes.len()];

    for (mi, m) in mutants.iter().enumerate() {
        if do_equiv && is_equivalent_mutant(model, &ck_mut, ck_graph, m) {
            equivalent += 1;
            continue;
        }

        // Candidate positive traces touching any affected action.
        let mut cand_pos: Vec<usize> = vec![];
        for &ai in &m.affected_actions {
            if ai < action_to_pos.len() {
                cand_pos.extend_from_slice(&action_to_pos[ai]);
            }
        }
        cand_pos.sort_unstable();
        cand_pos.dedup();

        let touches_covered = m.affected_actions.iter().any(|&ai| covered_actions.contains(&(ai as u32)));

        match m.direction {
            MutDir::Strengthen | MutDir::Effect => {
                let mut killers: Vec<usize> = vec![];
                let mut had_error = false;
                let mut had_limit = false;
                for &ti in &cand_pos {
                    let rep = check_obs_with_actions(model, &ck_mut, &m.actions, &outcomes[ti].obs, &opts.conform);
                    match rep.status {
                        "mismatch" | "invariant" | "property" => killers.push(ti),
                        "conforms" => {}
                        "limit" => had_limit = true,
                        _ => had_error = true,
                    }
                }
                if !killers.is_empty() {
                    pos_tested += 1;
                    pos_killed += 1;
                    for &kti in &killers {
                        pos_kills_by_outcome[kti].push(mi);
                    }
                    if killers.len() == 1 {
                        unique_kills_by_outcome[killers[0]] += 1;
                    }
                } else if had_error {
                    pos_invalid += 1;
                } else if had_limit {
                    pos_inconclusive += 1;
                } else {
                    pos_tested += 1;
                    let diagnosis = if !touches_covered {
                        format!("Action {} is not covered by any live positive trace.", m.action_name)
                    } else if let Some(v) = &m.mutated_var {
                        format!(
                            "Action {} is executed by {} trace(s), but none observe variable `{}` closely enough to detect UNCHANGED.",
                            m.action_name,
                            cand_pos.len(),
                            v
                        )
                    } else {
                        format!(
                            "Action {} is executed by {} trace(s), but assertions/observations did not distinguish this mutation.",
                            m.action_name,
                            cand_pos.len()
                        )
                    };
                    survivors.push(MutantSurvivor {
                        id: m.id.clone(),
                        op: m.op.as_str(),
                        direction: m.direction.as_str(),
                        action: m.action_name.clone(),
                        loc: m.loc,
                        module: m.module.clone(),
                        description: m.description.clone(),
                        touches_covered_action: touches_covered,
                        diagnosis,
                    });
                }
            }
            MutDir::Weaken => {
                if !live_neg.is_empty() {
                    let mut killers: Vec<usize> = vec![];
                    let mut had_error = false;
                    let mut had_limit = false;
                    for &ti in &live_neg {
                        let rep = check_obs_with_actions(model, &ck_mut, &m.actions, &outcomes[ti].obs, &opts.conform);
                        match rep.status {
                            "conforms" => killers.push(ti),
                            "mismatch" | "invariant" | "property" => {}
                            "limit" => had_limit = true,
                            _ => had_error = true,
                        }
                    }
                    if !killers.is_empty() {
                        neg_tested += 1;
                        neg_killed += 1;
                        if killers.len() == 1 {
                            unique_kills_by_outcome[killers[0]] += 1;
                        }
                    } else if had_error {
                        neg_invalid += 1;
                    } else if had_limit {
                        neg_inconclusive += 1;
                    } else {
                        neg_tested += 1;
                        survivors.push(MutantSurvivor {
                            id: m.id.clone(),
                            op: m.op.as_str(),
                            direction: m.direction.as_str(),
                            action: m.action_name.clone(),
                            loc: m.loc,
                            module: m.module.clone(),
                            description: m.description.clone(),
                            touches_covered_action: touches_covered,
                            diagnosis: format!(
                                "No negative trace exercised the weakened guard on {} (add a -negative-trace that should be rejected).",
                                m.action_name
                            ),
                        });
                    }
                }
            }
        }
    }

    MutationReport {
        mutants_generated: mutants.len(),
        equivalent,
        equiv_check_skipped,
        equiv_check_skip_reason,
        invalid: pos_invalid + neg_invalid,
        inconclusive: pos_inconclusive + neg_inconclusive,
        pos_tested,
        pos_killed,
        pos_invalid,
        pos_inconclusive,
        neg_tested,
        neg_killed,
        neg_invalid,
        neg_inconclusive,
        survivors,
        unique_kills_by_outcome,
        pos_kills_by_outcome,
    }
}

// ---------------------------------------------------------------------------------------------
// Report assembly, JSON, and human output
// ---------------------------------------------------------------------------------------------

fn js(s: &str) -> Json {
    Json::Str(s.to_string())
}
fn ju(n: usize) -> Json {
    Json::Int(n as i64)
}
fn pct(num: usize, den: usize) -> Json {
    if den == 0 {
        Json::Num(100.0)
    } else {
        let clamped = num.min(den);
        let v = ((clamped as f64) * 10000.0 / (den as f64)).round() / 100.0;
        Json::Num(v)
    }
}

fn format_trace_error(rep: &Report) -> String {
    match rep.line {
        Some(l) if !rep.message.starts_with("line ") => format!("line {}: {}", l, rep.message),
        _ => rep.message.clone(),
    }
}

fn dedup_trace_ids(inputs: &mut [TraceInput]) {
    let mut used: HashSet<String> = HashSet::with_capacity(inputs.len());
    let mut next_suffix: HashMap<String, usize> = HashMap::new();
    for inp in inputs.iter_mut() {
        let base = inp.id.clone();
        if used.insert(inp.id.clone()) {
            continue;
        }
        let c = next_suffix.entry(base.clone()).or_insert(2);
        loop {
            let cand = format!("{}#{}", base, *c);
            *c += 1;
            if used.insert(cand.clone()) {
                inp.id = cand;
                break;
            }
        }
    }
}

fn unique_trace_ids(inputs: &[TraceInput]) -> Vec<String> {
    let mut used: HashSet<String> = HashSet::with_capacity(inputs.len());
    let mut next_suffix: HashMap<String, usize> = HashMap::new();
    let mut out: Vec<String> = Vec::with_capacity(inputs.len());
    for inp in inputs {
        if used.insert(inp.id.clone()) {
            out.push(inp.id.clone());
            continue;
        }
        let c = next_suffix.entry(inp.id.clone()).or_insert(2);
        loop {
            let cand = format!("{}#{}", inp.id, *c);
            *c += 1;
            if used.insert(cand.clone()) {
                out.push(cand);
                break;
            }
        }
    }
    out
}

pub struct AuditReport {
    pub exit_code: i32,
    pub json: String,
    pub text: String,
}

pub fn run_audit(model: &Model, inputs: &[TraceInput], opts: &AuditOptions, host: &HostRef) -> Result<AuditReport, Box<Fail>> {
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
                    "Spec violates invariant {} during graph build (pass -noinvariants to audit traces anyway).",
                    check_res.name.unwrap_or_default()
                ),
            }));
        }
        other => {
            return Err(Box::new(Fail::Check {
                status: other,
                message: check_res.message.unwrap_or_else(|| format!("Model check stopped with status {}", other)),
            }));
        }
    }

    let want_pairs = opts.granularity == Granularity::Pairs;
    let graph = CoverageGraph::build(model, &ck, want_pairs);
    let constraint_mismatch = !opts.conform.constraints && (!model.constraints.is_empty() || !model.action_constraints.is_empty());
    let lossy_reduction = model.view.is_some() || model.symmetry.is_some() || constraint_mismatch;
    let exact_graph = graph.complete && !lossy_reduction;

    // Guarantee unique trace IDs even if `run_audit` is invoked directly via the Rust API.
    let dedup_ids = unique_trace_ids(inputs);

    // Pillar 1 & 2: Analyze every trace against the single Checker.
    let mut outcomes: Vec<TraceOutcome> = Vec::with_capacity(inputs.len());
    for (inp_idx, inp) in inputs.iter().enumerate() {
        let trace_id = dedup_ids[inp_idx].clone();
        let text = match &inp.content {
            Ok(t) => t,
            Err(e) => {
                let msg = format!("cannot read trace file {}", e);
                let rep = Report {
                    status: "trace-error",
                    message: msg.clone(),
                    observations: 0,
                    ignored: 0,
                    matched: 0,
                    candidates: 0,
                    failed: None,
                    last_matched: None,
                    before: vec![],
                    nearest: vec![],
                    enabled: vec![],
                    enabled_more: 0,
                    hints: vec![],
                    notes: vec![],
                    name: None,
                    line: None,
                    behavior: None,
                    max_candidates: 0,
                    ambiguous_steps: 0,
                };
                outcomes.push(TraceOutcome {
                    id: trace_id,
                    path: inp.path.clone(),
                    kind: inp.kind,
                    verdict: "trace-error",
                    reason: Some(msg.clone()),
                    observations: 0,
                    effective_steps: 0,
                    stutter_steps: 0,
                    self_loop_only: false,
                    max_candidates: 0,
                    final_candidates: 0,
                    ambiguous_steps: 0,
                    has_ungraphed: false,
                    may: CovSet::default(),
                    must: CovSet::default(),
                    unique_states: 0,
                    unique_actions: 0,
                    unique_edges: 0,
                    unique_pairs: 0,
                    obs: vec![],
                    report: rep,
                    dead_message: Some(msg),
                });
                continue;
            }
        };

        let track_dag = inp.kind == TraceKind::Positive;
        let analysis = analyze_trace_with_checker(model, &ck, text, &opts.conform, track_dag);
        let observations = analysis.report.observations;
        let max_cands = analysis.max_candidates;
        let final_cands = analysis.report.candidates;
        let amb_steps = analysis.ambiguous_steps;

        let mut has_ungraphed = false;
        let (verdict, reason, dead_msg, may, must, eff_steps, stut_steps, self_loop_only) = match inp.kind {
            TraceKind::Positive => match analysis.report.status {
                "trace-error" => {
                    let detail = format_trace_error(&analysis.report);
                    (
                        "trace-error",
                        Some(detail.clone()),
                        Some(detail),
                        CovSet::default(),
                        CovSet::default(),
                        0,
                        0,
                        false,
                    )
                }
                "limit" => (
                    "limit",
                    Some("candidate-limit".into()),
                    Some(analysis.report.message.clone()),
                    CovSet::default(),
                    CovSet::default(),
                    0,
                    0,
                    false,
                ),
                "invariant" | "property" | "assumption" => (
                    "spec-violation",
                    analysis.report.name.clone(),
                    Some(analysis.report.message.clone()),
                    CovSet::default(),
                    CovSet::default(),
                    0,
                    0,
                    false,
                ),
                "mismatch" => {
                    if analysis.report.matched == 0 {
                        let mid_matches = analysis.obs.first().map(|o| count_reachable_matches(&ck, o)).unwrap_or(0);
                        if mid_matches > 0 {
                            (
                                "dead-init",
                                Some("reachable-midstate-not-init".into()),
                                Some(format!(
                                    "No initial state matches line {}, but {} reachable non-initial spec state(s) do.",
                                    analysis.report.line.unwrap_or(1),
                                    mid_matches
                                )),
                                CovSet::default(),
                                CovSet::default(),
                                0,
                                0,
                                false,
                            )
                        } else if exact_graph {
                            (
                                "dead-init",
                                Some("impossible-state".into()),
                                Some(format!(
                                    "Line {} matches no reachable state of the spec (impossible state).",
                                    analysis.report.line.unwrap_or(1)
                                )),
                                CovSet::default(),
                                CovSet::default(),
                                0,
                                0,
                                false,
                            )
                        } else {
                            (
                                "dead-init",
                                Some("unmatched-init".into()),
                                Some(analysis.report.message.clone()),
                                CovSet::default(),
                                CovSet::default(),
                                0,
                                0,
                                false,
                            )
                        }
                    } else if analysis.cut > 0 {
                        let cname = analysis.cut_name.clone().unwrap_or_else(|| "CONSTRAINT".into());
                        (
                            "dead-constraint-cut",
                            Some(format!("constraint:{}", cname)),
                            Some(format!("Transition at line {} excluded by constraint {}.", analysis.report.line.unwrap_or(0), cname)),
                            CovSet::default(),
                            CovSet::default(),
                            0,
                            0,
                            false,
                        )
                    } else {
                        (
                            "dead-transition",
                            Some("impossible-transition".into()),
                            Some(analysis.report.message.clone()),
                            CovSet::default(),
                            CovSet::default(),
                            0,
                            0,
                            false,
                        )
                    }
                }
                "conforms" => {
                    let (may, must, eff, stut, sl, ungraphed) = attribute_dag(&analysis, &ck, &graph, want_pairs);
                    has_ungraphed = ungraphed;
                    if eff == 0 {
                        (
                            "vacuous-stutter",
                            Some(if observations <= 1 { "single-snapshot".into() } else { "stutter-only".into() }),
                            Some("Trace conforms without executing any non-stuttering spec action.".into()),
                            may,
                            must,
                            eff,
                            stut,
                            sl,
                        )
                    } else {
                        ("live", None, None, may, must, eff, stut, sl)
                    }
                }
                _ => (
                    "trace-error",
                    Some("eval-error".into()),
                    Some(analysis.report.message.clone()),
                    CovSet::default(),
                    CovSet::default(),
                    0,
                    0,
                    false,
                ),
            },
            TraceKind::Negative => match analysis.report.status {
                "mismatch" => ("live-negative", None, None, CovSet::default(), CovSet::default(), 0, 0, false),
                "conforms" => (
                    "dead-negative",
                    Some("negative-trace-conformed".into()),
                    Some("Negative trace unexpectedly conformed to the spec.".into()),
                    CovSet::default(),
                    CovSet::default(),
                    0,
                    0,
                    false,
                ),
                "trace-error" => {
                    let detail = format_trace_error(&analysis.report);
                    (
                        "trace-error",
                        Some(detail.clone()),
                        Some(detail),
                        CovSet::default(),
                        CovSet::default(),
                        0,
                        0,
                        false,
                    )
                }
                "limit" => (
                    "limit",
                    Some("candidate-limit".into()),
                    Some(analysis.report.message.clone()),
                    CovSet::default(),
                    CovSet::default(),
                    0,
                    0,
                    false,
                ),
                _ => (
                    "spec-violation",
                    analysis.report.name.clone(),
                    Some(analysis.report.message.clone()),
                    CovSet::default(),
                    CovSet::default(),
                    0,
                    0,
                    false,
                ),
            },
        };

        outcomes.push(TraceOutcome {
            id: trace_id,
            path: inp.path.clone(),
            kind: inp.kind,
            verdict,
            reason,
            observations,
            effective_steps: eff_steps,
            stutter_steps: stut_steps,
            self_loop_only,
            max_candidates: max_cands,
            final_candidates: final_cands,
            ambiguous_steps: amb_steps,
            has_ungraphed,
            may,
            must,
            unique_states: 0,
            unique_actions: 0,
            unique_edges: 0,
            unique_pairs: 0,
            obs: analysis.obs,
            report: analysis.report,
            dead_message: dead_msg,
        });
    }

    // Aggregate union coverage across live positive traces.
    let mut union_states_must = BTreeSet::new();
    let mut union_states_may = BTreeSet::new();
    let mut union_actions_must = BTreeSet::new();
    let mut union_actions_may = BTreeSet::new();
    let mut union_parts_must = BTreeSet::new();
    let mut union_parts_may = BTreeSet::new();
    let mut union_edges_must = BTreeSet::new();
    let mut union_edges_may = BTreeSet::new();
    let mut union_bigrams_must = BTreeSet::new();
    let mut union_bigrams_may = BTreeSet::new();
    let mut union_pairs_must = BTreeSet::new();
    let mut union_pairs_may = BTreeSet::new();

    let live_indices: Vec<usize> = outcomes
        .iter()
        .enumerate()
        .filter(|(_, o)| o.kind == TraceKind::Positive && o.verdict == "live")
        .map(|(i, _)| i)
        .collect();

    for &i in &live_indices {
        let o = &outcomes[i];
        union_states_must.extend(&o.must.states);
        union_states_may.extend(&o.may.states);
        union_actions_must.extend(&o.must.actions);
        union_actions_may.extend(&o.may.actions);
        union_parts_must.extend(&o.must.parts);
        union_parts_may.extend(&o.may.parts);
        union_edges_must.extend(&o.must.edges);
        union_edges_may.extend(&o.may.edges);
        union_bigrams_must.extend(&o.must.bigrams);
        union_bigrams_may.extend(&o.may.bigrams);
        union_pairs_must.extend(&o.must.pairs);
        union_pairs_may.extend(&o.may.pairs);
    }

    // Compute per-trace unique coverage counts (using active attribution).
    let mut state_owner_cnt: HashMap<u32, usize> = HashMap::new();
    let mut action_owner_cnt: HashMap<u32, usize> = HashMap::new();
    let mut edge_owner_cnt: HashMap<usize, usize> = HashMap::new();
    let mut pair_owner_cnt: HashMap<usize, usize> = HashMap::new();
    for &i in &live_indices {
        let cs = match opts.attribution {
            Attribution::Must => &outcomes[i].must,
            Attribution::May => &outcomes[i].may,
        };
        for &s in &cs.states {
            *state_owner_cnt.entry(s).or_insert(0) += 1;
        }
        for &a in &cs.actions {
            *action_owner_cnt.entry(a).or_insert(0) += 1;
        }
        for &e in &cs.edges {
            *edge_owner_cnt.entry(e).or_insert(0) += 1;
        }
        if graph.edge_pairs.is_some() {
            for &p in &cs.pairs {
                *pair_owner_cnt.entry(p).or_insert(0) += 1;
            }
        } else {
            for &b in &cs.bigrams {
                *pair_owner_cnt.entry(b).or_insert(0) += 1;
            }
        }
    }
    for &i in &live_indices {
        let cs = match opts.attribution {
            Attribution::Must => outcomes[i].must.clone(),
            Attribution::May => outcomes[i].may.clone(),
        };
        outcomes[i].unique_states = cs.states.iter().filter(|s| state_owner_cnt.get(s) == Some(&1)).count();
        outcomes[i].unique_actions = cs.actions.iter().filter(|a| action_owner_cnt.get(a) == Some(&1)).count();
        outcomes[i].unique_edges = cs.edges.iter().filter(|e| edge_owner_cnt.get(e) == Some(&1)).count();
        outcomes[i].unique_pairs = if graph.edge_pairs.is_some() {
            cs.pairs.iter().filter(|p| pair_owner_cnt.get(p) == Some(&1)).count()
        } else {
            cs.bigrams.iter().filter(|b| pair_owner_cnt.get(b) == Some(&1)).count()
        };
    }

    // Pillar 4 (run before redundancy ranking so uniqueMutationKills feeds into candidate rank).
    let mutation_report = if opts.check_mutation {
        let cov_acts = match opts.attribution {
            Attribution::Must => &union_actions_must,
            Attribution::May => &union_actions_may,
        };
        Some(run_mutation_testing(model, &ck, &graph, &outcomes, cov_acts, opts))
    } else {
        None
    };

    // Pillar 2: Subsumption & minimal set cover.
    let redundancy = if opts.check_redundant {
        let has_exact_pairs = graph.edge_pairs.is_some();
        let ids: Vec<String> = live_indices.iter().map(|&i| outcomes[i].id.clone()).collect();
        let obs_lens: Vec<usize> = live_indices.iter().map(|&i| outcomes[i].observations).collect();
        let max_cs: Vec<usize> = live_indices.iter().map(|&i| outcomes[i].max_candidates).collect();
        let may_ks: Vec<BTreeSet<u64>> = live_indices.iter().map(|&i| outcomes[i].may.universe_keys(opts.granularity, has_exact_pairs)).collect();
        let must_ks: Vec<BTreeSet<u64>> = live_indices.iter().map(|&i| outcomes[i].must.universe_keys(opts.granularity, has_exact_pairs)).collect();
        let ungraphed: Vec<bool> = live_indices
            .iter()
            .map(|&i| opts.granularity != Granularity::Actions && outcomes[i].has_ungraphed)
            .collect();
        let umk: Option<Vec<usize>> = mutation_report
            .as_ref()
            .map(|m| live_indices.iter().map(|&i| m.unique_kills_by_outcome[i]).collect());
        let pk: Option<Vec<Vec<usize>>> = mutation_report
            .as_ref()
            .map(|m| live_indices.iter().map(|&i| m.pos_kills_by_outcome[i].clone()).collect());
        Some(solve_set_cover(
            &ids,
            &obs_lens,
            &max_cs,
            &may_ks,
            &must_ks,
            &ungraphed,
            opts.attribution,
            umk.as_deref(),
            pk.as_deref(),
        ))
    } else {
        None
    };

    // Pillar 3: Coverage gaps & synthesized minimal witnesses.
    let witnesses = if opts.check_coverage && opts.max_witnesses > 0 {
        let (cs, ca, ce) = match opts.attribution {
            Attribution::Must => (&union_states_must, &union_actions_must, &union_edges_must),
            Attribution::May => (&union_states_may, &union_actions_may, &union_edges_may),
        };
        let ws = synthesize_witnesses(model, &ck, &graph, cs, ca, ce, opts);
        if let Some(dir) = &opts.witness_dir {
            for w in &ws {
                let p = path_join(dir, &format!("{}.jsonl", w.id));
                host.make_parent(&p);
                let data = witness_to_jsonl(model, w);
                if let Err(e) = host.write_file(&p, data.as_bytes()) {
                    return err("error", format!("failed to write witness {}: {}", p, e));
                }
            }
        }
        ws
    } else {
        vec![]
    };

    // Summary counts & exit status.
    let mut live_cnt = 0usize;
    let mut dead_cnt = 0usize;
    let mut vacuous_cnt = 0usize;
    let mut err_cnt = 0usize;
    let mut limit_cnt = 0usize;
    let mut neg_total = 0usize;
    let mut neg_live = 0usize;
    let mut neg_dead = 0usize;

    for o in &outcomes {
        match o.kind {
            TraceKind::Positive => match o.verdict {
                "live" => live_cnt += 1,
                "vacuous-stutter" => vacuous_cnt += 1,
                "trace-error" => err_cnt += 1,
                "limit" => limit_cnt += 1,
                _ => dead_cnt += 1,
            },
            TraceKind::Negative => {
                neg_total += 1;
                match o.verdict {
                    "live-negative" => neg_live += 1,
                    "dead-negative" => neg_dead += 1,
                    "trace-error" => err_cnt += 1,
                    "limit" => limit_cnt += 1,
                    _ => dead_cnt += 1,
                }
            }
        }
    }

    let exit_code = if err_cnt > 0 {
        EXIT_TRACE_ERROR
    } else if limit_cnt > 0 {
        EXIT_LIMIT
    } else if opts.check_dead && (dead_cnt > 0 || neg_dead > 0) {
        EXIT_MISMATCH
    } else {
        0
    };

    // Reconcile known reachability when graph exploration was truncated: any action executed by a
    // conforming trace is proven reachable, and untraced actions outside a truncated BFS cannot be
    // declared unreachable.
    let known_reachable_actions: Vec<bool> = (0..graph.actions_total)
        .map(|ai| graph.reachable_actions[ai] || union_actions_may.contains(&(ai as u32)))
        .collect();
    let known_reachable_parts: Vec<bool> = (0..graph.reachable_parts.len())
        .map(|pi| graph.reachable_parts[pi] || union_parts_may.contains(&pi))
        .collect();
    let known_reachable_action_cnt = known_reachable_actions.iter().filter(|&&b| b).count();
    let known_reachable_part_cnt = known_reachable_parts.iter().filter(|&&b| b).count();

    let uncovered_actions: Vec<String> = (0..graph.actions_total)
        .filter(|&ai| known_reachable_actions[ai] && !union_actions_must.contains(&(ai as u32)))
        .map(|ai| graph.action_names[ai].clone())
        .collect();
    let unreachable_actions: Vec<String> = if exact_graph {
        (0..graph.actions_total)
            .filter(|&ai| !known_reachable_actions[ai])
            .map(|ai| graph.action_names[ai].clone())
            .collect()
    } else {
        vec![]
    };
    let unexplored_actions: Vec<String> = if exact_graph {
        vec![]
    } else {
        (0..graph.actions_total)
            .filter(|&ai| !known_reachable_actions[ai])
            .map(|ai| graph.action_names[ai].clone())
            .collect()
    };

    // Build JSON output.
    let json = build_json_report(
        model,
        opts,
        &graph,
        &outcomes,
        live_cnt,
        dead_cnt,
        vacuous_cnt,
        err_cnt,
        neg_total,
        neg_live,
        neg_dead,
        known_reachable_action_cnt,
        known_reachable_part_cnt,
        &unreachable_actions,
        &unexplored_actions,
        lossy_reduction,
        &union_states_must,
        &union_states_may,
        &union_actions_must,
        &union_actions_may,
        &union_parts_must,
        &union_parts_may,
        &union_edges_must,
        &union_edges_may,
        &union_bigrams_must,
        &union_bigrams_may,
        &union_pairs_must,
        &union_pairs_may,
        &uncovered_actions,
        redundancy.as_ref(),
        &witnesses,
        mutation_report.as_ref(),
    );

    // Build human-readable report.
    let text = build_text_report(
        model,
        opts,
        &graph,
        &outcomes,
        live_cnt,
        dead_cnt,
        vacuous_cnt,
        err_cnt,
        neg_total,
        neg_live,
        neg_dead,
        known_reachable_action_cnt,
        &unreachable_actions,
        &unexplored_actions,
        lossy_reduction,
        union_states_must.len(),
        union_actions_must.len(),
        union_edges_must.len(),
        &uncovered_actions,
        redundancy.as_ref(),
        &witnesses,
        mutation_report.as_ref(),
    );

    Ok(AuditReport { exit_code, json, text })
}

#[allow(clippy::too_many_arguments)]
fn build_json_report(
    model: &Model,
    opts: &AuditOptions,
    graph: &CoverageGraph,
    outcomes: &[TraceOutcome],
    live_cnt: usize,
    dead_cnt: usize,
    vacuous_cnt: usize,
    err_cnt: usize,
    neg_total: usize,
    neg_live: usize,
    neg_dead: usize,
    known_reachable_action_cnt: usize,
    known_reachable_part_cnt: usize,
    unreachable_actions: &[String],
    unexplored_actions: &[String],
    lossy_reduction: bool,
    u_states_must: &BTreeSet<u32>,
    u_states_may: &BTreeSet<u32>,
    u_actions_must: &BTreeSet<u32>,
    u_actions_may: &BTreeSet<u32>,
    u_parts_must: &BTreeSet<usize>,
    u_parts_may: &BTreeSet<usize>,
    u_edges_must: &BTreeSet<usize>,
    u_edges_may: &BTreeSet<usize>,
    u_bigrams_must: &BTreeSet<usize>,
    u_bigrams_may: &BTreeSet<usize>,
    u_pairs_must: &BTreeSet<usize>,
    u_pairs_may: &BTreeSet<usize>,
    uncovered_actions: &[String],
    redundancy: Option<&RedundancyResult>,
    witnesses: &[SynthesizedWitness],
    mutation: Option<&MutationReport>,
) -> String {
    let graph_obj = Json::Obj(vec![
        ("complete".into(), Json::Bool(graph.complete)),
        ("states".into(), ju(graph.states)),
        ("expanded".into(), ju(graph.expanded)),
        ("transitions".into(), ju(graph.edges.len())),
        ("initialStates".into(), ju(graph.initial_states)),
        ("depth".into(), ju(graph.depth as usize)),
        ("terminalStates".into(), ju(graph.terminal_states.len())),
        ("stateEquivalence".into(), js(graph.state_equivalence)),
        ("actionsTotal".into(), ju(graph.actions_total)),
        ("actionsReachable".into(), ju(known_reachable_action_cnt)),
        ("unreachableActions".into(), Json::Arr(unreachable_actions.iter().map(|s| js(s)).collect())),
        ("unexploredActions".into(), Json::Arr(unexplored_actions.iter().map(|s| js(s)).collect())),
    ]);

    let summary_obj = Json::Obj(vec![
        ("tracesTotal".into(), ju(outcomes.len())),
        ("live".into(), ju(live_cnt)),
        ("dead".into(), ju(dead_cnt)),
        ("vacuousStutter".into(), ju(vacuous_cnt)),
        ("traceErrors".into(), ju(err_cnt)),
        ("negativeTotal".into(), ju(neg_total)),
        ("negativeLive".into(), ju(neg_live)),
        ("negativeDead".into(), ju(neg_dead)),
        ("coreSetSize".into(), ju(redundancy.map(|r| r.core_set.len()).unwrap_or(0))),
        ("redundantCount".into(), ju(redundancy.map(|r| r.ranked_candidates.len()).unwrap_or(0))),
    ]);

    let traces_arr = Json::Arr(
        outcomes
            .iter()
            .map(|o| {
                let pairs_must = if graph.edge_pairs.is_some() { o.must.pairs.len() } else { o.must.bigrams.len() };
                let pairs_may = if graph.edge_pairs.is_some() { o.may.pairs.len() } else { o.may.bigrams.len() };
                Json::Obj(vec![
                    ("id".into(), js(&o.id)),
                    ("path".into(), js(&o.path)),
                    ("kind".into(), js(o.kind.as_str())),
                    ("verdict".into(), js(o.verdict)),
                    ("reason".into(), o.reason.as_deref().map(js).unwrap_or(Json::Null)),
                    ("detail".into(), o.dead_message.as_deref().map(js).unwrap_or(Json::Null)),
                    ("observations".into(), ju(o.observations)),
                    ("effectiveSteps".into(), ju(o.effective_steps)),
                    ("stutterSteps".into(), ju(o.stutter_steps)),
                    ("selfLoopOnly".into(), Json::Bool(o.self_loop_only)),
                    ("maxCandidates".into(), ju(o.max_candidates)),
                    ("finalCandidates".into(), ju(o.final_candidates)),
                    ("ambiguousSteps".into(), ju(o.ambiguous_steps)),
                    (
                        "covered".into(),
                        Json::Obj(vec![
                            ("statesMust".into(), ju(o.must.states.len())),
                            ("statesMay".into(), ju(o.may.states.len())),
                            ("actionsMust".into(), ju(o.must.actions.len())),
                            ("actionsMay".into(), ju(o.may.actions.len())),
                            ("transitionsMust".into(), ju(o.must.edges.len())),
                            ("transitionsMay".into(), ju(o.may.edges.len())),
                            ("pairsMust".into(), ju(pairs_must)),
                            ("pairsMay".into(), ju(pairs_may)),
                        ]),
                    ),
                    (
                        "uniqueCoverage".into(),
                        Json::Obj(vec![
                            ("states".into(), ju(o.unique_states)),
                            ("actions".into(), ju(o.unique_actions)),
                            ("transitions".into(), ju(o.unique_edges)),
                            ("pairs".into(), ju(o.unique_pairs)),
                        ]),
                    ),
                ])
            })
            .collect(),
    );

    let dead_arr = Json::Arr(
        outcomes
            .iter()
            .filter(|o| !matches!(o.verdict, "live" | "live-negative"))
            .map(|o| {
                let conform_json = parse_json(&report_json(model, &o.report)).unwrap_or(Json::Null);
                let msg = o.dead_message.as_deref().unwrap_or(&o.report.message);
                Json::Obj(vec![
                    ("id".into(), js(&o.id)),
                    ("kind".into(), js(o.kind.as_str())),
                    ("verdict".into(), js(o.verdict)),
                    ("reason".into(), o.reason.as_deref().map(js).unwrap_or(Json::Null)),
                    ("detail".into(), js(msg)),
                    ("line".into(), o.report.line.map(ju).unwrap_or(Json::Null)),
                    ("message".into(), js(msg)),
                    ("conformReport".into(), conform_json),
                ])
            })
            .collect(),
    );

    let cov_metric = |must_n: usize, may_n: usize, total: usize| {
        let den = total.max(must_n).max(may_n);
        Json::Obj(vec![
            ("coveredMust".into(), ju(must_n)),
            ("coveredMay".into(), ju(may_n)),
            ("total".into(), ju(den)),
            ("pctMust".into(), pct(must_n, den)),
        ])
    };
    let pairs_json = match &graph.edge_pairs {
        Some(ps) => cov_metric(u_pairs_must.len(), u_pairs_may.len(), ps.len()),
        None => Json::Null,
    };
    let mut cov_caveats: Vec<Json> = vec![];
    if !graph.complete {
        cov_caveats.push(js(
            "State graph exploration was truncated (-max-depth or -max-states); coverage denominators are lower bounds on the explored subgraph and full-spec reachability is unknown.",
        ));
    }
    if lossy_reduction {
        cov_caveats.push(js(
            "VIEW or SYMMETRY state reduction is active; graph reachability is over quotient states and full-spec reachability is unknown.",
        ));
    }
    if let Some(note) = &graph.pairs_fallback_note {
        cov_caveats.push(js(note));
    }
    let denom_status = if !graph.complete {
        "unknown-truncated"
    } else if lossy_reduction {
        "unknown-quotient"
    } else {
        "exact"
    };
    let mut cov_fields = vec![
        ("granularity".into(), js(opts.granularity.as_str())),
        ("attribution".into(), js(opts.attribution.as_str())),
        ("truncated".into(), Json::Bool(!graph.complete)),
        ("denominatorStatus".into(), js(denom_status)),
        ("states".into(), cov_metric(u_states_must.len(), u_states_may.len(), graph.states)),
        ("actions".into(), cov_metric(u_actions_must.len(), u_actions_may.len(), known_reachable_action_cnt)),
        ("actionParts".into(), cov_metric(u_parts_must.len(), u_parts_may.len(), known_reachable_part_cnt)),
        ("transitions".into(), cov_metric(u_edges_must.len(), u_edges_may.len(), graph.edges.len())),
        ("actionBigrams".into(), cov_metric(u_bigrams_must.len(), u_bigrams_may.len(), graph.bigrams.len())),
        ("pairs".into(), pairs_json),
        ("uncoveredActions".into(), Json::Arr(uncovered_actions.iter().map(|s| js(s)).collect())),
        ("caveats".into(), Json::Arr(cov_caveats)),
    ];
    if let Some(note) = &graph.pairs_fallback_note {
        cov_fields.push(("note".into(), js(note)));
    }
    let cov_obj = Json::Obj(cov_fields);

    let red_json = match redundancy {
        Some(r) => {
            let mut red_caveats = vec![js(
                "Subsumption is at the TLA+ spec abstraction level; verify unmodeled code paths, error handling, boundary inputs, and regression intent before deleting tests.",
            )];
            if !r.insufficient_evidence.is_empty() {
                red_caveats.push(js(
                    "One or more ambiguous traces had insufficient_evidence to prove redundancy and were kept in coreSet to prevent unsafe deletion.",
                ));
            }
            Json::Obj(vec![
                ("solver".into(), js(r.solver)),
                ("coreSet".into(), Json::Arr(r.core_set.iter().map(|s| js(s)).collect())),
                (
                    "equivalentGroups".into(),
                    Json::Arr(r.equivalent_groups.iter().map(|g| Json::Arr(g.iter().map(|s| js(s)).collect())).collect()),
                ),
                (
                    "rankedCandidates".into(),
                    Json::Arr(
                        r.ranked_candidates
                            .iter()
                            .map(|c| {
                                Json::Obj(vec![
                                    ("id".into(), js(&c.id)),
                                    ("rank".into(), ju(c.rank)),
                                    ("relation".into(), js(c.relation)),
                                    ("subsumedBy".into(), Json::Arr(c.subsumed_by.iter().map(|s| js(s)).collect())),
                                    ("uniqueItems".into(), ju(c.unique_items)),
                                    ("uniqueMutationKills".into(), c.unique_mutation_kills.map(ju).unwrap_or(Json::Null)),
                                    ("observations".into(), ju(c.observations)),
                                ])
                            })
                            .collect(),
                    ),
                ),
                (
                    "insufficientEvidence".into(),
                    Json::Arr(
                        r.insufficient_evidence
                            .iter()
                            .map(|a| {
                                Json::Obj(vec![
                                    ("id".into(), js(&a.id)),
                                    ("status".into(), js("ambiguous")),
                                    ("reason".into(), js(a.reason)),
                                    ("detail".into(), js(&a.detail)),
                                    ("mayItems".into(), ju(a.may_items)),
                                    ("mustItems".into(), ju(a.must_items)),
                                ])
                            })
                            .collect(),
                    ),
                ),
                ("caveats".into(), Json::Arr(red_caveats)),
            ])
        }
        None => Json::Null,
    };

    let witnesses_arr = Json::Arr(
        witnesses
            .iter()
            .map(|w| {
                Json::Obj(vec![
                    ("id".into(), js(&w.id)),
                    ("kind".into(), js(w.kind)),
                    ("target".into(), js(&w.target)),
                    (
                        "coversNew".into(),
                        Json::Obj(vec![
                            ("actions".into(), ju(w.covers_new_actions)),
                            ("transitions".into(), ju(w.covers_new_edges)),
                            ("states".into(), ju(w.covers_new_states)),
                        ]),
                    ),
                    ("length".into(), ju(w.steps.len())),
                    ("steps".into(), Json::Arr(w.steps.iter().map(|s| witness_step_json(model, s)).collect())),
                ])
            })
            .collect(),
    );

    let mut_json = match mutation {
        Some(m) => {
            let mut mut_caveats: Vec<Json> = vec![];
            if let Some(reason) = &m.equiv_check_skip_reason {
                mut_caveats.push(js(&format!(
                    "Equivalent-mutant filtering was skipped ({}); reported survivors may include equivalent mutants.",
                    reason
                )));
            }
            if m.invalid > 0 {
                mut_caveats.push(js(&format!(
                    "{} mutant(s) triggered evaluation errors and were classified as invalid rather than killed.",
                    m.invalid
                )));
            }
            if m.inconclusive > 0 {
                mut_caveats.push(js(&format!(
                    "{} mutant(s) exceeded the conform candidate limit and were classified as inconclusive rather than killed.",
                    m.inconclusive
                )));
            }
            Json::Obj(vec![
                ("mutantsGenerated".into(), ju(m.mutants_generated)),
                ("equivalent".into(), ju(m.equivalent)),
                ("equivCheckSkipped".into(), Json::Bool(m.equiv_check_skipped)),
                ("equivCheckSkipReason".into(), m.equiv_check_skip_reason.as_deref().map(js).unwrap_or(Json::Null)),
                ("invalid".into(), ju(m.invalid)),
                ("inconclusive".into(), ju(m.inconclusive)),
                (
                    "positive".into(),
                    Json::Obj(vec![
                        ("tested".into(), ju(m.pos_tested)),
                        ("killed".into(), ju(m.pos_killed)),
                        ("survived".into(), ju(m.pos_tested.saturating_sub(m.pos_killed))),
                        ("invalid".into(), ju(m.pos_invalid)),
                        ("inconclusive".into(), ju(m.pos_inconclusive)),
                        ("scorePct".into(), pct(m.pos_killed, m.pos_tested)),
                    ]),
                ),
                (
                    "negative".into(),
                    Json::Obj(vec![
                        ("tested".into(), ju(m.neg_tested)),
                        ("killed".into(), ju(m.neg_killed)),
                        ("survived".into(), ju(m.neg_tested.saturating_sub(m.neg_killed))),
                        ("invalid".into(), ju(m.neg_invalid)),
                        ("inconclusive".into(), ju(m.neg_inconclusive)),
                        ("scorePct".into(), pct(m.neg_killed, m.neg_tested)),
                    ]),
                ),
                (
                    "survivors".into(),
                    Json::Arr(
                        m.survivors
                            .iter()
                            .map(|s| {
                                Json::Obj(vec![
                                    ("id".into(), js(&s.id)),
                                    ("op".into(), js(s.op)),
                                    ("direction".into(), js(s.direction)),
                                    ("action".into(), js(&s.action)),
                                    ("loc".into(), Json::Arr(s.loc.iter().map(|&x| Json::Int(x as i64)).collect())),
                                    ("module".into(), js(&s.module)),
                                    ("description".into(), js(&s.description)),
                                    ("touchesCoveredAction".into(), Json::Bool(s.touches_covered_action)),
                                    ("diagnosis".into(), js(&s.diagnosis)),
                                ])
                            })
                            .collect(),
                    ),
                ),
                ("caveats".into(), Json::Arr(mut_caveats)),
            ])
        }
        None => Json::Null,
    };

    Json::Obj(vec![
        ("schemaVersion".into(), Json::Int(1)),
        ("spec".into(), js(&model.root_name)),
        ("graph".into(), graph_obj),
        ("summary".into(), summary_obj),
        ("traces".into(), traces_arr),
        ("dead".into(), dead_arr),
        ("coverage".into(), cov_obj),
        ("redundancy".into(), red_json),
        ("witnesses".into(), witnesses_arr),
        ("mutation".into(), mut_json),
    ])
    .text()
}

#[allow(clippy::too_many_arguments)]
fn build_text_report(
    model: &Model,
    opts: &AuditOptions,
    graph: &CoverageGraph,
    outcomes: &[TraceOutcome],
    live_cnt: usize,
    dead_cnt: usize,
    vacuous_cnt: usize,
    err_cnt: usize,
    neg_total: usize,
    neg_live: usize,
    neg_dead: usize,
    known_reachable_action_cnt: usize,
    unreachable_actions: &[String],
    unexplored_actions: &[String],
    lossy_reduction: bool,
    cov_states: usize,
    cov_actions: usize,
    cov_edges: usize,
    uncovered_actions: &[String],
    redundancy: Option<&RedundancyResult>,
    witnesses: &[SynthesizedWitness],
    mutation: Option<&MutationReport>,
) -> String {
    let mut o = String::new();
    o += &format!(
        "Audit of {} ({} states, {} transitions, {}/{} reachable actions{})\n",
        model.root_name,
        graph.states,
        graph.edges.len(),
        known_reachable_action_cnt,
        graph.actions_total,
        if graph.complete { "" } else { ", TRUNCATED" }
    );
    if !unreachable_actions.is_empty() {
        o += &format!("  Dead (unreachable) spec actions: {}\n", unreachable_actions.join(", "));
    } else if !unexplored_actions.is_empty() {
        let why = if lossy_reduction {
            "VIEW/SYMMETRY reduction active; reachability unknown"
        } else {
            "graph truncated; reachability unknown"
        };
        o += &format!("  Unexplored spec actions ({}): {}\n", why, unexplored_actions.join(", "));
    }
    o += &format!(
        "Traces: {} total ({} live, {} dead, {} vacuous-stutter, {} errors",
        outcomes.len(),
        live_cnt,
        dead_cnt,
        vacuous_cnt,
        err_cnt
    );
    if neg_total > 0 {
        o += &format!(", {} negative: {} live / {} dead", neg_total, neg_live, neg_dead);
    }
    o += ")\n";

    let dead_items: Vec<&TraceOutcome> = outcomes.iter().filter(|t| !matches!(t.verdict, "live" | "live-negative")).collect();
    if !dead_items.is_empty() {
        o += "\nDead / vacuous / failing traces:\n";
        for d in dead_items {
            let msg = d.dead_message.as_deref().unwrap_or(&d.report.message);
            match d.reason.as_deref() {
                Some(r) if !r.is_empty() && r != msg => {
                    o += &format!("  {} [{}] {}: {}\n", d.id, d.verdict, r, msg);
                }
                _ => {
                    o += &format!("  {} [{}] {}\n", d.id, d.verdict, msg);
                }
            }
        }
    }

    if opts.check_coverage {
        let sp = if graph.states > 0 { 100.0 * (cov_states.min(graph.states) as f64) / graph.states as f64 } else { 100.0 };
        let ra = known_reachable_action_cnt.max(cov_actions);
        let ap = if ra > 0 { 100.0 * (cov_actions.min(ra) as f64) / ra as f64 } else { 100.0 };
        let ep = if !graph.edges.is_empty() { 100.0 * (cov_edges.min(graph.edges.len()) as f64) / graph.edges.len() as f64 } else { 100.0 };
        o += &format!(
            "\nCoverage ({}, must{}): states {}/{} ({:.1}%), actions {}/{} ({:.1}%), transitions {}/{} ({:.1}%)\n",
            opts.granularity.as_str(),
            if graph.complete { "" } else { ", TRUNCATED GRAPH" },
            cov_states,
            graph.states,
            sp,
            cov_actions,
            ra,
            ap,
            cov_edges,
            graph.edges.len(),
            ep
        );
        if !graph.complete {
            o += "  Note: graph exploration was truncated; denominators are explored-subgraph lower bounds and full-spec coverage is unknown.\n";
        }
        if !uncovered_actions.is_empty() {
            o += &format!("  Uncovered reachable actions: {}\n", uncovered_actions.join(", "));
        }
    }

    if let Some(r) = redundancy {
        o += &format!("\nMinimal covering core ({} solver, {} of {} live traces): {}\n", r.solver, r.core_set.len(), live_cnt, r.core_set.join(", "));
        if !r.insufficient_evidence.is_empty() {
            let ids: Vec<&str> = r.insufficient_evidence.iter().map(|a| a.id.as_str()).collect();
            o += &format!("Protected ambiguous trace(s) (insufficient_evidence, kept in core): {}\n", ids.join(", "));
        }
        if !r.ranked_candidates.is_empty() {
            o += "Redundant test candidates (ranked; verify unmodeled behavior before deleting):\n";
            for c in &r.ranked_candidates {
                o += &format!("  #{}: {} ({}, subsumed by [{}], {} obs)\n", c.rank, c.id, c.relation, c.subsumed_by.join(", "), c.observations);
            }
        }
    }

    if !witnesses.is_empty() {
        o += &format!("\nSynthesized witnesses ({}):\n", witnesses.len());
        for w in witnesses.iter().take(10) {
            o += &format!(
                "  {} [{}] {} ({} steps, +{} actions, +{} transitions)\n",
                w.id,
                w.kind,
                w.target,
                w.steps.len(),
                w.covers_new_actions,
                w.covers_new_edges
            );
        }
        if witnesses.len() > 10 {
            o += &format!("  ... and {} more\n", witnesses.len() - 10);
        }
    }

    if let Some(m) = mutation {
        o += &format!("\nSpec mutation testing ({} generated, {} equivalent filtered", m.mutants_generated, m.equivalent);
        if m.equiv_check_skipped {
            o += ", equiv-check SKIPPED";
        }
        if m.invalid > 0 {
            o += &format!(", {} invalid", m.invalid);
        }
        if m.inconclusive > 0 {
            o += &format!(", {} inconclusive", m.inconclusive);
        }
        o += &format!("):\n  positive: {}/{} killed", m.pos_killed, m.pos_tested);
        if m.neg_tested > 0 {
            o += &format!(" | negative: {}/{} killed", m.neg_killed, m.neg_tested);
        }
        o.push('\n');
        if let Some(reason) = &m.equiv_check_skip_reason {
            o += &format!("  Note: equivalent-mutant filtering skipped ({}); survivors may include equivalent mutants.\n", reason);
        }
        for s in m.survivors.iter().take(10) {
            o += &format!("  survivor {} [{} {}] {}: {}\n", s.id, s.op, s.direction, s.action, s.diagnosis);
        }
        if m.survivors.len() > 10 {
            o += &format!("  ... and {} more survivors\n", m.survivors.len() - 10);
        }
    }

    o
}

// ---------------------------------------------------------------------------------------------
// CLI driver & input loading
// ---------------------------------------------------------------------------------------------

fn parse_id_and_path(arg: &str) -> (String, String) {
    if let Some(eq) = arg.find('=') {
        let id = &arg[..eq];
        let p = &arg[eq + 1..];
        if !id.is_empty() && !p.is_empty() && !id.contains('/') && !id.contains('\\') {
            return (id.to_string(), p.to_string());
        }
    }
    let stem = basename(basename(arg, ".jsonl"), ".json").to_string();
    (stem, arg.to_string())
}

fn load_traces_source(host: &HostRef, spec: &str, out: &mut Vec<TraceInput>) -> Result<(), String> {
    if let Some(manifest_path) = spec.strip_prefix('@') {
        let bytes = host.read_file(manifest_path)?;
        let txt = String::from_utf8_lossy(&bytes);
        let j = parse_json(&txt).map_err(|e| format!("manifest {} line {}: {}", manifest_path, e.line, e.message))?;
        let arr = match j {
            Json::Arr(a) => a,
            _ => return Err(format!("manifest {} must be a JSON array of {{id?, path, kind?}}", manifest_path)),
        };
        let base_dir = dirname(manifest_path);
        for item in arr {
            let p = match item.get("path") {
                Some(Json::Str(s)) => path_join(&base_dir, s),
                _ => return Err(format!("manifest {} entry missing string \"path\"", manifest_path)),
            };
            let id = match item.get("id") {
                Some(Json::Str(s)) => s.clone(),
                _ => basename(basename(&p, ".jsonl"), ".json").to_string(),
            };
            let kind = match item.get("kind") {
                Some(Json::Str(s)) if s == "negative" => TraceKind::Negative,
                _ => TraceKind::Positive,
            };
            let content = host.read_file(&p).map(|b| String::from_utf8_lossy(&b).into_owned());
            out.push(TraceInput { id, path: p, kind, content });
        }
        return Ok(());
    }

    let entries = host.list_dir(spec)?;
    for name in entries {
        if !(name.ends_with(".jsonl") || name.ends_with(".json")) {
            continue;
        }
        let full = path_join(spec, &name);
        let id = basename(basename(&name, ".jsonl"), ".json").to_string();
        let content = host.read_file(&full).map(|b| String::from_utf8_lossy(&b).into_owned());
        out.push(TraceInput { id, path: full, kind: TraceKind::Positive, content });
    }
    Ok(())
}

/// `everystate audit ...` (arguments after `audit`).
pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut opts = AuditOptions::default();
    let mut spec: Option<String> = None;
    let mut config: Option<String> = None;
    let mut trace_args: Vec<(TraceKind, String)> = vec![];
    let mut traces_sources: Vec<String> = vec![];
    let mut json = false;

    let usage_error = |m: &str| -> i32 {
        host.print(&format!("Error: {}\n\n{}", m, USAGE));
        1
    };

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        let mut number = |what: &str| -> Result<u64, String> {
            i += 1;
            argv.get(i).and_then(|v| v.parse::<u64>().ok()).ok_or_else(|| format!("{} needs a number", what))
        };
        match a {
            "-config" => {
                i += 1;
                config = argv.get(i).cloned();
            }
            "-trace" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => trace_args.push((TraceKind::Positive, v.clone())),
                    None => return usage_error("-trace needs a file path"),
                }
            }
            "-negative-trace" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => trace_args.push((TraceKind::Negative, v.clone())),
                    None => return usage_error("-negative-trace needs a file path"),
                }
            }
            "-traces" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => traces_sources.push(v.clone()),
                    None => return usage_error("-traces needs a directory or @manifest.json"),
                }
            }
            "-hidden" => match number("-hidden") {
                Ok(n) => opts.conform.hidden = n.min(1_000_000) as u32,
                Err(m) => return usage_error(&m),
            },
            "-limit" => match number("-limit") {
                Ok(n) => opts.conform.limit = n as usize,
                Err(m) => return usage_error(&m),
            },
            "-stutter" => opts.conform.stutter = true,
            "-noconstraints" => opts.conform.constraints = false,
            "-noinvariants" => opts.no_invariants = true,
            "-max-states" => match number("-max-states") {
                Ok(0) => opts.max_states = None,
                Ok(n) => opts.max_states = Some(n as usize),
                Err(m) => return usage_error(&m),
            },
            "-max-depth" => match number("-max-depth") {
                Ok(n) => opts.max_depth = Some(n as u32),
                Err(m) => return usage_error(&m),
            },
            "-checks" => {
                i += 1;
                let list = match argv.get(i) {
                    Some(v) => v,
                    None => return usage_error("-checks needs a comma-separated list"),
                };
                opts.check_dead = false;
                opts.check_redundant = false;
                opts.check_coverage = false;
                opts.check_mutation = false;
                for item in list.split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
                    match item {
                        "dead" => opts.check_dead = true,
                        "redundant" => opts.check_redundant = true,
                        "coverage" => opts.check_coverage = true,
                        "mutation" => opts.check_mutation = true,
                        other => return usage_error(&format!("unknown check {}", other)),
                    }
                }
            }
            "-granularity" => {
                i += 1;
                match argv.get(i).map(|s| s.as_str()) {
                    Some("actions") => opts.granularity = Granularity::Actions,
                    Some("transitions") => opts.granularity = Granularity::Transitions,
                    Some("pairs") => opts.granularity = Granularity::Pairs,
                    _ => return usage_error("-granularity must be actions, transitions, or pairs"),
                }
            }
            "-attribution" => {
                i += 1;
                match argv.get(i).map(|s| s.as_str()) {
                    Some("must") => opts.attribution = Attribution::Must,
                    Some("may") => opts.attribution = Attribution::May,
                    _ => return usage_error("-attribution must be must or may"),
                }
            }
            "-witnesses" => match number("-witnesses") {
                Ok(n) => opts.max_witnesses = n as usize,
                Err(m) => return usage_error(&m),
            },
            "-witness-dir" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => opts.witness_dir = Some(v.clone()),
                    None => return usage_error("-witness-dir needs a directory path"),
                }
            }
            "-consolidate" => opts.consolidate = true,
            "-max-witness-len" => match number("-max-witness-len") {
                Ok(n) => opts.max_witness_len = (n as usize).max(2),
                Err(m) => return usage_error(&m),
            },
            "-mutate" => opts.check_mutation = true,
            "-mutants" => {
                i += 1;
                let list = match argv.get(i) {
                    Some(v) => v,
                    None => return usage_error("-mutants needs a comma-separated list"),
                };
                opts.mutant_ops.clear();
                for item in list.split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
                    match item {
                        "action-drop" => opts.mutant_ops.push(MutOp::ActionDrop),
                        "effect-unchanged" => opts.mutant_ops.push(MutOp::EffectUnchanged),
                        "effect-op" => opts.mutant_ops.push(MutOp::EffectOp),
                        "guard-negate" => opts.mutant_ops.push(MutOp::GuardNegate),
                        "guard-boundary" => opts.mutant_ops.push(MutOp::GuardBoundary),
                        "guard-drop" => opts.mutant_ops.push(MutOp::GuardDrop),
                        other => return usage_error(&format!("unknown mutant operator {}", other)),
                    }
                }
            }
            "-max-mutants" => match number("-max-mutants") {
                Ok(n) => opts.max_mutants = n as usize,
                Err(m) => return usage_error(&m),
            },
            "-check-equiv" => opts.check_equiv = Some(true),
            "-no-check-equiv" => opts.check_equiv = Some(false),
            "-workers" => {
                // accepted for CLI parity; graph build uses single-threaded CSR recording
                i += 1;
            }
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

    // Load model once (preserving one-check-per-process string interning).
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
            return err("config", format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path));
        }
        let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
        let cfg = parse_config(&text)?;
        build_model(&root_name, resolve, &cfg, host.clone())
    })();
    let mut model = match setup {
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
                host.print(&format!("{}\nError: {}\n", msg, if code == 151 { "The configuration could not be read." } else { "Parsing or semantic analysis failed." }));
            }
            return code;
        }
    };
    // Audit explores exact concrete states so lossy VIEW/SYMMETRY reductions never collapse
    // distinct concrete states, hide reachable actions, or falsify mutant equivalence checks.
    model.view = None;
    model.symmetry = None;
    // Keep BFS state-graph exploration consistent with `-noconstraints` in conform/mutation checks.
    if !opts.conform.constraints {
        model.constraints.clear();
        model.action_constraints.clear();
    }

    // Load all trace inputs.
    let mut inputs: Vec<TraceInput> = vec![];
    for (kind, raw) in trace_args {
        let (id, p) = parse_id_and_path(&raw);
        let content = host.read_file(&p).map(|b| String::from_utf8_lossy(&b).into_owned());
        inputs.push(TraceInput { id, path: p, kind, content });
    }
    for src in &traces_sources {
        if let Err(e) = load_traces_source(&host, src, &mut inputs) {
            if json {
                host.print(&format!("{{\"status\":\"trace-error\",\"message\":{}}}\n", Json::Str(e).text()));
            } else {
                host.print(&format!("Error: {}\n", e));
            }
            return EXIT_TRACE_ERROR;
        }
    }

    // Ensure unique trace IDs across all inputs without suffix collisions.
    dedup_trace_ids(&mut inputs);

    match run_audit(&model, &inputs, &opts, &host) {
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
