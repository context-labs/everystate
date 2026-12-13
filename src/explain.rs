//! Counterexample explanation and structural state diffs (`everystate explain` and `-difftrace`).
//!
//! Provides:
//!   1. Recursive structural diffs (`ValueDiff`) across TLA+ records, functions, sets, sequences,
//!      and scalars, shared by `everystate -difftrace` and `everystate explain`.
//!   2. Cone-of-influence (COI) backward slicing over the counterexample trace using
//!      `stepmemo::coi_reads` and `stepmemo::conjuncts`.
//!   3. Linear O(V + E) backward-attractor causal pivot analysis ("point of no return") with
//!      concrete safe alternative actions enabled at the pivot state.
//!   4. Greedy automatic `CONSTANTS` bound shrinking (`-shrink`) via isolated child subprocesses
//!      through `Host::exec` / `Host::install` (preserving the one-check-per-process engine rule).
use crate::cfg::{parse_config, Config};
use crate::checker::{CheckOptions, CheckResult, Checker, CollectedViolations, LnCheck, NoEvents, TraceStep};
use crate::cli::{action_label, basename, dirname, exit_code, file_resolver, path_join, path_resolve, setup_error_json, state_text, var_text};
use crate::conform::{parse_json, Json};
use crate::eval::StateRef;
use crate::host::HostRef;
use crate::intern::{str_of, Fail};
use crate::model::{build_model, Model};
use crate::value::{fmt, mk_set, val_eq, FcnV, RecordV, SetK, SetV, Value};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::rc::Rc;

// ---------------------------------------------------------------------------------------------
// CLI usage & options
// ---------------------------------------------------------------------------------------------

pub const USAGE: &str = concat!(
    "everystate explain - explain a counterexample with diffs, COI slicing, causal pivot, and shrinking\n\n",
    "Usage: everystate explain [options] SPEC[.tla]\n\n",
    "Options:\n",
    "  -config FILE        TLC configuration file (default: SPEC.cfg)\n",
    "  -deadlock           do not check for deadlock\n",
    "  -max-states N       cap bounded BFS graph states (default: 200000)\n",
    "  -max-depth N        cap bounded BFS graph depth\n",
    "  -shrink, --shrink   greedily shrink integer and set CONSTANTS via isolated subprocesses\n",
    "  -workers N          worker count (default: 1; single worker used for full graph capture)\n",
    "  -json               print a single JSON explanation object\n",
    "  -help, --help       show this help\n\n",
    "Exit status: 0 no violation, 10 assumption, 11 deadlock, 12 invariant violation,\n",
    "13 action property violation, 150 parse error, 151 config error.\n"
);

#[derive(Clone)]
pub struct ExplainOptions {
    pub check_deadlock: bool,
    pub max_states: Option<usize>,
    pub max_depth: Option<u32>,
    pub shrink: bool,
    pub workers: usize,
}

impl Default for ExplainOptions {
    fn default() -> Self {
        ExplainOptions {
            check_deadlock: true,
            max_states: Some(200_000),
            max_depth: None,
            shrink: false,
            workers: 1,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// 1. Recursive structural diffs for TLA+ Values and States
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub enum ValueDiff {
    Scalar {
        from: String,
        to: String,
    },
    Record {
        added: Vec<(String, String)>,
        removed: Vec<(String, String)>,
        changed: Vec<(String, ValueDiff)>,
    },
    Function {
        added: Vec<(String, String)>,
        removed: Vec<(String, String)>,
        changed: Vec<(String, ValueDiff)>,
    },
    Set {
        added: Vec<String>,
        removed: Vec<String>,
    },
    Sequence {
        old_len: usize,
        new_len: usize,
        added: Vec<(usize, String)>,
        removed: Vec<(usize, String)>,
        changed: Vec<(usize, ValueDiff)>,
    },
}

fn fmt_val(v: &Value) -> String {
    if matches!(v, Value::Undef) {
        "null".to_string()
    } else {
        fmt(v)
    }
}

fn diff_records(a: &RecordV, b: &RecordV) -> Option<ValueDiff> {
    let mut keys: BTreeMap<String, (Option<&Value>, Option<&Value>)> = BTreeMap::new();
    for (i, id) in a.names.iter().enumerate() {
        keys.entry(str_of(*id).to_string()).or_insert((None, None)).0 = Some(&a.vals[i]);
    }
    for (i, id) in b.names.iter().enumerate() {
        keys.entry(str_of(*id).to_string()).or_insert((None, None)).1 = Some(&b.vals[i]);
    }
    let mut added = vec![];
    let mut removed = vec![];
    let mut changed = vec![];
    for (k, (va, vb)) in keys {
        match (va, vb) {
            (None, Some(v)) => added.push((k, fmt_val(v))),
            (Some(v), None) => removed.push((k, fmt_val(v))),
            (Some(v1), Some(v2)) => {
                if let Some(d) = diff_value(v1, v2) {
                    changed.push((k, d));
                }
            }
            (None, None) => {}
        }
    }
    if added.is_empty() && removed.is_empty() && changed.is_empty() {
        None
    } else {
        Some(ValueDiff::Record { added, removed, changed })
    }
}

fn diff_fcn_pairs(a: &[(Value, Value)], b: &[(Value, Value)]) -> Option<ValueDiff> {
    let mut added = vec![];
    let mut removed = vec![];
    let mut changed = vec![];
    let mut matched_b = vec![false; b.len()];

    for (ka, va) in a {
        let mut found = None;
        for (j, (kb, _)) in b.iter().enumerate() {
            if !matched_b[j] && matches!(val_eq(ka, kb), Ok(true)) {
                found = Some(j);
                break;
            }
        }
        match found {
            Some(j) => {
                matched_b[j] = true;
                if let Some(d) = diff_value(va, &b[j].1) {
                    changed.push((fmt_val(ka), d));
                }
            }
            None => removed.push((fmt_val(ka), fmt_val(va))),
        }
    }
    for (j, (kb, vb)) in b.iter().enumerate() {
        if !matched_b[j] {
            added.push((fmt_val(kb), fmt_val(vb)));
        }
    }
    added.sort_by(|x, y| x.0.cmp(&y.0));
    removed.sort_by(|x, y| x.0.cmp(&y.0));
    changed.sort_by(|x, y| x.0.cmp(&y.0));

    if added.is_empty() && removed.is_empty() && changed.is_empty() {
        None
    } else {
        Some(ValueDiff::Function { added, removed, changed })
    }
}

fn record_pairs(r: &RecordV) -> Vec<(Value, Value)> {
    r.names.iter().zip(r.vals.iter()).map(|(id, v)| (Value::Str(*id), v.clone())).collect()
}

fn fcn_pairs(f: &FcnV) -> Vec<(Value, Value)> {
    f.dom.iter().zip(f.vals.iter()).map(|(k, v)| (k.clone(), v.clone())).collect()
}

fn tuple_pairs(t: &[Value]) -> Vec<(Value, Value)> {
    t.iter().enumerate().map(|(i, v)| (Value::Int((i + 1) as i64), v.clone())).collect()
}

fn is_probably_infinite(s: &SetV) -> bool {
    matches!(s.k, SetK::Inf(_) | SetK::Any | SetK::Seq(_))
}

fn diff_sets(a: &SetV, b: &SetV, old: &Value, new: &Value) -> Option<ValueDiff> {
    if is_probably_infinite(a) || is_probably_infinite(b) {
        return Some(ValueDiff::Scalar { from: fmt_val(old), to: fmt_val(new) });
    }
    let (Ok(ea), Ok(eb)) = (a.elems(), b.elems()) else {
        return Some(ValueDiff::Scalar { from: fmt_val(old), to: fmt_val(new) });
    };
    let mut added = vec![];
    let mut removed = vec![];
    for x in ea {
        if !eb.iter().any(|y| matches!(val_eq(x, y), Ok(true))) {
            removed.push(fmt_val(x));
        }
    }
    for y in eb {
        if !ea.iter().any(|x| matches!(val_eq(x, y), Ok(true))) {
            added.push(fmt_val(y));
        }
    }
    if added.is_empty() && removed.is_empty() {
        None
    } else {
        Some(ValueDiff::Set { added, removed })
    }
}

fn diff_tuples(a: &[Value], b: &[Value]) -> Option<ValueDiff> {
    let min_len = a.len().min(b.len());
    let mut added = vec![];
    let mut removed = vec![];
    let mut changed = vec![];
    for i in 0..min_len {
        if let Some(d) = diff_value(&a[i], &b[i]) {
            changed.push((i + 1, d));
        }
    }
    for i in min_len..b.len() {
        added.push((i + 1, fmt_val(&b[i])));
    }
    for i in min_len..a.len() {
        removed.push((i + 1, fmt_val(&a[i])));
    }
    if added.is_empty() && removed.is_empty() && changed.is_empty() {
        None
    } else {
        Some(ValueDiff::Sequence { old_len: a.len(), new_len: b.len(), added, removed, changed })
    }
}

/// Computes a recursive structural diff between two TLA+ `Value`s. Returns `None` when equal.
pub fn diff_value(old: &Value, new: &Value) -> Option<ValueDiff> {
    if matches!(old, Value::Undef) && matches!(new, Value::Undef) {
        return None;
    }
    if matches!(old, Value::Undef) || matches!(new, Value::Undef) {
        return Some(ValueDiff::Scalar { from: fmt_val(old), to: fmt_val(new) });
    }
    if matches!(val_eq(old, new), Ok(true)) {
        return None;
    }
    match (old, new) {
        (Value::Record(a), Value::Record(b)) => diff_records(a, b),
        // In TLA+, <<>> is also the empty record/function.
        (Value::Tuple(a), Value::Record(b)) if a.is_empty() => {
            let mut added: Vec<(String, String)> = b.names.iter().zip(b.vals.iter()).map(|(id, v)| (str_of(*id).to_string(), fmt_val(v))).collect();
            added.sort_by(|x, y| x.0.cmp(&y.0));
            Some(ValueDiff::Record { added, removed: vec![], changed: vec![] })
        }
        (Value::Record(a), Value::Tuple(b)) if b.is_empty() => {
            let mut removed: Vec<(String, String)> = a.names.iter().zip(a.vals.iter()).map(|(id, v)| (str_of(*id).to_string(), fmt_val(v))).collect();
            removed.sort_by(|x, y| x.0.cmp(&y.0));
            Some(ValueDiff::Record { added: vec![], removed, changed: vec![] })
        }
        (Value::Fcn(a), Value::Fcn(b)) => diff_fcn_pairs(&fcn_pairs(a), &fcn_pairs(b)),
        (Value::Record(a), Value::Fcn(b)) => diff_fcn_pairs(&record_pairs(a), &fcn_pairs(b)),
        (Value::Fcn(a), Value::Record(b)) => diff_fcn_pairs(&fcn_pairs(a), &record_pairs(b)),
        (Value::Tuple(a), Value::Fcn(b)) => diff_fcn_pairs(&tuple_pairs(a), &fcn_pairs(b)),
        (Value::Fcn(a), Value::Tuple(b)) => diff_fcn_pairs(&fcn_pairs(a), &tuple_pairs(b)),
        (Value::Set(a), Value::Set(b)) => diff_sets(a, b, old, new),
        (Value::Tuple(a), Value::Tuple(b)) => diff_tuples(a, b),
        _ => Some(ValueDiff::Scalar { from: fmt_val(old), to: fmt_val(new) }),
    }
}

/// Computes per-variable structural diffs between consecutive states `prev` and `curr`.
pub fn diff_state(model: &Model, prev: &StateRef, curr: &StateRef) -> Vec<(String, ValueDiff)> {
    let mut out = vec![];
    for (i, v) in model.vars.iter().enumerate() {
        let a = if prev.is_undef(i) { Value::Undef } else { prev.get(i) };
        let b = if curr.is_undef(i) { Value::Undef } else { curr.get(i) };
        if let Some(d) = diff_value(&a, &b) {
            out.push((v.name.to_string(), d));
        }
    }
    out
}

pub fn diff_value_to_json(d: &ValueDiff) -> Json {
    match d {
        ValueDiff::Scalar { from, to } => Json::Obj(vec![
            ("kind".into(), Json::Str("changed".into())),
            ("from".into(), Json::Str(from.clone())),
            ("to".into(), Json::Str(to.clone())),
        ]),
        ValueDiff::Record { added, removed, changed } => Json::Obj(vec![
            ("kind".into(), Json::Str("record".into())),
            ("added".into(), Json::Obj(added.iter().map(|(k, v)| (k.clone(), Json::Str(v.clone()))).collect())),
            ("removed".into(), Json::Obj(removed.iter().map(|(k, v)| (k.clone(), Json::Str(v.clone()))).collect())),
            ("changed".into(), Json::Obj(changed.iter().map(|(k, v)| (k.clone(), diff_value_to_json(v))).collect())),
        ]),
        ValueDiff::Function { added, removed, changed } => Json::Obj(vec![
            ("kind".into(), Json::Str("function".into())),
            ("added".into(), Json::Obj(added.iter().map(|(k, v)| (k.clone(), Json::Str(v.clone()))).collect())),
            ("removed".into(), Json::Obj(removed.iter().map(|(k, v)| (k.clone(), Json::Str(v.clone()))).collect())),
            ("changed".into(), Json::Obj(changed.iter().map(|(k, v)| (k.clone(), diff_value_to_json(v))).collect())),
        ]),
        ValueDiff::Set { added, removed } => Json::Obj(vec![
            ("kind".into(), Json::Str("set".into())),
            ("added".into(), Json::Arr(added.iter().map(|s| Json::Str(s.clone())).collect())),
            ("removed".into(), Json::Arr(removed.iter().map(|s| Json::Str(s.clone())).collect())),
        ]),
        ValueDiff::Sequence { old_len, new_len, added, removed, changed } => Json::Obj(vec![
            ("kind".into(), Json::Str("sequence".into())),
            ("oldLen".into(), Json::Int(*old_len as i64)),
            ("newLen".into(), Json::Int(*new_len as i64)),
            (
                "added".into(),
                Json::Arr(
                    added
                        .iter()
                        .map(|(idx, v)| Json::Obj(vec![("index".into(), Json::Int(*idx as i64)), ("value".into(), Json::Str(v.clone()))]))
                        .collect(),
                ),
            ),
            (
                "removed".into(),
                Json::Arr(
                    removed
                        .iter()
                        .map(|(idx, v)| Json::Obj(vec![("index".into(), Json::Int(*idx as i64)), ("value".into(), Json::Str(v.clone()))]))
                        .collect(),
                ),
            ),
            (
                "changed".into(),
                Json::Arr(
                    changed
                        .iter()
                        .map(|(idx, dv)| Json::Obj(vec![("index".into(), Json::Int(*idx as i64)), ("diff".into(), diff_value_to_json(dv))]))
                        .collect(),
                ),
            ),
        ]),
    }
}

pub fn diff_state_to_json(model: &Model, prev: &StateRef, curr: &StateRef) -> Json {
    let entries = diff_state(model, prev, curr)
        .into_iter()
        .map(|(k, d)| (k, diff_value_to_json(&d)))
        .collect();
    Json::Obj(entries)
}

/// Serializes the state delta between `prev` and `curr` as a JSON object string (used by `cli.rs -json -difftrace`).
pub fn diff_state_json_str(model: &Model, prev: &StateRef, curr: &StateRef) -> String {
    diff_state_to_json(model, prev, curr).text()
}

fn fmt_diff_inline(d: &ValueDiff) -> Option<String> {
    match d {
        ValueDiff::Scalar { from, to } => Some(format!("{} -> {}", from, to)),
        ValueDiff::Set { added, removed } => {
            let mut parts = vec![];
            if !added.is_empty() {
                parts.push(format!("+{{{}}}", added.join(", ")));
            }
            if !removed.is_empty() {
                parts.push(format!("-{{{}}}", removed.join(", ")));
            }
            Some(parts.join(", "))
        }
        _ => None,
    }
}

fn write_diff_lines(d: &ValueDiff, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match d {
        ValueDiff::Scalar { from, to } => {
            *out += &format!("{}{} -> {}\n", pad, from, to);
        }
        ValueDiff::Set { added, removed } => {
            let mut parts = vec![];
            if !added.is_empty() {
                parts.push(format!("+{{{}}}", added.join(", ")));
            }
            if !removed.is_empty() {
                parts.push(format!("-{{{}}}", removed.join(", ")));
            }
            *out += &format!("{}{}\n", pad, parts.join(", "));
        }
        ValueDiff::Record { added, removed, changed } => {
            for (k, v) in added {
                *out += &format!("{}+{} = {}\n", pad, k, v);
            }
            for (k, v) in removed {
                *out += &format!("{}-{} = {}\n", pad, k, v);
            }
            for (k, dv) in changed {
                if let Some(inline) = fmt_diff_inline(dv) {
                    *out += &format!("{}~{}: {}\n", pad, k, inline);
                } else {
                    *out += &format!("{}~{}:\n", pad, k);
                    write_diff_lines(dv, indent + 2, out);
                }
            }
        }
        ValueDiff::Function { added, removed, changed } => {
            for (k, v) in added {
                *out += &format!("{}+[{}] = {}\n", pad, k, v);
            }
            for (k, v) in removed {
                *out += &format!("{}-[{}] = {}\n", pad, k, v);
            }
            for (k, dv) in changed {
                if let Some(inline) = fmt_diff_inline(dv) {
                    *out += &format!("{}~[{}]: {}\n", pad, k, inline);
                } else {
                    *out += &format!("{}~[{}]:\n", pad, k);
                    write_diff_lines(dv, indent + 2, out);
                }
            }
        }
        ValueDiff::Sequence { added, removed, changed, .. } => {
            for (idx, v) in added {
                *out += &format!("{}+[{}] = {}\n", pad, idx, v);
            }
            for (idx, v) in removed {
                *out += &format!("{}-[{}] = {}\n", pad, idx, v);
            }
            for (idx, dv) in changed {
                if let Some(inline) = fmt_diff_inline(dv) {
                    *out += &format!("{}~[{}]: {}\n", pad, idx, inline);
                } else {
                    *out += &format!("{}~[{}]:\n", pad, idx);
                    write_diff_lines(dv, indent + 2, out);
                }
            }
        }
    }
}

/// Formats a concise structural delta between two states (used by `everystate -difftrace` and `explain`).
pub fn diff_state_text(model: &Model, prev: &StateRef, curr: &StateRef) -> String {
    let deltas = diff_state(model, prev, curr);
    format_deltas_text(&deltas, "")
}

fn format_deltas_text(deltas: &[(String, ValueDiff)], prefix: &str) -> String {
    if deltas.is_empty() {
        return format!("{}(no state change)\n", prefix);
    }
    let mut out = String::new();
    for (name, d) in deltas {
        if let Some(inline) = fmt_diff_inline(d) {
            out += &format!("{}/\\ {}: {}\n", prefix, name, inline);
        } else {
            out += &format!("{}/\\ {}:\n", prefix, name);
            write_diff_lines(d, prefix.len() + 5, &mut out);
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------
// 2. Cone-of-influence (COI) backward slicing
// ---------------------------------------------------------------------------------------------

struct VarSliceInfo {
    name: String,
    relevant: bool,
    reason: String,
}

struct StepSliceInfo {
    relevant: bool,
    reason: String,
    slice_vars: Vec<String>,
}

struct SliceResult {
    seed_vars: Vec<String>,
    variables: Vec<VarSliceInfo>,
    steps: Vec<StepSliceInfo>,
}

fn var_changed(a: &StateRef, b: &StateRef, idx: usize) -> bool {
    let ua = a.is_undef(idx);
    let ub = b.is_undef(idx);
    if ua != ub {
        return true;
    }
    if ua {
        return false;
    }
    !matches!(val_eq(&a.get(idx), &b.get(idx)), Ok(true))
}

fn compute_coi_slice(model: &Model, status: &str, violation_name: Option<&str>, trace: &[TraceStep]) -> SliceResult {
    let nvars = model.vars.len();
    let var_names: Vec<String> = model.vars.iter().map(|v| v.name.to_string()).collect();
    let mut in_slice = vec![false; nvars];
    let mut var_reason: Vec<Option<String>> = vec![None; nvars];

    // Seed the slice from the violated predicate (or all variables for deadlock).
    match status {
        "invariant" | "invariant-init" => {
            let inv = violation_name
                .and_then(|nm| model.invariants.iter().find(|p| p.name == nm))
                .or_else(|| model.invariants.first());
            if let Some(inv) = inv {
                match crate::stepmemo::coi_reads(model.ev, inv.e, &inv.ctx, nvars) {
                    Some((unprimed, _)) => {
                        for v in unprimed {
                            let vi = v as usize;
                            in_slice[vi] = true;
                            var_reason[vi] = Some(format!("read by violated invariant {}", inv.name));
                        }
                    }
                    None => {
                        for vi in 0..nvars {
                            in_slice[vi] = true;
                            var_reason[vi] = Some(format!("conservative fallback for invariant {}", inv.name));
                        }
                    }
                }
            }
        }
        "implied-init" => {
            let pred = violation_name
                .and_then(|nm| model.implied_inits.iter().find(|p| p.name == nm))
                .or_else(|| model.implied_inits.first());
            if let Some(pred) = pred {
                match crate::stepmemo::coi_reads(model.ev, pred.e, &pred.ctx, nvars) {
                    Some((unprimed, _)) => {
                        for v in unprimed {
                            let vi = v as usize;
                            in_slice[vi] = true;
                            var_reason[vi] = Some(format!("read by violated property {}", pred.name));
                        }
                    }
                    None => {
                        for vi in 0..nvars {
                            in_slice[vi] = true;
                            var_reason[vi] = Some(format!("conservative fallback for property {}", pred.name));
                        }
                    }
                }
            }
        }
        "action-property" => {
            let pred = violation_name
                .and_then(|nm| model.implied_actions.iter().find(|p| p.name == nm))
                .or_else(|| model.implied_actions.first());
            if let Some(pred) = pred {
                match crate::stepmemo::coi_reads(model.ev, pred.e, &pred.ctx, nvars) {
                    Some((unprimed, primed)) => {
                        for v in unprimed.into_iter().chain(primed.into_iter()) {
                            let vi = v as usize;
                            in_slice[vi] = true;
                            var_reason[vi].get_or_insert_with(|| format!("read by violated action property {}", pred.name));
                        }
                    }
                    None => {
                        for vi in 0..nvars {
                            in_slice[vi] = true;
                            var_reason[vi] = Some(format!("conservative fallback for action property {}", pred.name));
                        }
                    }
                }
            }
        }
        _ => {
            // Deadlock or other: all variables can participate in action enabledness.
            for vi in 0..nvars {
                in_slice[vi] = true;
                var_reason[vi] = Some("deadlock depends on enabledness across all variables".into());
            }
        }
    }

    let seed_vars: Vec<String> = (0..nvars).filter(|&i| in_slice[i]).map(|i| var_names[i].clone()).collect();
    let mut steps: Vec<StepSliceInfo> = (0..trace.len())
        .map(|_| StepSliceInfo { relevant: false, reason: String::new(), slice_vars: vec![] })
        .collect();

    let active_names = |mask: &[bool]| -> Vec<String> {
        (0..nvars).filter(|&i| mask[i]).map(|i| var_names[i].clone()).collect()
    };

    // Walk backward along the trace from the final step to step 1.
    for step_idx in (1..trace.len()).rev() {
        let prev = &trace[step_idx - 1].state;
        let curr = &trace[step_idx].state;
        let changed: Vec<usize> = (0..nvars).filter(|&vi| var_changed(prev, curr, vi)).collect();
        let hit: Vec<usize> = changed.iter().copied().filter(|&vi| in_slice[vi]).collect();
        let is_violating_action_step = status == "action-property" && step_idx + 1 == trace.len();

        if !hit.is_empty() || is_violating_action_step {
            let act_name = trace[step_idx]
                .action
                .map(|ai| format!("{}{}", model.actions[ai].part_name(), model.actions[ai].part_params()))
                .unwrap_or_else(|| "step".into());
            let reason = if !hit.is_empty() {
                let names: Vec<&str> = hit.iter().map(|&vi| var_names[vi].as_str()).collect();
                format!("modifies slice variable(s): {}", names.join(", "))
            } else {
                format!("directly violates action property {}", violation_name.unwrap_or(""))
            };

            // Add unprimed variables read by guards and by conjuncts writing any variable in the slice.
            if let Some(ai) = trace[step_idx].action {
                let act = &model.actions[ai];
                let mut conjs = vec![];
                crate::stepmemo::conjuncts(model.ev, act.e, &act.ctx, 0, &mut conjs);
                let mut to_add: Vec<usize> = vec![];
                let mut fallback = false;
                for (ce, cctx) in conjs {
                    match crate::stepmemo::coi_reads(model.ev, ce, &cctx, nvars) {
                        Some((u_reads, p_reads)) => {
                            let is_guard = p_reads.is_empty();
                            let touches_slice = p_reads.iter().any(|&v| in_slice[v as usize]);
                            if is_guard || touches_slice || is_violating_action_step {
                                for v in u_reads {
                                    to_add.push(v as usize);
                                }
                                if touches_slice {
                                    for v in p_reads {
                                        to_add.push(v as usize);
                                    }
                                }
                            }
                        }
                        None => {
                            fallback = true;
                        }
                    }
                }
                if fallback {
                    for vi in 0..nvars {
                        if !in_slice[vi] {
                            in_slice[vi] = true;
                            var_reason[vi] = Some(format!("conservative read-set fallback for action {} at step {}", act_name, step_idx));
                        }
                    }
                } else {
                    for vi in to_add {
                        if !in_slice[vi] {
                            in_slice[vi] = true;
                            var_reason[vi] = Some(format!("read by relevant action {} at step {}", act_name, step_idx));
                        }
                    }
                }
            }

            steps[step_idx] = StepSliceInfo {
                relevant: true,
                reason,
                slice_vars: active_names(&in_slice),
            };
        } else {
            let reason = if changed.is_empty() {
                "stuttering step (no variables changed)".to_string()
            } else {
                let names: Vec<&str> = changed.iter().map(|&vi| var_names[vi].as_str()).collect();
                format!("only changes variable(s) outside slice: {}", names.join(", "))
            };
            steps[step_idx] = StepSliceInfo {
                relevant: false,
                reason,
                slice_vars: active_names(&in_slice),
            };
        }
    }

    // Step 0 is always the initial state establishing the slice variables.
    if !steps.is_empty() {
        steps[0] = StepSliceInfo {
            relevant: true,
            reason: "initial state".to_string(),
            slice_vars: active_names(&in_slice),
        };
    }

    let variables = (0..nvars)
        .map(|vi| VarSliceInfo {
            name: var_names[vi].clone(),
            relevant: in_slice[vi],
            reason: var_reason[vi].clone().unwrap_or_else(|| "outside cone of influence of violation".into()),
        })
        .collect();

    SliceResult { seed_vars, variables, steps }
}

// ---------------------------------------------------------------------------------------------
// 3. Backward-attractor causal pivot ("point of no return")
// ---------------------------------------------------------------------------------------------

struct SafeAlternative {
    action: String,
    base_action: String,
    delta: Vec<(String, ValueDiff)>,
}

struct PivotAnalysis {
    graph_complete: bool,
    bad_states_count: usize,
    doomed_states_count: usize,
    step_doomed: Vec<bool>,
    pivot_step: usize,
    from_step: Option<usize>,
    to_step: Option<usize>,
    action: Option<String>,
    base_action: Option<String>,
    steps_before_violation: usize,
    reason: String,
    safe_alternatives: Vec<SafeAlternative>,
    safe_alternatives_total: usize,
}

fn compute_pivot(
    model: &Model,
    ck: &Checker<'_>,
    status: &str,
    trace: &[TraceStep],
    col: &CollectedViolations,
) -> PivotAnalysis {
    let n = ck.states.len();
    let expanded = ck.head.min(n);
    let graph_complete = !ck.truncated();

    let mut doomed = vec![false; n];
    let mut rev: Vec<Vec<u32>> = vec![vec![]; n];
    let mut rem: Vec<u32> = vec![0; n];
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut bad_states_count = 0usize;

    let bad_action_edges: HashSet<(u32, i64, usize)> = col
        .bad_actions
        .iter()
        .map(|(u, v, a, _)| (*u, *v, *a))
        .collect();

    let mut bad = vec![false; n];
    for &sid in &col.bad_inv_set {
        if (sid as usize) < n && !bad[sid as usize] {
            bad[sid as usize] = true;
            bad_states_count += 1;
        }
    }
    if status == "deadlock" || ck.opts.check_deadlock {
        for &sid in &col.deadlocks {
            if (sid as usize) < n && !bad[sid as usize] {
                bad[sid as usize] = true;
                bad_states_count += 1;
            }
        }
    }
    for u in 0..n {
        if bad[u] {
            doomed[u] = true;
            queue.push_back(u);
        }
    }

    let mut seen_stamp: Vec<u32> = vec![0; n];
    // Only expanded non-bad states have complete outgoing edges in `ck.steps`.
    // Unexpanded frontier states stay `doomed = false` (sound conservative approximation).
    // Transitions violating any action property are excluded from safe exits regardless of
    // which violation kind fired first, so states whose only continuations violate action
    // properties are marked doomed too.
    for u in 0..expanded {
        if bad[u] {
            continue;
        }
        let to = ck.steps.to(u);
        let act = ck.steps.act(u);
        if to.is_empty() {
            continue;
        }
        let stamp = (u + 1) as u32;
        let mut safe_count = 0u32;
        for j in 0..to.len() {
            let v = to[j];
            let vi = v as usize;
            let ai = act[j] as usize;
            if !bad_action_edges.contains(&(u as u32, v as i64, ai)) && vi < n && seen_stamp[vi] != stamp {
                seen_stamp[vi] = stamp;
                rev[vi].push(u as u32);
                safe_count += 1;
            }
        }
        if safe_count == 0 {
            doomed[u] = true;
            bad_states_count += 1;
            queue.push_back(u);
        } else {
            rem[u] = safe_count;
        }
    }

    // Linear O(V + E) backward fixed-point attractor:
    // doomed(s) iff bad(s) OR (expanded(s) AND out(s) != empty AND forall t in out(s): doomed(t)).
    while let Some(v) = queue.pop_front() {
        for &u_u32 in &rev[v] {
            let u = u_u32 as usize;
            if !doomed[u] && rem[u] > 0 {
                rem[u] -= 1;
                if rem[u] == 0 {
                    doomed[u] = true;
                    queue.push_back(u);
                }
            }
        }
    }

    let doomed_states_count = doomed.iter().filter(|&&d| d).count();

    let mut step_doomed: Vec<bool> = trace
        .iter()
        .enumerate()
        .map(|(idx, step)| {
            if idx + 1 == trace.len() {
                true
            } else if step.id >= 0 && (step.id as usize) < n {
                doomed[step.id as usize]
            } else {
                false
            }
        })
        .collect();

    // Ensure monotonicity in the edge case of a violating state outside the model (id == -1).
    if let Some(last) = step_doomed.last_mut() {
        *last = true;
    }

    let last_idx = trace.len().saturating_sub(1);
    if step_doomed.first().copied().unwrap_or(true) {
        let reason = if trace.len() == 1 {
            "initial state already violates the specification".to_string()
        } else {
            "initial state is already doomed: every path from this initial state leads to a violation".to_string()
        };
        return PivotAnalysis {
            graph_complete,
            bad_states_count,
            doomed_states_count,
            step_doomed,
            pivot_step: 0,
            from_step: None,
            to_step: Some(0),
            action: None,
            base_action: None,
            steps_before_violation: last_idx,
            reason,
            safe_alternatives: vec![],
            safe_alternatives_total: 0,
        };
    }

    // Find the transition s_i -> s_{i+1} where !doomed(s_i) and doomed(s_{i+1}).
    let mut from_idx = last_idx.saturating_sub(1);
    for i in 0..last_idx {
        if !step_doomed[i] && step_doomed[i + 1] {
            from_idx = i;
            break;
        }
    }
    let pivot_step = from_idx + 1;
    let pivot_act_idx = trace[pivot_step].action;
    let (pivot_action, pivot_base_action) = match pivot_act_idx {
        Some(ai) => (
            Some(format!("{}{}", model.actions[ai].part_name(), model.actions[ai].part_params())),
            Some(model.actions[ai].part_name().to_string()),
        ),
        None => (None, None),
    };

    // Collect concrete safe alternative transitions enabled at s_{from_idx}.
    let mut safe_alternatives = vec![];
    let mut safe_alternatives_total = 0usize;
    const MAX_ALTS: usize = 25;
    if trace[from_idx].id >= 0 {
        let u = trace[from_idx].id as usize;
        if u < expanded {
            let range = ck.steps.of(u);
            let to = ck.steps.to(u);
            let act = ck.steps.act(u);
            let mut seen_alt: HashSet<(usize, usize)> = HashSet::new();
            for offset in 0..to.len() {
                let t = to[offset] as usize;
                let ai = act[offset] as usize;
                if bad_action_edges.contains(&(u as u32, t as i64, ai)) {
                    continue;
                }
                if doomed[t] {
                    continue;
                }
                if !seen_alt.insert((ai, t)) {
                    continue;
                }
                safe_alternatives_total += 1;
                if safe_alternatives.len() < MAX_ALTS {
                    let a = &model.actions[ai];
                    let t_state = ck.real_step(range.start + offset).unwrap_or_else(|| ck.state_at(t));
                    let delta = diff_state(model, &trace[from_idx].state, &t_state);
                    safe_alternatives.push(SafeAlternative {
                        action: format!("{}{}", a.part_name(), a.part_params()),
                        base_action: a.part_name().to_string(),
                        delta,
                    });
                }
            }
        }
    }

    let steps_before_violation = last_idx.saturating_sub(pivot_step);
    let act_desc = pivot_action.as_deref().unwrap_or("step");
    let reason = if steps_before_violation == 0 {
        format!(
            "Action {} at step {} directly enters the violating state while {} safe alternative(s) existed at step {}.",
            act_desc, pivot_step, safe_alternatives_total, from_idx
        )
    } else {
        format!(
            "Action {} at step {} is the point of no return ({} step(s) before violation): every outgoing path from step {} leads to a violation, while {} safe alternative(s) existed at step {}.",
            act_desc, pivot_step, steps_before_violation, pivot_step, safe_alternatives_total, from_idx
        )
    };

    PivotAnalysis {
        graph_complete,
        bad_states_count,
        doomed_states_count,
        step_doomed,
        pivot_step,
        from_step: Some(from_idx),
        to_step: Some(pivot_step),
        action: pivot_action,
        base_action: pivot_base_action,
        steps_before_violation,
        reason,
        safe_alternatives,
        safe_alternatives_total,
    }
}

// ---------------------------------------------------------------------------------------------
// 4. Automatic CONSTANTS bound shrinking (`-shrink`) via isolated subprocesses
// ---------------------------------------------------------------------------------------------

struct ShrinkAttempt {
    constant: String,
    value: String,
    reproduced: bool,
    status: String,
    exit_code: i32,
    trace_len: Option<usize>,
    error: Option<String>,
}

struct ShrinkReport {
    shrunk: bool,
    original_constants: Vec<(String, String)>,
    shrunk_constants: Vec<(String, String)>,
    shrunk_trace: Option<Json>,
    attempts: Vec<ShrinkAttempt>,
    note: Option<String>,
}

fn render_cfg(cfg: &Config, overrides: &HashMap<String, Value>) -> String {
    let mut out = String::new();
    if !cfg.constants.is_empty() {
        out += "CONSTANTS\n";
        for c in &cfg.constants {
            let mut line = format!("  {}", c.name);
            if let Some(args) = &c.args {
                let a: Vec<String> = args.iter().map(fmt).collect();
                line += &format!("({})", a.join(", "));
            }
            if let Some(val) = overrides.get(&c.name).filter(|_| c.args.is_none() && c.subst.is_none()) {
                line += " = ";
                if let Some(m) = &c.module {
                    line += &format!("[{}] ", m);
                }
                line += &fmt(val);
            } else if let Some(val) = &c.value {
                line += " = ";
                if let Some(m) = &c.module {
                    line += &format!("[{}] ", m);
                }
                line += &fmt(val);
            } else if let Some(sub) = &c.subst {
                line += " <- ";
                if let Some(m) = &c.module {
                    line += &format!("[{}] ", m);
                }
                line += sub;
            }
            out += &line;
            out.push('\n');
        }
    }
    if let Some(s) = &cfg.spec {
        out += &format!("SPECIFICATION {}\n", s);
    }
    if let Some(s) = &cfg.init {
        out += &format!("INIT {}\n", s);
    }
    if let Some(s) = &cfg.next {
        out += &format!("NEXT {}\n", s);
    }
    for inv in &cfg.invariants {
        out += &format!("INVARIANT {}\n", inv);
    }
    for p in &cfg.properties {
        out += &format!("PROPERTY {}\n", p);
    }
    for c in &cfg.constraints {
        out += &format!("CONSTRAINT {}\n", c);
    }
    for c in &cfg.action_constraints {
        out += &format!("ACTION_CONSTRAINT {}\n", c);
    }
    if let Some(s) = &cfg.symmetry {
        out += &format!("SYMMETRY {}\n", s);
    }
    if let Some(s) = &cfg.view {
        out += &format!("VIEW {}\n", s);
    }
    if let Some(s) = &cfg.alias {
        out += &format!("ALIAS {}\n", s);
    }
    for p in &cfg.postconditions {
        out += &format!("POSTCONDITION {}\n", p);
    }
    for p in &cfg.possible {
        out += &format!("_POSSIBLE {}\n", p);
    }
    if let Some(cd) = cfg.check_deadlock {
        out += &format!("CHECK_DEADLOCK {}\n", if cd { "TRUE" } else { "FALSE" });
    }
    out
}

fn json_field<'a>(j: &'a Json, key: &str) -> Option<&'a Json> {
    match j {
        Json::Obj(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
        _ => None,
    }
}

fn json_as_str(j: &Json) -> Option<&str> {
    match j {
        Json::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

fn same_violation(orig_status: &str, orig_name: Option<&str>, child_status: &str, child_name: Option<&str>) -> bool {
    match orig_status {
        "invariant" | "invariant-init" => {
            matches!(child_status, "invariant" | "invariant-init") && child_name == orig_name
        }
        "deadlock" => child_status == "deadlock",
        "action-property" => child_status == "action-property" && child_name == orig_name,
        "implied-init" => child_status == "implied-init" && child_name == orig_name,
        _ => child_status == orig_status && child_name == orig_name,
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_shrink_child_exit(
    orig_status: &str,
    orig_name: Option<&str>,
    code: i32,
    c_status: &str,
    c_name: Option<&str>,
) -> (bool, bool) {
    let expected_repro_exit = exit_code(orig_status);
    let matched_violation = same_violation(orig_status, orig_name, c_status, c_name);
    let repro = matched_violation && code == expected_repro_exit;
    let valid_child_exit = if matched_violation {
        code == expected_repro_exit
    } else if c_status == "ok" {
        code == 0
    } else {
        code == exit_code(c_status) || matches!(code, 10 | 11 | 12 | 13 | 75 | 76)
    };
    (repro, valid_child_exit)
}

fn run_shrink(
    cfg: &Config,
    spec_path: &str,
    dir: &str,
    library_paths: &[String],
    opts: &ExplainOptions,
    orig_status: &str,
    orig_name: Option<&str>,
    host: &HostRef,
) -> ShrinkReport {
    let mut original_constants: Vec<(String, String)> = vec![];
    let mut current: HashMap<String, Value> = HashMap::new();
    let mut shrinkable: Vec<(String, Value)> = vec![];

    for c in &cfg.constants {
        if c.args.is_none() && c.subst.is_none() {
            if let Some(v) = &c.value {
                original_constants.push((c.name.clone(), fmt(v)));
                current.insert(c.name.clone(), v.clone());
                match v {
                    Value::Int(n) if *n > 1 => shrinkable.push((c.name.clone(), v.clone())),
                    Value::Set(s) if !is_probably_infinite(s) => {
                        if let Ok(elems) = s.elems() {
                            if elems.len() >= 2 {
                                shrinkable.push((c.name.clone(), v.clone()));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let exe = host.install();
    if exe.is_empty() || exe == "unknown" {
        return ShrinkReport {
            shrunk: false,
            shrunk_constants: original_constants.clone(),
            original_constants,
            shrunk_trace: None,
            attempts: vec![],
            note: Some("constant shrinking requires native process execution (Host::exec)".into()),
        };
    }

    if shrinkable.is_empty() {
        return ShrinkReport {
            shrunk: false,
            shrunk_constants: original_constants.clone(),
            original_constants,
            shrunk_trace: None,
            attempts: vec![],
            note: Some("no shrinkable integer (>1) or multi-element set constants found in .cfg".into()),
        };
    }

    static SHRINK_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let pid: u32 = {
        #[cfg(not(target_arch = "wasm32"))]
        {
            std::process::id()
        }
        #[cfg(target_arch = "wasm32")]
        {
            0
        }
    };
    let stamp = host.now_ms() as u64;
    let mut attempt_idx = 0usize;
    let mut attempts: Vec<ShrinkAttempt> = vec![];
    let mut best_trace: Option<Json> = None;
    let mut shrunk_any = false;
    let mut exec_error: Option<String> = None;

    let mut test_candidate = |cname: &str, cand_val: Value, cur_map: &HashMap<String, Value>| -> Result<(bool, Option<Json>), String> {
        attempt_idx += 1;
        let seq = SHRINK_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut trial = cur_map.clone();
        trial.insert(cname.to_string(), cand_val.clone());
        let cfg_text = render_cfg(cfg, &trial);
        let tmp_cfg = path_join(
            dir,
            &format!(".everystate-shrink-{}-{}-{}-{}.cfg", pid, stamp, seq, attempt_idx),
        );
        if let Err(e) = host.write_file(&tmp_cfg, cfg_text.as_bytes()) {
            return Err(format!("failed to write temporary config: {}", e));
        }
        let mut cmd: Vec<String> = vec![exe.clone()];
        if !library_paths.is_empty() {
            cmd.push(format!("-DTLA-Library={}", library_paths.join(":")));
        }
        cmd.push("explain".into());
        cmd.push("-json".into());
        cmd.push("-config".into());
        cmd.push(tmp_cfg.clone());
        if !opts.check_deadlock {
            cmd.push("-deadlock".into());
        }
        if let Some(ms) = opts.max_states {
            cmd.push("-max-states".into());
            cmd.push(ms.to_string());
        }
        if let Some(md) = opts.max_depth {
            cmd.push("-max-depth".into());
            cmd.push(md.to_string());
        }
        cmd.push(spec_path.to_string());

        let res = host.exec(&cmd, None);
        let _ = host.remove_file(&tmp_cfg);

        match res {
            Ok((code, stdout, stderr)) => {
                let err_detail = {
                    let s = stderr.trim();
                    if !s.is_empty() { Some(s.to_string()) } else { None }
                };
                let parsed = parse_json(stdout.trim());
                match parsed {
                    Ok(j) => {
                        let c_status = json_field(&j, "status").and_then(json_as_str).unwrap_or("error").to_string();
                        let c_name = json_field(&j, "name").and_then(json_as_str);
                        let c_trace = json_field(&j, "trace").cloned();
                        let tlen = match &c_trace {
                            Some(Json::Arr(a)) => Some(a.len()),
                            _ => None,
                        };
                        let (repro, valid_child_exit) =
                            validate_shrink_child_exit(orig_status, orig_name, code, &c_status, c_name);
                        let attempt_err = if !valid_child_exit {
                            Some(err_detail.unwrap_or_else(|| {
                                format!("unexpected child exit status {} for reported status {}", code, c_status)
                            }))
                        } else {
                            err_detail
                        };
                        attempts.push(ShrinkAttempt {
                            constant: cname.to_string(),
                            value: fmt(&cand_val),
                            reproduced: repro,
                            status: c_status,
                            exit_code: code,
                            trace_len: tlen,
                            error: attempt_err,
                        });
                        Ok((repro, if repro { c_trace } else { None }))
                    }
                    Err(_) => {
                        let detail = err_detail.unwrap_or_else(|| {
                            let s = stdout.trim();
                            if s.is_empty() {
                                format!("empty stdout (exit {})", code)
                            } else {
                                s.chars().take(200).collect()
                            }
                        });
                        attempts.push(ShrinkAttempt {
                            constant: cname.to_string(),
                            value: fmt(&cand_val),
                            reproduced: false,
                            status: if code != 0 {
                                format!("child-error(exit={})", code)
                            } else {
                                "parse-error".into()
                            },
                            exit_code: code,
                            trace_len: None,
                            error: Some(detail.clone()),
                        });
                        if code != 0 {
                            Err(format!("shrink subprocess failed (exit {}): {}", code, detail))
                        } else {
                            Ok((false, None))
                        }
                    }
                }
            }
            Err(e) => Err(format!("subprocess execution failed: {}", e)),
        }
    };

    for (cname, orig_val) in shrinkable {
        if exec_error.is_some() {
            break;
        }
        match orig_val {
            Value::Int(n) if n > 1 => {
                if n <= 12 {
                    for k in 1..n {
                        let cand = Value::Int(k);
                        match test_candidate(&cname, cand.clone(), &current) {
                            Ok((true, tr)) => {
                                current.insert(cname.clone(), cand);
                                best_trace = tr;
                                shrunk_any = true;
                                break;
                            }
                            Ok((false, _)) => {}
                            Err(e) => {
                                exec_error = Some(e);
                                break;
                            }
                        }
                    }
                } else {
                    // Try small bounds 1, 2 first, then binary search [3, n - 1].
                    let mut found_small = false;
                    for k in [1i64, 2i64] {
                        let cand = Value::Int(k);
                        match test_candidate(&cname, cand.clone(), &current) {
                            Ok((true, tr)) => {
                                current.insert(cname.clone(), cand);
                                best_trace = tr;
                                shrunk_any = true;
                                found_small = true;
                                break;
                            }
                            Ok((false, _)) => {}
                            Err(e) => {
                                exec_error = Some(e);
                                found_small = true;
                                break;
                            }
                        }
                    }
                    if !found_small && exec_error.is_none() {
                        let (mut lo, mut hi) = (3i64, n - 1);
                        while lo <= hi {
                            let mid = lo + (hi - lo) / 2;
                            let cand = Value::Int(mid);
                            match test_candidate(&cname, cand.clone(), &current) {
                                Ok((true, tr)) => {
                                    current.insert(cname.clone(), cand);
                                    best_trace = tr;
                                    shrunk_any = true;
                                    hi = mid - 1;
                                }
                                Ok((false, _)) => {
                                    lo = mid + 1;
                                }
                                Err(e) => {
                                    exec_error = Some(e);
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            Value::Set(s) => {
                if let Ok(elems) = s.elems() {
                    let len = elems.len();
                    if len <= 12 {
                        for sz in 1..len {
                            if let Ok(cand) = mk_set(elems[..sz].to_vec()) {
                                match test_candidate(&cname, cand.clone(), &current) {
                                    Ok((true, tr)) => {
                                        current.insert(cname.clone(), cand);
                                        best_trace = tr;
                                        shrunk_any = true;
                                        break;
                                    }
                                    Ok((false, _)) => {}
                                    Err(e) => {
                                        exec_error = Some(e);
                                        break;
                                    }
                                }
                            }
                        }
                    } else {
                        let (mut lo, mut hi) = (1usize, len - 1);
                        while lo <= hi {
                            let mid = lo + (hi - lo) / 2;
                            if let Ok(cand) = mk_set(elems[..mid].to_vec()) {
                                match test_candidate(&cname, cand.clone(), &current) {
                                    Ok((true, tr)) => {
                                        current.insert(cname.clone(), cand);
                                        best_trace = tr;
                                        shrunk_any = true;
                                        hi = mid - 1;
                                    }
                                    Ok((false, _)) => {
                                        lo = mid + 1;
                                    }
                                    Err(e) => {
                                        exec_error = Some(e);
                                        break;
                                    }
                                }
                            } else {
                                break;
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let shrunk_constants: Vec<(String, String)> = original_constants
        .iter()
        .map(|(k, orig)| (k.clone(), current.get(k).map(fmt).unwrap_or_else(|| orig.clone())))
        .collect();

    ShrinkReport {
        shrunk: shrunk_any,
        original_constants,
        shrunk_constants,
        shrunk_trace: best_trace,
        attempts,
        note: exec_error,
    }
}

// ---------------------------------------------------------------------------------------------
// 5. Explanation assembly, JSON, human text, and CLI entry point
// ---------------------------------------------------------------------------------------------

pub struct ExplainReport {
    pub exit_code: i32,
    pub json: String,
    pub text: String,
}

fn state_to_json(model: &Model, s: &StateRef) -> Json {
    let mut fields = Vec::with_capacity(model.vars.len());
    for (i, v) in model.vars.iter().enumerate() {
        fields.push((v.name.to_string(), Json::Str(var_text(s, i))));
    }
    Json::Obj(fields)
}

fn format_explain_ok(ck: &Checker<'_>, graph_complete: bool) -> ExplainReport {
    let mut caveats = vec![];
    if !graph_complete {
        caveats.push("State graph exploration hit -max-states or -max-depth before completion.".to_string());
    }
    let j = Json::Obj(vec![
        ("status".into(), Json::Str("ok".into())),
        ("graphComplete".into(), Json::Bool(graph_complete)),
        (
            "stats".into(),
            Json::Obj(vec![
                ("generated".into(), Json::Int(ck.generated as i64)),
                ("distinct".into(), Json::Int(ck.states.len() as i64)),
                ("expanded".into(), Json::Int(ck.head as i64)),
                ("depth".into(), Json::Int(ck.depth as i64)),
            ]),
        ),
        ("caveats".into(), Json::Arr(caveats.iter().map(|s| Json::Str(s.clone())).collect())),
        ("message".into(), Json::Str("No safety, invariant, or deadlock violation found.".into())),
    ]);
    let mut text = format!(
        "No violation found ({} distinct states, {} generated, depth {}, graph {}).\n",
        ck.states.len(),
        ck.generated,
        ck.depth,
        if graph_complete { "complete" } else { "truncated" }
    );
    for c in &caveats {
        text += &format!("Note: {}\n", c);
    }
    ExplainReport { exit_code: 0, json: j.text(), text }
}

fn format_non_violation_error(res: &CheckResult) -> ExplainReport {
    let code = crate::cli::exit_of(res);
    let msg = res.message.clone().unwrap_or_else(|| format!("Model check ended with status {}", res.status));
    let j = Json::Obj(vec![
        ("status".into(), Json::Str(res.status.into())),
        ("message".into(), Json::Str(msg.clone())),
    ]);
    ExplainReport { exit_code: code, json: j.text(), text: format!("Error ({}): {}\n", res.status, msg) }
}

#[allow(clippy::too_many_arguments)]
pub fn run_explain(
    model: &Model,
    cfg: &Config,
    spec_path: &str,
    dir: &str,
    library_paths: &[String],
    opts: &ExplainOptions,
    host: &HostRef,
) -> ExplainReport {
    let mut ck = Checker::new(
        model,
        CheckOptions {
            check_deadlock: opts.check_deadlock && model.check_deadlock,
            record_graph: true,
            lncheck: LnCheck::Off,
            par: None,
            store: None,
            coverage: false,
            analyze: false,
        },
    );
    ck.set_limits(opts.max_states, opts.max_depth);
    ck.collect_violations();
    if model.view.is_some() || model.symmetry.is_some() {
        ck.keep_real_steps();
    }
    let mut ev = NoEvents;
    let res = ck.run(&mut ev);
    if res.status != "ok" {
        return format_non_violation_error(&res);
    }

    let graph_complete = !ck.truncated();
    let Some(col) = ck.collected_violations() else {
        return format_explain_ok(&ck, graph_complete);
    };
    let Some(first) = &col.first else {
        return format_explain_ok(&ck, graph_complete);
    };
    let trace = first.trace.as_deref().unwrap_or(&[]);
    let status = first.status;
    let vname = first.name.as_deref();

    let slice = compute_coi_slice(model, status, vname, trace);
    let pivot = compute_pivot(model, &ck, status, trace, col);

    let mut caveats: Vec<String> = vec![];
    if !graph_complete {
        caveats.push("State graph exploration was truncated by -max-states or -max-depth; non-doomed states and safe alternatives are relative to the explored graph.".into());
    }
    if model.view.is_some() {
        caveats.push("VIEW abstraction is active; state equivalence classes reflect the VIEW projection.".into());
    }
    if model.symmetry.is_some() {
        caveats.push("SYMMETRY reduction is active; graph states represent symmetry orbits.".into());
    }
    if opts.workers > 1 {
        caveats.push("Used 1 worker so the full transition graph is available for causal pivot analysis.".into());
    }

    let shrink_report = if opts.shrink {
        Some(run_shrink(cfg, spec_path, dir, library_paths, opts, status, vname, host))
    } else {
        None
    };

    // Assemble JSON trace steps.
    let mut trace_json: Vec<Json> = Vec::with_capacity(trace.len());
    let mut step_deltas: Vec<Vec<(String, ValueDiff)>> = Vec::with_capacity(trace.len());
    for (i, t) in trace.iter().enumerate() {
        let deltas = if i == 0 { vec![] } else { diff_state(model, &trace[i - 1].state, &t.state) };
        let delta_j = if i == 0 {
            Json::Null
        } else {
            Json::Obj(deltas.iter().map(|(k, d)| (k.clone(), diff_value_to_json(d))).collect())
        };
        let (act_j, base_act_j) = match t.action {
            Some(ai) => {
                let a = &model.actions[ai];
                (
                    Json::Str(format!("{}{}", a.part_name(), a.part_params())),
                    Json::Str(a.part_name().to_string()),
                )
            }
            None => (Json::Null, Json::Null),
        };
        let sinfo = &slice.steps[i];
        trace_json.push(Json::Obj(vec![
            ("step".into(), Json::Int(i as i64)),
            ("action".into(), act_j),
            ("baseAction".into(), base_act_j),
            ("state".into(), state_to_json(model, &t.state)),
            ("delta".into(), delta_j),
            ("doomed".into(), Json::Bool(pivot.step_doomed[i])),
            ("relevant".into(), Json::Bool(sinfo.relevant)),
            ("reason".into(), Json::Str(sinfo.reason.clone())),
            ("sliceVars".into(), Json::Arr(sinfo.slice_vars.iter().map(|s| Json::Str(s.clone())).collect())),
        ]));
        step_deltas.push(deltas);
    }

    let relevant_vars: Vec<String> = slice.variables.iter().filter(|v| v.relevant).map(|v| v.name.clone()).collect();
    let irrelevant_vars: Vec<String> = slice.variables.iter().filter(|v| !v.relevant).map(|v| v.name.clone()).collect();
    let relevant_steps = slice.steps.iter().filter(|s| s.relevant).count();

    let slice_json = Json::Obj(vec![
        ("seedVars".into(), Json::Arr(slice.seed_vars.iter().map(|s| Json::Str(s.clone())).collect())),
        ("relevantVars".into(), Json::Arr(relevant_vars.iter().map(|s| Json::Str(s.clone())).collect())),
        ("irrelevantVars".into(), Json::Arr(irrelevant_vars.iter().map(|s| Json::Str(s.clone())).collect())),
        (
            "variables".into(),
            Json::Arr(
                slice
                    .variables
                    .iter()
                    .map(|v| {
                        Json::Obj(vec![
                            ("name".into(), Json::Str(v.name.clone())),
                            ("relevant".into(), Json::Bool(v.relevant)),
                            ("reason".into(), Json::Str(v.reason.clone())),
                        ])
                    })
                    .collect(),
            ),
        ),
        ("relevantSteps".into(), Json::Int(relevant_steps as i64)),
        ("totalSteps".into(), Json::Int(trace.len() as i64)),
    ]);

    let alts_json = Json::Arr(
        pivot
            .safe_alternatives
            .iter()
            .map(|a| {
                Json::Obj(vec![
                    ("action".into(), Json::Str(a.action.clone())),
                    ("baseAction".into(), Json::Str(a.base_action.clone())),
                    (
                        "delta".into(),
                        Json::Obj(a.delta.iter().map(|(k, d)| (k.clone(), diff_value_to_json(d))).collect()),
                    ),
                ])
            })
            .collect(),
    );

    let pivot_json = Json::Obj(vec![
        ("pivotStep".into(), Json::Int(pivot.pivot_step as i64)),
        ("fromStep".into(), pivot.from_step.map_or(Json::Null, |x| Json::Int(x as i64))),
        ("toStep".into(), pivot.to_step.map_or(Json::Null, |x| Json::Int(x as i64))),
        ("action".into(), pivot.action.as_ref().map_or(Json::Null, |s| Json::Str(s.clone()))),
        ("baseAction".into(), pivot.base_action.as_ref().map_or(Json::Null, |s| Json::Str(s.clone()))),
        ("stepsBeforeViolation".into(), Json::Int(pivot.steps_before_violation as i64)),
        ("graphComplete".into(), Json::Bool(pivot.graph_complete)),
        ("reason".into(), Json::Str(pivot.reason.clone())),
        ("safeAlternativesTotal".into(), Json::Int(pivot.safe_alternatives_total as i64)),
        ("safeAlternatives".into(), alts_json),
    ]);

    let mut root_fields: Vec<(String, Json)> = vec![
        ("status".into(), Json::Str(status.into())),
        ("name".into(), vname.map_or(Json::Null, |s| Json::Str(s.into()))),
        ("graphComplete".into(), Json::Bool(graph_complete)),
        (
            "stats".into(),
            Json::Obj(vec![
                ("generated".into(), Json::Int(ck.generated as i64)),
                ("distinct".into(), Json::Int(ck.states.len() as i64)),
                ("expanded".into(), Json::Int(ck.head as i64)),
                ("depth".into(), Json::Int(ck.depth as i64)),
                ("badStates".into(), Json::Int(pivot.bad_states_count as i64)),
                ("doomedStates".into(), Json::Int(pivot.doomed_states_count as i64)),
            ]),
        ),
        ("caveats".into(), Json::Arr(caveats.iter().map(|s| Json::Str(s.clone())).collect())),
        ("pivotStep".into(), Json::Int(pivot.pivot_step as i64)),
        ("pivot".into(), pivot_json),
        ("slice".into(), slice_json),
        ("trace".into(), Json::Arr(trace_json)),
    ];

    if let Some(sr) = &shrink_report {
        let orig_j = Json::Obj(sr.original_constants.iter().map(|(k, v)| (k.clone(), Json::Str(v.clone()))).collect());
        let shrunk_j = Json::Obj(sr.shrunk_constants.iter().map(|(k, v)| (k.clone(), Json::Str(v.clone()))).collect());
        let attempts_j = Json::Arr(
            sr.attempts
                .iter()
                .map(|a| {
                    let mut fields = vec![
                        ("constant".into(), Json::Str(a.constant.clone())),
                        ("value".into(), Json::Str(a.value.clone())),
                        ("reproduced".into(), Json::Bool(a.reproduced)),
                        ("status".into(), Json::Str(a.status.clone())),
                        ("exitCode".into(), Json::Int(a.exit_code as i64)),
                        ("traceLen".into(), a.trace_len.map_or(Json::Null, |n| Json::Int(n as i64))),
                    ];
                    if let Some(err) = &a.error {
                        fields.push(("error".into(), Json::Str(err.clone())));
                    }
                    Json::Obj(fields)
                })
                .collect(),
        );
        root_fields.push(("shrunk".into(), Json::Bool(sr.shrunk)));
        root_fields.push(("originalConstants".into(), orig_j));
        root_fields.push(("shrunkConstants".into(), shrunk_j));
        root_fields.push(("shrunkTrace".into(), sr.shrunk_trace.clone().unwrap_or(Json::Null)));
        root_fields.push(("shrinkAttempts".into(), attempts_j));
        if let Some(n) = &sr.note {
            root_fields.push(("shrinkNote".into(), Json::Str(n.clone())));
        }
    }

    // Build concise human-readable report.
    let mut text = String::new();
    match (status, vname) {
        ("deadlock", _) => text += &format!("Deadlock reached (trace: {} states, {} distinct, graph {}).\n", trace.len(), ck.states.len(), if graph_complete { "complete" } else { "truncated" }),
        (_, Some(nm)) => text += &format!("Violation {} ({}) (trace: {} states, {} distinct, graph {}).\n", nm, status, trace.len(), ck.states.len(), if graph_complete { "complete" } else { "truncated" }),
        _ => text += &format!("Violation ({}) (trace: {} states, {} distinct, graph {}).\n", status, trace.len(), ck.states.len(), if graph_complete { "complete" } else { "truncated" }),
    }
    for c in &caveats {
        text += &format!("Note: {}\n", c);
    }

    text += "\nCausal Pivot (Point of No Return):\n";
    text += &format!("  Step {}: {}\n", pivot.pivot_step, pivot.reason);
    if !pivot.safe_alternatives.is_empty() {
        text += &format!("  Safe alternative(s) at step {}:\n", pivot.from_step.unwrap_or(0));
        for a in &pivot.safe_alternatives {
            let summary = if a.delta.is_empty() {
                "(no state change)".to_string()
            } else {
                a.delta
                    .iter()
                    .map(|(k, d)| format!("{}: {}", k, fmt_diff_inline(d).unwrap_or_else(|| "...".into())))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            text += &format!("    - {} ({})\n", a.action, summary);
        }
    }

    text += "\nCone of Influence (COI) Slice:\n";
    text += &format!(
        "  Relevant variables ({}): {}\n",
        relevant_vars.len(),
        if relevant_vars.is_empty() { "(none)".into() } else { relevant_vars.join(", ") }
    );
    if !irrelevant_vars.is_empty() {
        text += &format!("  Irrelevant variables ({}): {}\n", irrelevant_vars.len(), irrelevant_vars.join(", "));
    }
    text += &format!("  Relevant steps: {}/{}\n", relevant_steps, trace.len());

    text += "\nCounterexample Trace (Structural Deltas):\n";
    for (i, t) in trace.iter().enumerate() {
        let mut tags: Vec<&str> = vec![];
        if slice.steps[i].relevant {
            tags.push("RELEVANT");
        } else {
            tags.push("irrelevant");
        }
        if i == pivot.pivot_step {
            tags.push("PIVOT");
        }
        if pivot.step_doomed[i] {
            tags.push("DOOMED");
        }
        let lbl = action_label(if i == 0 { None } else { t.action.map(|a| &model.actions[a]) });
        text += &format!("Step {} [{}]: {}\n", i, tags.join(", "), lbl);
        if i == 0 {
            text += &state_text(model, &t.state);
        } else {
            text += &format_deltas_text(&step_deltas[i], "  ");
        }
    }

    if let Some(sr) = &shrink_report {
        text += "\nConstant Bound Shrinking:\n";
        if sr.shrunk {
            for ((k, old_v), (_, new_v)) in sr.original_constants.iter().zip(sr.shrunk_constants.iter()) {
                if old_v != new_v {
                    text += &format!("  {}: {} -> {}\n", k, old_v, new_v);
                } else {
                    text += &format!("  {}: {} (unchanged)\n", k, old_v);
                }
            }
            if let Some(Json::Arr(tr)) = &sr.shrunk_trace {
                text += &format!("  Minimal counterexample trace length: {} state(s)\n", tr.len());
            }
        } else {
            text += "  No smaller constant bounds reproduced the violation.\n";
        }
        text += &format!("  Shrink attempts: {}\n", sr.attempts.len());
        if let Some(n) = &sr.note {
            text += &format!("  Note: {}\n", n);
        }
    }

    ExplainReport {
        exit_code: exit_code(status),
        json: Json::Obj(root_fields).text(),
        text,
    }
}

pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut spec: Option<String> = None;
    let mut config: Option<String> = None;
    let mut json = false;
    let mut opts = ExplainOptions::default();

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            "-config" => {
                i += 1;
                config = argv.get(i).cloned();
            }
            "-deadlock" => opts.check_deadlock = false,
            "-json" | "--json" => json = true,
            "-shrink" | "--shrink" => opts.shrink = true,
            "-max-states" => {
                i += 1;
                match argv.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => opts.max_states = Some(n),
                    _ => {
                        host.print("Error: -max-states requires a positive integer.\n");
                        return 1;
                    }
                }
            }
            "-max-depth" => {
                i += 1;
                match argv.get(i).and_then(|s| s.parse::<u32>().ok()) {
                    Some(n) if n > 0 => opts.max_depth = Some(n),
                    _ => {
                        host.print("Error: -max-depth requires a positive integer.\n");
                        return 1;
                    }
                }
            }
            "-workers" => {
                i += 1;
                match argv.get(i).map(|s| s.as_str()) {
                    Some("auto") => opts.workers = 1,
                    Some(n) => match n.parse::<usize>() {
                        Ok(k) if k >= 1 => opts.workers = k,
                        _ => {
                            host.print("Error: -workers requires a positive integer or 'auto'.\n");
                            return 1;
                        }
                    },
                    None => {
                        host.print("Error: -workers requires a positive integer or 'auto'.\n");
                        return 1;
                    }
                }
            }
            _ if a.starts_with('-') => {
                host.print(&format!("Error: unrecognized option: {}\n{}", a, USAGE));
                return 1;
            }
            _ => {
                if spec.is_some() {
                    host.print(&format!("Error: more than one input file: {}\n", a));
                    return 1;
                }
                spec = Some(a.to_string());
            }
        }
        i += 1;
    }

    let Some(spec) = spec else {
        host.print(&format!("Error: Missing input TLA+ module.\n{}", USAGE));
        return 1;
    };

    let spec_path = if spec.ends_with(".tla") { spec.clone() } else { format!("{}.tla", spec) };
    let cwd = host.cwd();
    let abs_spec = path_resolve(&cwd, &spec_path);
    let dir = dirname(&abs_spec);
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

    let parsed: Rc<RefCell<Vec<String>>> = Rc::new(RefCell::new(vec![]));
    let mut libs = vec![dir.clone()];
    libs.extend(library_paths.iter().cloned());
    let resolve = file_resolver(host.clone(), libs, parsed);

    let setup = (|| -> Result<(Config, Model), Box<Fail>> {
        if !host.exists(&cfg_path) {
            return crate::intern::err(
                "config",
                format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path),
            );
        }
        let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
        let cfg = parse_config(&text)?;
        let model = build_model(&root_name, resolve, &cfg, host.clone())?;
        Ok((cfg, model))
    })();

    let (cfg, model) = match setup {
        Ok(x) => x,
        Err(e) => {
            if json {
                let (o, code) = setup_error_json(&e);
                host.print(&format!("{}\n", o));
                return code;
            }
            let (code, msg) = match &*e {
                Fail::Tla(t) if t.kind == "config" => (151, t.msg.clone()),
                Fail::Tla(t) => (150, t.msg.clone()),
                Fail::Check { message, .. } => (255, message.clone()),
                Fail::Found => (255, "internal error".into()),
            };
            host.print(&format!("Error: {}\n", msg));
            return code;
        }
    };

    let rep = run_explain(&model, &cfg, &abs_spec, &dir, library_paths, &opts, &host);
    if json {
        host.print(&format!("{}\n", rep.json));
    } else {
        host.print(&rep.text);
    }
    rep.exit_code
}

// ---------------------------------------------------------------------------------------------
// Unit tests for recursive structural value diffing
// ---------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::str_id;
    use crate::value::{make_fcn_from_pairs, make_record, TupleV};

    #[test]
    fn diff_scalar_and_equal() {
        assert_eq!(diff_value(&Value::Int(1), &Value::Int(1)), None);
        assert_eq!(
            diff_value(&Value::Int(1), &Value::Int(2)),
            Some(ValueDiff::Scalar { from: "1".into(), to: "2".into() })
        );
    }

    #[test]
    fn diff_nested_record_set_sequence_function() {
        let a_rec = make_record(
            &[str_id("status"), str_id("tags"), str_id("log"), str_id("old")],
            vec![
                Value::Str(str_id("idle")),
                mk_set(vec![Value::Int(1), Value::Int(2)]).unwrap(),
                Value::Tuple(TupleV::rc(vec![Value::Str(str_id("a"))])),
                Value::Bool(true),
            ],
        );
        let b_rec = make_record(
            &[str_id("status"), str_id("tags"), str_id("log"), str_id("extra")],
            vec![
                Value::Str(str_id("open")),
                mk_set(vec![Value::Int(2), Value::Int(3)]).unwrap(),
                Value::Tuple(TupleV::rc(vec![Value::Str(str_id("a")), Value::Str(str_id("b"))])),
                Value::Int(42),
            ],
        );
        let d = diff_value(&a_rec, &b_rec).expect("expected record diff");
        match d {
            ValueDiff::Record { added, removed, changed } => {
                assert_eq!(added, vec![("extra".into(), "42".into())]);
                assert_eq!(removed, vec![("old".into(), "TRUE".into())]);
                assert_eq!(changed.len(), 3);
                assert_eq!(
                    changed[0],
                    (
                        "log".into(),
                        ValueDiff::Sequence {
                            old_len: 1,
                            new_len: 2,
                            added: vec![(2, "\"b\"".into())],
                            removed: vec![],
                            changed: vec![],
                        }
                    )
                );
                assert_eq!(
                    changed[1],
                    ("status".into(), ValueDiff::Scalar { from: "\"idle\"".into(), to: "\"open\"".into() })
                );
                assert_eq!(
                    changed[2],
                    ("tags".into(), ValueDiff::Set { added: vec!["3".into()], removed: vec!["1".into()] })
                );
            }
            other => panic!("unexpected diff kind: {:?}", other),
        }

        let f1 = make_fcn_from_pairs(vec![(Value::Int(1), Value::Int(10)), (Value::Int(2), Value::Int(20))]).unwrap();
        let f2 = make_fcn_from_pairs(vec![(Value::Int(1), Value::Int(15)), (Value::Int(3), Value::Int(30))]).unwrap();
        let fd = diff_value(&f1, &f2).expect("expected fcn diff");
        match fd {
            ValueDiff::Function { added, removed, changed } => {
                assert_eq!(added, vec![("3".into(), "30".into())]);
                assert_eq!(removed, vec![("2".into(), "20".into())]);
                assert_eq!(changed, vec![("1".into(), ValueDiff::Scalar { from: "10".into(), to: "15".into() })]);
            }
            other => panic!("unexpected diff kind: {:?}", other),
        }
    }

    #[test]
    fn shrink_child_exit_validation_requires_matching_violation_exit_code() {
        // Exact match passes
        assert_eq!(validate_shrink_child_exit("invariant", Some("Inv"), 12, "invariant", Some("Inv")), (true, true));
        assert_eq!(validate_shrink_child_exit("deadlock", None, 11, "deadlock", None), (true, true));
        assert_eq!(
            validate_shrink_child_exit("action-property", Some("AP"), 13, "action-property", Some("AP")),
            (true, true)
        );
        assert_eq!(validate_shrink_child_exit("liveness", Some("L"), 13, "liveness", Some("L")), (true, true));
        // Write/config error (151) or mismatched violation exit code must NOT count as reproduction
        assert_eq!(validate_shrink_child_exit("invariant", Some("Inv"), 151, "invariant", Some("Inv")), (false, false));
        assert_eq!(validate_shrink_child_exit("invariant", Some("Inv"), 11, "invariant", Some("Inv")), (false, false));
        assert_eq!(validate_shrink_child_exit("deadlock", None, 12, "deadlock", None), (false, false));
        assert_eq!(validate_shrink_child_exit("deadlock", None, 151, "deadlock", None), (false, false));
        // Clean ok run with exit 0 is valid non-reproduction; ok with exit 151 is invalid
        assert_eq!(validate_shrink_child_exit("invariant", Some("Inv"), 0, "ok", None), (false, true));
        assert_eq!(validate_shrink_child_exit("invariant", Some("Inv"), 151, "ok", None), (false, false));
    }
}
