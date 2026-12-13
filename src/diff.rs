//! Semantic specification diffing (`everystate diff Old.tla New.tla`).
//!
//! Because `everystate` leaks parsed `&'static Node` ASTs and keeps a process-global `GLOBAL_STRS`
//! interner whose insertion order affects `CHOOSE` and string ordering, `Old.tla` and `New.tla` are
//! never checked in the same process. Instead, `everystate diff` spawns two isolated child
//! subprocesses (`everystate diff --dump-canonical ...`) via `Host::exec` using `Host::install()`.
//!
//! Each child runs bounded BFS exploration and emits a `GLOBAL_STRS`-independent `CanonicalSnapshot`
//! JSON document. The parent parses both snapshots and runs the pure, wasm32-compatible semantic
//! diff engine `diff_snapshots(&old, &new, &opts)`:
//!   1. Variable schema diff (`addedVars`, `removedVars`, `sharedVars`, `projectedVars`)
//!   2. Projected reachable state delta (`newlyReachableStates`, `lostStates` with shortest witnesses)
//!   3. Refinement check modulo stuttering (`initViolations`, `refinementViolations`, `refinesOld`)
//!   4. Action coverage/liveness delta (`addedActions`, `removedActions`, `newlyDeadActions`, `newlyLiveActions`)
//!   5. Safety and deadlock regressions/fixes (`oldSafetyOk`, `newSafetyOk`, `safetyRegression`, `safetyFixed`,
//!      `deadlockRegression`, `deadlockFixed`)
//!   6. Explicit caveats (`incompleteGraph`, `projected`, `emptyProjection`, `viewOrSymmetry`, `constraints`)

use crate::cfg::{parse_config, Config};
use crate::checker::{CheckOptions, Checker, LnCheck, NO_PARENT, NoEvents, TraceStep};
use crate::cli::{basename, dirname, file_resolver, path_join, path_resolve, setup_error_json};
use crate::conform::{parse_json, Json};
use crate::eval::StateRef;
use crate::host::{HostRef, Quiet};
use crate::intern::{err, name_str, str_of, Fail, R};
use crate::liveness::PreparedLiveness;
use crate::model::{build_model, Action, Model};
use crate::value::{fmt, Inf, SetK, SetV, Value};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

// ---------------------------------------------------------------------------------------------
// CLI usage & options
// ---------------------------------------------------------------------------------------------

pub const USAGE: &str = concat!(
    "everystate diff - semantic diff between two TLA+ specifications\n\n",
    "Usage: everystate diff [options] OLD_SPEC[.tla] NEW_SPEC[.tla]\n\n",
    "Options:\n",
    "  -old-config FILE       configuration file for OLD_SPEC (default: OLD_SPEC.cfg if present)\n",
    "  -new-config FILE       configuration file for NEW_SPEC (default: NEW_SPEC.cfg if present)\n",
    "  -project v1,v2,...     comma-separated variable projection (default: shared variables)\n",
    "  -max-states N          cap BFS graph states for both specs (0 = unbounded)\n",
    "  -max-depth N           cap BFS graph depth for both specs\n",
    "  -max-witnesses N       max shortest witnesses per category (default: 5)\n",
    "  -fail-on-regression    exit 1 on safetyRegression, deadlockRegression, temporalRegression, or !refinesOld\n",
    "  -json                  print a single JSON diff report\n",
    "  -h, -help, --help      show this help message\n\n",
    "Exit status: 0 on success (or 1 with -fail-on-regression when a regression is detected),\n",
    "1 on CLI/diff error, 10 assumption, 75 evaluation error, 150 parse error, 151 config error.\n"
);

pub const DEFAULT_MAX_PRODUCT_STATES: usize = 200_000;

#[derive(Clone, Debug)]
pub struct DiffOptions {
    pub project: Option<Vec<String>>,
    pub max_witnesses: usize,
    pub fail_on_regression: bool,
    pub max_product_states: usize,
}

impl Default for DiffOptions {
    fn default() -> Self {
        DiffOptions {
            project: None,
            max_witnesses: 5,
            fail_on_regression: false,
            max_product_states: DEFAULT_MAX_PRODUCT_STATES,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct DumpOptions {
    pub config: Option<String>,
    pub project: Option<Vec<String>>,
    pub max_states: Option<usize>,
    pub max_depth: Option<u32>,
}

// ---------------------------------------------------------------------------------------------
// Canonical, GLOBAL_STRS-independent TLA+ value encoding
// ---------------------------------------------------------------------------------------------

fn js(s: &str) -> Json {
    Json::Str(s.to_string())
}

fn ju(n: usize) -> Json {
    Json::Int(n as i64)
}

fn ju64(n: u64) -> Json {
    Json::Int(n as i64)
}

/// Encodes a TLA+ value into:
///   1. `key`: a collision-free, `GLOBAL_STRS`-independent canonical JSON string (tagged by TLA+
///      value kind so distinct TLA+ types never collide and records/sets/functions are canonically
///      sorted independently of intern order).
///   2. `display`: deterministic clean JSON for witness traces (sorted record keys, sorted sets).
pub fn canonical_value(v: &Value) -> (String, Json) {
    match v {
        Value::Bool(b) => (if *b { "true".into() } else { "false".into() }, Json::Bool(*b)),
        Value::Int(i) => (i.to_string(), Json::Int(*i)),
        Value::Str(id) => {
            let s = str_of(*id);
            (Json::Str(s.to_string()).text(), Json::Str(s.to_string()))
        }
        Value::Model(id) => {
            let s = str_of(*id);
            let k = format!("{{\"$m\":{}}}", Json::Str(s.to_string()).text());
            (k, Json::Str(s.to_string()))
        }
        Value::Tuple(t) => {
            let mut ks = Vec::with_capacity(t.len());
            let mut ds = Vec::with_capacity(t.len());
            for item in t.iter() {
                let (k, d) = canonical_value(item);
                ks.push(k);
                ds.push(d);
            }
            (format!("{{\"$q\":[{}]}}", ks.join(",")), Json::Arr(ds))
        }
        Value::Record(r) => {
            let mut entries: Vec<(String, String, Json)> = Vec::with_capacity(r.names.len());
            for (nm, val) in r.names.iter().zip(r.vals.iter()) {
                let fname = str_of(*nm).to_string();
                let (vk, vd) = canonical_value(val);
                entries.push((fname, vk, vd));
            }
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            let mut kparts = Vec::with_capacity(entries.len());
            let mut dobj = Vec::with_capacity(entries.len());
            for (fname, vk, vd) in entries {
                kparts.push(format!("[{},{}]", Json::Str(fname.clone()).text(), vk));
                dobj.push((fname, vd));
            }
            (format!("{{\"$r\":[{}]}}", kparts.join(",")), Json::Obj(dobj))
        }
        Value::Fcn(f) => {
            let mut entries: Vec<(String, String, String, Json)> = Vec::with_capacity(f.dom.len());
            for (dk, dv) in f.dom.iter().zip(f.vals.iter()) {
                let (kk, _) = canonical_value(dk);
                let disp_key = display_fcn_key(dk);
                let (vk, vd) = canonical_value(dv);
                entries.push((kk, disp_key, vk, vd));
            }
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            let mut kparts = Vec::with_capacity(entries.len());
            let mut dobj = Vec::with_capacity(entries.len());
            for (kk, disp_key, vk, vd) in entries {
                kparts.push(format!("[{},{}]", kk, vk));
                dobj.push((disp_key, vd));
            }
            (format!("{{\"$f\":[{}]}}", kparts.join(",")), Json::Obj(dobj))
        }
        Value::Set(s) => {
            if s.enumerable() {
                if let Ok(elems) = s.elems() {
                    let mut items: Vec<(String, Json)> = Vec::with_capacity(elems.len());
                    for e in elems {
                        items.push(canonical_value(e));
                    }
                    items.sort_by(|a, b| a.0.cmp(&b.0));
                    items.dedup_by(|a, b| a.0 == b.0);
                    let mut ks = Vec::with_capacity(items.len());
                    let mut ds = Vec::with_capacity(items.len());
                    for (k, d) in items {
                        ks.push(k);
                        ds.push(d);
                    }
                    return (format!("{{\"$s\":[{}]}}", ks.join(",")), Json::Arr(ds));
                }
            }
            let sym = canonical_sym_set(s);
            let k = format!("{{\"$sym\":{}}}", Json::Str(sym.clone()).text());
            (k, Json::Str(sym))
        }
        _ => {
            let txt = fmt(v);
            let k = format!("{{\"$u\":{}}}", Json::Str(txt.clone()).text());
            (k, Json::Str(txt))
        }
    }
}

fn display_fcn_key(v: &Value) -> String {
    match v {
        Value::Str(s) | Value::Model(s) => str_of(*s).to_string(),
        Value::Int(i) => i.to_string(),
        Value::Bool(b) => if *b { "true".into() } else { "false".into() },
        _ => canonical_tla_fmt(v),
    }
}

fn canonical_sym_set(s: &SetV) -> String {
    match &s.k {
        SetK::Enum(es) => {
            let mut parts: Vec<String> = es.iter().map(canonical_tla_fmt).collect();
            parts.sort();
            parts.dedup();
            format!("{{{}}}", parts.join(", "))
        }
        SetK::Interval(lo, hi) => format!("{}..{}", lo, hi),
        SetK::Subset(inner) => format!("SUBSET ({})", canonical_sym_set(inner)),
        SetK::FcnSet(d, r) => format!("[{} -> {}]", canonical_sym_set(d), canonical_sym_set(r)),
        SetK::RecSet(names, sets) => {
            let mut fields: Vec<(String, String)> = names
                .iter()
                .zip(sets.iter())
                .map(|(n, sv)| (str_of(*n).to_string(), canonical_sym_set(sv)))
                .collect();
            fields.sort_by(|a, b| a.0.cmp(&b.0));
            let body: Vec<String> = fields.into_iter().map(|(n, sv)| format!("{}: {}", n, sv)).collect();
            format!("[{}]", body.join(", "))
        }
        SetK::Cross(parts) => {
            let ps: Vec<String> = parts.iter().map(|p| canonical_sym_set(p)).collect();
            format!("({})", ps.join(" \\X "))
        }
        SetK::Seq(inner) => format!("Seq({})", canonical_sym_set(inner)),
        SetK::Inf(Inf::Nat) => "Nat".into(),
        SetK::Inf(Inf::Int) => "Int".into(),
        SetK::Inf(Inf::Real) => "Real".into(),
        SetK::Inf(Inf::String) => "STRING".into(),
        SetK::Any => "ANY".into(),
        SetK::KSubset(k, inner) => format!("kSubset({}, {})", k, canonical_sym_set(inner)),
        SetK::Cup(a, b) => format!("({} \\cup {})", canonical_sym_set(a), canonical_sym_set(b)),
        SetK::Cap(a, b) => format!("({} \\cap {})", canonical_sym_set(a), canonical_sym_set(b)),
        SetK::Diff(a, b) => format!("({} \\ {})", canonical_sym_set(a), canonical_sym_set(b)),
        SetK::Union(parts) => {
            let mut ps: Vec<String> = parts.iter().map(|p| canonical_sym_set(p)).collect();
            ps.sort();
            format!("UNION {{{}}}", ps.join(", "))
        }
        SetK::Filter(fs) => format!("Filter({})", canonical_sym_set(&fs.s)),
    }
}

/// Deterministic TLA-style formatting independent of `GLOBAL_STRS` intern order.
fn canonical_tla_fmt(v: &Value) -> String {
    match v {
        Value::Bool(true) => "TRUE".into(),
        Value::Bool(false) => "FALSE".into(),
        Value::Int(i) => i.to_string(),
        Value::Str(s) => Json::Str(str_of(*s).to_string()).text(),
        Value::Model(s) => str_of(*s).to_string(),
        Value::Tuple(t) => {
            let ps: Vec<String> = t.iter().map(canonical_tla_fmt).collect();
            format!("<<{}>>", ps.join(", "))
        }
        Value::Record(r) => {
            let mut fs: Vec<(String, String)> = r
                .names
                .iter()
                .zip(r.vals.iter())
                .map(|(n, val)| (str_of(*n).to_string(), canonical_tla_fmt(val)))
                .collect();
            fs.sort_by(|a, b| a.0.cmp(&b.0));
            let body: Vec<String> = fs.into_iter().map(|(n, val)| format!("{} |-> {}", n, val)).collect();
            format!("[{}]", body.join(", "))
        }
        Value::Fcn(f) => {
            let mut pairs: Vec<(String, String)> = f
                .dom
                .iter()
                .zip(f.vals.iter())
                .map(|(k, val)| (canonical_tla_fmt(k), canonical_tla_fmt(val)))
                .collect();
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            let body: Vec<String> = pairs.into_iter().map(|(k, val)| format!("{} :> {}", k, val)).collect();
            format!("({})", body.join(" @@ "))
        }
        Value::Set(s) => {
            if s.enumerable() {
                if let Ok(es) = s.elems() {
                    let mut ps: Vec<String> = es.iter().map(canonical_tla_fmt).collect();
                    ps.sort();
                    ps.dedup();
                    return format!("{{{}}}", ps.join(", "));
                }
            }
            canonical_sym_set(s)
        }
        _ => fmt(v),
    }
}

fn canonical_action_name(a: &Action) -> String {
    let base = a.part_name();
    let vals = a.part_vals();
    if vals.is_empty() {
        format!("{}{}", base, a.part_params())
    } else {
        let ps: Vec<String> = vals.iter().map(|(_, v)| canonical_tla_fmt(v)).collect();
        format!("{}({})", base, ps.join(", "))
    }
}

// ---------------------------------------------------------------------------------------------
// Canonical Snapshot structures + JSON serialization/deserialization
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub struct ActionCount {
    pub name: String,
    pub count: u64,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SnapshotState {
    /// Per-variable canonical keys, parallel to `CanonicalSnapshot::dumped_vars`.
    pub keys: Vec<String>,
    /// Per-variable deterministic display JSON, parallel to `CanonicalSnapshot::dumped_vars`.
    pub display: Vec<Json>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SnapshotNode {
    pub state_idx: usize,
    pub parent: Option<usize>,
    pub action_idx: Option<usize>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SnapshotEdge {
    pub from_node: usize,
    pub to_state_idx: usize,
    pub action_idx: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub struct WitnessStep {
    pub action: Option<String>,
    pub state: Vec<(String, Json)>,
}

impl WitnessStep {
    fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("action".into(), self.action.as_deref().map(js).unwrap_or(Json::Null)),
            ("state".into(), Json::Obj(self.state.clone())),
        ])
    }

    fn from_json(j: &Json) -> Result<Self, String> {
        let action = match j.get("action") {
            None | Some(Json::Null) => None,
            Some(Json::Str(s)) => Some(s.clone()),
            _ => return Err("witness step 'action' must be string or null".into()),
        };
        let state = match j.get("state") {
            Some(Json::Obj(o)) => o.clone(),
            _ => return Err("witness step 'state' must be object".into()),
        };
        Ok(WitnessStep { action, state })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct SafetyViolation {
    pub kind: String,
    pub name: Option<String>,
    pub message: Option<String>,
    pub trace: Vec<WitnessStep>,
}

impl SafetyViolation {
    fn to_json(&self) -> Json {
        Json::Obj(vec![
            ("kind".into(), js(&self.kind)),
            ("name".into(), self.name.as_deref().map(js).unwrap_or(Json::Null)),
            ("message".into(), self.message.as_deref().map(js).unwrap_or(Json::Null)),
            ("trace".into(), Json::Arr(self.trace.iter().map(|s| s.to_json()).collect())),
        ])
    }

    fn from_json(j: &Json) -> Result<Self, String> {
        let kind = req_str(j, "kind")?;
        let name = opt_str(j, "name")?;
        let message = opt_str(j, "message")?;
        let trace_arr = req_arr(j, "trace")?;
        let mut trace = Vec::with_capacity(trace_arr.len());
        for item in trace_arr {
            trace.push(WitnessStep::from_json(item)?);
        }
        Ok(SafetyViolation { kind, name, message, trace })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct SnapshotViolations {
    pub safety_ok: bool,
    pub safety_violation: Option<SafetyViolation>,
    pub deadlock_ok: bool,
    pub deadlock_witness: Option<Vec<WitnessStep>>,
    pub temporal_ok: bool,
    pub temporal_checked: bool,
    pub temporal_violation: Option<SafetyViolation>,
}

impl Default for SnapshotViolations {
    fn default() -> Self {
        SnapshotViolations {
            safety_ok: true,
            safety_violation: None,
            deadlock_ok: true,
            deadlock_witness: None,
            temporal_ok: true,
            temporal_checked: true,
            temporal_violation: None,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CanonicalSnapshot {
    pub spec: String,
    /// All variables declared in the spec (sorted alphabetically).
    pub vars: Vec<String>,
    /// Variables present in each `SnapshotState` row (sorted alphabetically).
    pub dumped_vars: Vec<String>,
    /// Deduplicated action names with recorded transition counts.
    pub actions: Vec<ActionCount>,
    /// Distinct dumped states.
    pub states: Vec<SnapshotState>,
    /// Concrete BFS nodes in discovery order (for exact shortest witness reconstruction).
    pub nodes: Vec<SnapshotNode>,
    /// Indices into `nodes` of initial states.
    pub inits: Vec<usize>,
    /// Deduplicated transitions `(from_node, to_state_idx, action_idx)` with minimum-depth `from_node`.
    pub edges: Vec<SnapshotEdge>,
    pub violations: SnapshotViolations,
    pub complete: bool,
    pub total_states: usize,
    pub expanded_states: usize,
    pub depth: u32,
    pub has_view: bool,
    pub has_symmetry: bool,
    pub has_constraints: bool,
    pub has_temporal_props: bool,
}

impl CanonicalSnapshot {
    pub fn to_json(&self) -> Json {
        let actions_json = Json::Arr(
            self.actions
                .iter()
                .map(|a| Json::Arr(vec![js(&a.name), ju64(a.count)]))
                .collect(),
        );
        let states_json = Json::Arr(
            self.states
                .iter()
                .map(|s| {
                    Json::Obj(vec![
                        ("k".into(), Json::Arr(s.keys.iter().map(|k| js(k)).collect())),
                        ("d".into(), Json::Arr(s.display.clone())),
                    ])
                })
                .collect(),
        );
        let nodes_json = Json::Arr(
            self.nodes
                .iter()
                .map(|n| {
                    Json::Arr(vec![
                        ju(n.state_idx),
                        Json::Int(n.parent.map(|p| p as i64).unwrap_or(-1)),
                        Json::Int(n.action_idx.map(|a| a as i64).unwrap_or(-1)),
                    ])
                })
                .collect(),
        );
        let inits_json = Json::Arr(self.inits.iter().map(|&i| ju(i)).collect());
        let edges_json = Json::Arr(
            self.edges
                .iter()
                .map(|e| Json::Arr(vec![ju(e.from_node), ju(e.to_state_idx), ju(e.action_idx)]))
                .collect(),
        );
        let violations_json = Json::Obj(vec![
            ("safetyOk".into(), Json::Bool(self.violations.safety_ok)),
            (
                "safetyViolation".into(),
                self.violations.safety_violation.as_ref().map(|v| v.to_json()).unwrap_or(Json::Null),
            ),
            ("deadlockOk".into(), Json::Bool(self.violations.deadlock_ok)),
            (
                "deadlockWitness".into(),
                self.violations
                    .deadlock_witness
                    .as_ref()
                    .map(|tr| Json::Arr(tr.iter().map(|s| s.to_json()).collect()))
                    .unwrap_or(Json::Null),
            ),
            ("temporalOk".into(), Json::Bool(self.violations.temporal_ok)),
            ("temporalChecked".into(), Json::Bool(self.violations.temporal_checked)),
            (
                "temporalViolation".into(),
                self.violations.temporal_violation.as_ref().map(|v| v.to_json()).unwrap_or(Json::Null),
            ),
        ]);

        Json::Obj(vec![
            ("schemaVersion".into(), Json::Int(1)),
            ("spec".into(), js(&self.spec)),
            ("vars".into(), Json::Arr(self.vars.iter().map(|v| js(v)).collect())),
            ("dumpedVars".into(), Json::Arr(self.dumped_vars.iter().map(|v| js(v)).collect())),
            ("actions".into(), actions_json),
            ("states".into(), states_json),
            ("nodes".into(), nodes_json),
            ("inits".into(), inits_json),
            ("edges".into(), edges_json),
            ("violations".into(), violations_json),
            ("complete".into(), Json::Bool(self.complete)),
            ("totalStates".into(), ju(self.total_states)),
            ("expandedStates".into(), ju(self.expanded_states)),
            ("depth".into(), ju(self.depth as usize)),
            ("hasView".into(), Json::Bool(self.has_view)),
            ("hasSymmetry".into(), Json::Bool(self.has_symmetry)),
            ("hasConstraints".into(), Json::Bool(self.has_constraints)),
            ("hasTemporalProps".into(), Json::Bool(self.has_temporal_props)),
        ])
    }

    pub fn from_json(j: &Json) -> Result<Self, String> {
        let spec = req_str(j, "spec")?;
        let vars = req_str_arr(j, "vars")?;
        let dumped_vars = req_str_arr(j, "dumpedVars")?;

        let actions_raw = req_arr(j, "actions")?;
        let mut actions = Vec::with_capacity(actions_raw.len());
        for a in actions_raw {
            let pair = match a {
                Json::Arr(p) if p.len() == 2 => p,
                _ => return Err("snapshot action entry must be [name, count]".into()),
            };
            let name = match &pair[0] {
                Json::Str(s) => s.clone(),
                _ => return Err("snapshot action name must be string".into()),
            };
            let count = match &pair[1] {
                Json::Int(n) if *n >= 0 => *n as u64,
                _ => return Err("snapshot action count must be non-negative int".into()),
            };
            actions.push(ActionCount { name, count });
        }

        let states_raw = req_arr(j, "states")?;
        let mut states = Vec::with_capacity(states_raw.len());
        for s in states_raw {
            let keys = req_str_arr(s, "k")?;
            let display = req_arr(s, "d")?.to_vec();
            if keys.len() != dumped_vars.len() || display.len() != dumped_vars.len() {
                return Err("snapshot state arity does not match dumpedVars".into());
            }
            states.push(SnapshotState { keys, display });
        }

        let nodes_raw = req_arr(j, "nodes")?;
        let mut nodes = Vec::with_capacity(nodes_raw.len());
        for n in nodes_raw {
            let tri = match n {
                Json::Arr(t) if t.len() == 3 => t,
                _ => return Err("snapshot node entry must be [stateIdx, parent, actionIdx]".into()),
            };
            let state_idx = as_usize(&tri[0], "node stateIdx")?;
            let parent = as_opt_usize(&tri[1], "node parent")?;
            let action_idx = as_opt_usize(&tri[2], "node actionIdx")?;
            nodes.push(SnapshotNode { state_idx, parent, action_idx });
        }

        let inits_raw = req_arr(j, "inits")?;
        let mut inits = Vec::with_capacity(inits_raw.len());
        for x in inits_raw {
            inits.push(as_usize(x, "init node index")?);
        }

        let edges_raw = req_arr(j, "edges")?;
        let mut edges = Vec::with_capacity(edges_raw.len());
        for e in edges_raw {
            let tri = match e {
                Json::Arr(t) if t.len() == 3 => t,
                _ => return Err("snapshot edge entry must be [fromNode, toStateIdx, actionIdx]".into()),
            };
            edges.push(SnapshotEdge {
                from_node: as_usize(&tri[0], "edge fromNode")?,
                to_state_idx: as_usize(&tri[1], "edge toStateIdx")?,
                action_idx: as_usize(&tri[2], "edge actionIdx")?,
            });
        }

        let vobj = j.get("violations").ok_or_else(|| "snapshot missing 'violations'".to_string())?;
        let safety_ok = req_bool(vobj, "safetyOk")?;
        let safety_violation = match vobj.get("safetyViolation") {
            None | Some(Json::Null) => None,
            Some(sv) => Some(SafetyViolation::from_json(sv)?),
        };
        let deadlock_ok = req_bool(vobj, "deadlockOk")?;
        let deadlock_witness = match vobj.get("deadlockWitness") {
            None | Some(Json::Null) => None,
            Some(Json::Arr(arr)) => {
                let mut tr = Vec::with_capacity(arr.len());
                for item in arr {
                    tr.push(WitnessStep::from_json(item)?);
                }
                Some(tr)
            }
            _ => return Err("snapshot 'deadlockWitness' must be array or null".into()),
        };

        let temporal_ok = opt_bool(vobj, "temporalOk").unwrap_or(true);
        let temporal_checked = opt_bool(vobj, "temporalChecked").unwrap_or(true);
        let temporal_violation = match vobj.get("temporalViolation") {
            None | Some(Json::Null) => None,
            Some(tv) => Some(SafetyViolation::from_json(tv)?),
        };

        let complete = req_bool(j, "complete")?;
        let total_states = req_usize(j, "totalStates")?;
        let expanded_states = req_usize(j, "expandedStates")?;
        let depth = req_usize(j, "depth")? as u32;
        let has_view = opt_bool(j, "hasView").unwrap_or(false);
        let has_symmetry = opt_bool(j, "hasSymmetry").unwrap_or(false);
        let has_constraints = opt_bool(j, "hasConstraints").unwrap_or(false);
        let has_temporal_props = opt_bool(j, "hasTemporalProps").unwrap_or(false);

        Ok(CanonicalSnapshot {
            spec,
            vars,
            dumped_vars,
            actions,
            states,
            nodes,
            inits,
            edges,
            violations: SnapshotViolations {
                safety_ok,
                safety_violation,
                deadlock_ok,
                deadlock_witness,
                temporal_ok,
                temporal_checked,
                temporal_violation,
            },
            complete,
            total_states,
            expanded_states,
            depth,
            has_view,
            has_symmetry,
            has_constraints,
            has_temporal_props,
        })
    }
}

fn req_str(j: &Json, key: &str) -> Result<String, String> {
    match j.get(key) {
        Some(Json::Str(s)) => Ok(s.clone()),
        _ => Err(format!("missing string field '{}'", key)),
    }
}

fn opt_str(j: &Json, key: &str) -> Result<Option<String>, String> {
    match j.get(key) {
        None | Some(Json::Null) => Ok(None),
        Some(Json::Str(s)) => Ok(Some(s.clone())),
        _ => Err(format!("field '{}' must be string or null", key)),
    }
}

fn req_bool(j: &Json, key: &str) -> Result<bool, String> {
    match j.get(key) {
        Some(Json::Bool(b)) => Ok(*b),
        _ => Err(format!("missing boolean field '{}'", key)),
    }
}

fn opt_bool(j: &Json, key: &str) -> Option<bool> {
    match j.get(key) {
        Some(Json::Bool(b)) => Some(*b),
        _ => None,
    }
}

fn req_arr<'a>(j: &'a Json, key: &str) -> Result<&'a [Json], String> {
    match j.get(key) {
        Some(Json::Arr(a)) => Ok(a),
        _ => Err(format!("missing array field '{}'", key)),
    }
}

fn req_str_arr(j: &Json, key: &str) -> Result<Vec<String>, String> {
    let arr = req_arr(j, key)?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        match item {
            Json::Str(s) => out.push(s.clone()),
            _ => return Err(format!("field '{}' must contain strings", key)),
        }
    }
    Ok(out)
}

fn req_usize(j: &Json, key: &str) -> Result<usize, String> {
    match j.get(key) {
        Some(Json::Int(n)) if *n >= 0 => Ok(*n as usize),
        _ => Err(format!("missing non-negative int field '{}'", key)),
    }
}

fn as_usize(j: &Json, label: &str) -> Result<usize, String> {
    match j {
        Json::Int(n) if *n >= 0 => Ok(*n as usize),
        _ => Err(format!("{} must be non-negative int", label)),
    }
}

fn as_opt_usize(j: &Json, label: &str) -> Result<Option<usize>, String> {
    match j {
        Json::Int(n) if *n < 0 => Ok(None),
        Json::Int(n) => Ok(Some(*n as usize)),
        _ => Err(format!("{} must be integer", label)),
    }
}

// ---------------------------------------------------------------------------------------------
// Subprocess canonical graph extraction (`--dump-canonical`)
// ---------------------------------------------------------------------------------------------

fn extract_state_row(st: &StateRef, var_indices: &[usize]) -> (String, SnapshotState) {
    let mut keys = Vec::with_capacity(var_indices.len());
    let mut display = Vec::with_capacity(var_indices.len());
    for &vi in var_indices {
        let v = st.get(vi);
        let (k, d) = canonical_value(&v);
        keys.push(k);
        display.push(d);
    }
    let joined = format!("[{}]", keys.join(","));
    (joined, SnapshotState { keys, display })
}

fn trace_steps_from_checker(
    trace: &[TraceStep],
    dumped_vars: &[String],
    var_indices: &[usize],
    action_names: &[String],
) -> Vec<WitnessStep> {
    let mut out = Vec::with_capacity(trace.len());
    for (i, step) in trace.iter().enumerate() {
        let action = if i == 0 {
            None
        } else {
            step.action.and_then(|ai| action_names.get(ai).cloned())
        };
        let mut fields = Vec::with_capacity(var_indices.len());
        for (vname, &vi) in dumped_vars.iter().zip(var_indices.iter()) {
            let v = step.state.get(vi);
            let (_, d) = canonical_value(&v);
            fields.push((vname.clone(), d));
        }
        out.push(WitnessStep { action, state: fields });
    }
    out
}

pub fn build_canonical_snapshot(model: &Model, opts: &DumpOptions) -> Result<CanonicalSnapshot, Box<Fail>> {
    // Map declared variable names -> model.vars index.
    let mut var_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (i, v) in model.vars.iter().enumerate() {
        var_to_idx.insert(name_str(v.name).to_string(), i);
    }
    let vars: Vec<String> = var_to_idx.keys().cloned().collect();

    // Determine dumped_vars (sorted, validated if -project was passed).
    let dumped_vars: Vec<String> = match &opts.project {
        Some(proj) => {
            let mut set: BTreeSet<String> = BTreeSet::new();
            for p in proj {
                if !var_to_idx.contains_key(p) {
                    return Err(Box::new(Fail::Check {
                        status: "error",
                        message: format!(
                            "Variable '{}' requested by -project is not declared in module {} (declared: {}).",
                            p,
                            model.root_name,
                            vars.join(", ")
                        ),
                    }));
                }
                set.insert(p.clone());
            }
            set.into_iter().collect()
        }
        None => vars.clone(),
    };
    let var_indices: Vec<usize> = dumped_vars.iter().map(|v| var_to_idx[v]).collect();

    // Build canonical action names and deduplicate actions with identical names.
    let raw_action_names: Vec<String> = model.actions.iter().map(canonical_action_name).collect();
    let mut dedup_actions: Vec<ActionCount> = vec![];
    let mut act_name_to_id: HashMap<String, usize> = HashMap::new();
    let mut model_act_to_dedup: Vec<usize> = Vec::with_capacity(model.actions.len());
    for nm in &raw_action_names {
        let id = match act_name_to_id.get(nm) {
            Some(&i) => i,
            None => {
                let i = dedup_actions.len();
                dedup_actions.push(ActionCount { name: nm.clone(), count: 0 });
                act_name_to_id.insert(nm.clone(), i);
                i
            }
        };
        model_act_to_dedup.push(id);
    }

    // Run bounded BFS with full graph recording and invariants deferred so full graph is captured.
    let has_temporal_props = !model.live_props.is_empty();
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
    ck.skip_invariants();
    let mut prepared_live: Option<PreparedLiveness> = if has_temporal_props {
        match PreparedLiveness::new(model, &ck) {
            Ok(p) => p,
            Err(r) => {
                return Err(Box::new(Fail::Check {
                    status: r.status,
                    message: r.message.unwrap_or_else(|| "Temporal property preparation failed.".into()),
                }));
            }
        }
    } else {
        None
    };
    let temporal_reads_level = has_temporal_props
        && model
            .live_props
            .iter()
            .chain(model.fairness.iter())
            .any(|p| crate::compile::reads_level(p.e, &p.ctx));
    if prepared_live.is_some() {
        ck.live_levels = model.symmetry.is_none() && temporal_reads_level;
    }
    if model.view.is_some() || model.symmetry.is_some() || has_temporal_props || ck.live_levels {
        ck.keep_real_steps();
    }

    let mut no_ev = NoEvents;
    let check_res = ck.run(&mut no_ev);

    let mut violations = SnapshotViolations::default();
    let mut stopped_on_property = false;

    match check_res.status {
        "ok" => {}
        "action-property" | "implied-init" => {
            stopped_on_property = true;
            violations.safety_ok = false;
            let trace = check_res
                .trace
                .as_deref()
                .map(|tr| trace_steps_from_checker(tr, &dumped_vars, &var_indices, &raw_action_names))
                .unwrap_or_default();
            violations.safety_violation = Some(SafetyViolation {
                kind: check_res.status.to_string(),
                name: check_res.name.clone(),
                message: check_res.message.clone(),
                trace,
            });
        }
        "assumption" => {
            return Err(Box::new(Fail::Check {
                status: "assumption",
                message: check_res.message.unwrap_or_else(|| "ASSUMPTION violated.".into()),
            }));
        }
        other => {
            return Err(Box::new(Fail::Check {
                status: other,
                message: check_res
                    .message
                    .unwrap_or_else(|| format!("Model check stopped with status {}", other)),
            }));
        }
    }

    let total_states = ck.states.len();
    let expanded_states = ck.head;
    let complete = !stopped_on_property && !ck.truncated();
    let has_constraints = !model.constraints.is_empty() || !model.action_constraints.is_empty();

    // Check invariants in BFS order so the first violation has a shortest witness.
    // Under CONSTRAINT / ACTION_CONSTRAINT, match checker.rs:2351-2375 and 3435-3469 by also
    // checking invariants on generated initial/successor states pruned by constraints.
    if violations.safety_ok && !model.invariants.is_empty() {
        if !has_constraints {
            for sid in 0..total_states {
                ck.set_level(ck.level_of(sid));
                let st = ck.state_at(sid);
                if let Some((ii, res)) = ck.check_invariants(&st) {
                    let inv_name = model.invariants[ii].name.clone();
                    let kind = if ck.parent[sid] == NO_PARENT {
                        "invariant-init"
                    } else {
                        "invariant"
                    };
                    let message = match res {
                        Ok(_) => None,
                        Err(e) => Some(format!(
                            "Evaluating invariant {} failed: {}",
                            inv_name,
                            ck.describe_err(&e, false)
                        )),
                    };
                    let tr = ck.trace_to(sid);
                    violations.safety_ok = false;
                    violations.safety_violation = Some(SafetyViolation {
                        kind: kind.to_string(),
                        name: Some(inv_name),
                        message,
                        trace: trace_steps_from_checker(&tr, &dumped_vars, &var_indices, &raw_action_names),
                    });
                    break;
                }
            }
        } else {
            let mut checked_in_model = vec![false; total_states];
            ck.set_level(1);
            let raw_inits = ck.enumerate_init()?;
            for st in &raw_inits {
                ck.set_level(1);
                let mut in_model = true;
                for c in &model.constraints {
                    if !ck.eval_pred(c, st, None)? {
                        in_model = false;
                        break;
                    }
                }
                let mut should_check = true;
                let mut sid_opt: Option<usize> = None;
                if in_model {
                    if let Ok(Some(id)) = ck.state_id_of(st) {
                        let id_u = id as usize;
                        if id_u < total_states {
                            sid_opt = Some(id_u);
                            if checked_in_model[id_u] {
                                should_check = false;
                            } else {
                                checked_in_model[id_u] = true;
                            }
                        }
                    }
                }
                if should_check {
                    if let Some((ii, res)) = ck.check_invariants(st) {
                        let inv_name = model.invariants[ii].name.clone();
                        let message = match res {
                            Ok(_) => None,
                            Err(e) => Some(format!(
                                "Evaluating invariant {} failed: {}",
                                inv_name,
                                ck.describe_err(&e, false)
                            )),
                        };
                        let tr = match sid_opt {
                            Some(sid) => ck.trace_to(sid),
                            None => vec![TraceStep { state: st.clone(), action: None, id: -1 }],
                        };
                        violations.safety_ok = false;
                        violations.safety_violation = Some(SafetyViolation {
                            kind: "invariant-init".to_string(),
                            name: Some(inv_name),
                            message,
                            trace: trace_steps_from_checker(&tr, &dumped_vars, &var_indices, &raw_action_names),
                        });
                        break;
                    }
                }
            }
            if violations.safety_ok {
                let mut succs_buf = vec![];
                let mut acts_buf = vec![];
                'bfs_inv: for sid in 0..expanded_states {
                    let lvl = ck.level_of(sid);
                    ck.set_level(lvl);
                    let s = ck.state_at(sid);
                    succs_buf.clear();
                    acts_buf.clear();
                    ck.successors(&s, &mut succs_buf, &mut acts_buf)?;
                    for (t, ai) in succs_buf.iter().zip(acts_buf.iter()) {
                        let mut in_model = true;
                        ck.set_level(lvl + 1);
                        for c in &model.constraints {
                            if !ck.eval_pred(c, t, None)? {
                                in_model = false;
                                break;
                            }
                        }
                        if in_model {
                            ck.set_level(lvl);
                            for c in &model.action_constraints {
                                if !ck.eval_pred(c, &s, Some(t))? {
                                    in_model = false;
                                    break;
                                }
                            }
                        }
                        ck.set_level(lvl + 1);
                        let mut should_check = true;
                        if in_model {
                            if let Ok(Some(id)) = ck.state_id_of(t) {
                                let id_u = id as usize;
                                if id_u < total_states {
                                    if checked_in_model[id_u] {
                                        should_check = false;
                                    } else {
                                        checked_in_model[id_u] = true;
                                    }
                                }
                            }
                        }
                        if should_check {
                            if let Some((ii, res)) = ck.check_invariants(t) {
                                let inv_name = model.invariants[ii].name.clone();
                                let message = match res {
                                    Ok(_) => None,
                                    Err(e) => Some(format!(
                                        "Evaluating invariant {} failed: {}",
                                        inv_name,
                                        ck.describe_err(&e, false)
                                    )),
                                };
                                let mut tr = ck.trace_to(sid);
                                tr.push(TraceStep {
                                    state: t.clone(),
                                    action: Some(*ai as usize),
                                    id: -1,
                                });
                                violations.safety_ok = false;
                                violations.safety_violation = Some(SafetyViolation {
                                    kind: "invariant".to_string(),
                                    name: Some(inv_name),
                                    message,
                                    trace: trace_steps_from_checker(
                                        &tr,
                                        &dumped_vars,
                                        &var_indices,
                                        &raw_action_names,
                                    ),
                                });
                                break 'bfs_inv;
                            }
                        }
                    }
                }
            }
        }
    }

    // Check temporal properties (PROPERTY) when present and graph exploration completed.
    if has_temporal_props {
        if complete {
            if let Some(mut plive) = prepared_live.take() {
                if plive.branches > 0 {
                    let live_res = plive.check_upto(model, &ck, total_states);
                    model.ev.trace_at.take();
                    match live_res {
                        Ok(None) => {
                            violations.temporal_ok = true;
                            violations.temporal_checked = true;
                        }
                        Ok(Some(r)) => {
                            violations.temporal_ok = false;
                            violations.temporal_checked = true;
                            let trace = r
                                .trace
                                .as_deref()
                                .map(|tr| trace_steps_from_checker(tr, &dumped_vars, &var_indices, &raw_action_names))
                                .unwrap_or_default();
                            violations.temporal_violation = Some(SafetyViolation {
                                kind: r.status.to_string(),
                                name: r.name.clone(),
                                message: r.message.clone(),
                                trace,
                            });
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
        } else {
            violations.temporal_checked = false;
        }
    }

    // Check deadlock in BFS order across expanded states (respecting CHECK_DEADLOCK FALSE).
    if model.check_deadlock {
        let mut succs_buf = vec![];
        let mut acts_buf = vec![];
        for sid in 0..expanded_states {
            if !ck.steps.to(sid).is_empty() {
                continue;
            }
            let is_deadlock = if !has_constraints {
                true
            } else {
                succs_buf.clear();
                acts_buf.clear();
                let st = ck.state_at(sid);
                match ck.successors(&st, &mut succs_buf, &mut acts_buf) {
                    Ok(()) => succs_buf.is_empty(),
                    Err(_) => false,
                }
            };
            if is_deadlock {
                let tr = ck.trace_to(sid);
                violations.deadlock_ok = false;
                violations.deadlock_witness = Some(trace_steps_from_checker(
                    &tr,
                    &dumped_vars,
                    &var_indices,
                    &raw_action_names,
                ));
                break;
            }
        }
    }

    // Intern dumped states and build concrete BFS node list.
    let mut state_map: HashMap<String, usize> = HashMap::new();
    let mut states: Vec<SnapshotState> = vec![];
    let mut intern_state = |st: &StateRef| -> usize {
        let (joined, row) = extract_state_row(st, &var_indices);
        if let Some(&idx) = state_map.get(&joined) {
            return idx;
        }
        let idx = states.len();
        state_map.insert(joined, idx);
        states.push(row);
        idx
    };

    let mut nodes: Vec<SnapshotNode> = Vec::with_capacity(total_states);
    for sid in 0..total_states {
        let st = ck.state_at(sid);
        let state_idx = intern_state(&st);
        let parent = if ck.parent[sid] == NO_PARENT {
            None
        } else {
            Some(ck.parent[sid] as usize)
        };
        let action_idx = if ck.act[sid] < 0 {
            None
        } else {
            Some(model_act_to_dedup[ck.act[sid] as usize])
        };
        nodes.push(SnapshotNode { state_idx, parent, action_idx });
    }

    let inits: Vec<usize> = ck.inits.iter().map(|&i| i as usize).collect();

    // Collect deduplicated edges in BFS order (preserving minimum-depth from_node per edge)
    // and tally per-action transition counts.
    let mut seen_edges: HashSet<(usize, usize, usize)> = HashSet::new();
    let mut edges: Vec<SnapshotEdge> = vec![];
    for u in 0..expanded_states {
        let range = ck.steps.of(u);
        let tos = ck.steps.to(u);
        let acts = ck.steps.act(u);
        let u_state_idx = nodes[u].state_idx;
        for (k, (&v, &ai)) in tos.iter().zip(acts.iter()).enumerate() {
            let act_idx = model_act_to_dedup[ai as usize];
            dedup_actions[act_idx].count += 1;
            let to_state_idx = match ck.real_step(range.start + k) {
                Some(real_st) => intern_state(&real_st),
                None => nodes[v as usize].state_idx,
            };
            if seen_edges.insert((u_state_idx, to_state_idx, act_idx)) {
                edges.push(SnapshotEdge {
                    from_node: u,
                    to_state_idx,
                    action_idx: act_idx,
                });
            }
        }
    }

    Ok(CanonicalSnapshot {
        spec: model.root_name.clone(),
        vars,
        dumped_vars,
        actions: dedup_actions,
        states,
        nodes,
        inits,
        edges,
        violations,
        complete,
        total_states,
        expanded_states,
        depth: ck.depth,
        has_view: model.view.is_some(),
        has_symmetry: model.symmetry.is_some(),
        has_constraints,
        has_temporal_props,
    })
}

// ---------------------------------------------------------------------------------------------
// Pure semantic diff engine (wasm32-compatible)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct GraphStats {
    pub complete: bool,
    pub states: usize,
    pub projected_states: usize,
    pub expanded: usize,
    pub initial_states: usize,
    pub transitions: usize,
    pub depth: u32,
}

#[derive(Clone, Debug)]
pub struct StateWitness {
    pub state: Vec<(String, Json)>,
    pub depth: usize,
    pub trace: Vec<WitnessStep>,
}

#[derive(Clone, Debug)]
pub struct InitViolationWitness {
    pub state: Vec<(String, Json)>,
    pub trace: Vec<WitnessStep>,
}

#[derive(Clone, Debug)]
pub struct RefinementViolationWitness {
    pub action: String,
    pub from: Vec<(String, Json)>,
    pub to: Vec<(String, Json)>,
    pub depth: usize,
    pub trace: Vec<WitnessStep>,
}

#[derive(Clone, Debug)]
pub struct DiffReport {
    pub old_spec: String,
    pub new_spec: String,
    pub old_graph: GraphStats,
    pub new_graph: GraphStats,

    // Variable schema diff
    pub added_vars: Vec<String>,
    pub removed_vars: Vec<String>,
    pub shared_vars: Vec<String>,
    pub projected_vars: Vec<String>,

    // Projected reachable state diff
    pub old_reachable_count: usize,
    pub new_reachable_count: usize,
    pub shared_reachable_count: usize,
    pub newly_reachable_count: usize,
    pub newly_reachable_witnesses: Vec<StateWitness>,
    pub lost_states_count: usize,
    pub lost_states_witnesses: Vec<StateWitness>,

    // Refinement check (New refines Old modulo stuttering)
    pub refines_old: bool,
    pub refinement_status: &'static str,
    pub refinement_product_states: usize,
    pub refinement_truncated: bool,
    pub init_violations_count: usize,
    pub init_violations_witnesses: Vec<InitViolationWitness>,
    pub refinement_violations_count: usize,
    pub refinement_violations_witnesses: Vec<RefinementViolationWitness>,

    // Action diff
    pub added_actions: Vec<String>,
    pub removed_actions: Vec<String>,
    pub newly_dead_actions: Vec<String>,
    pub newly_live_actions: Vec<String>,
    pub old_reachable_actions: Vec<String>,
    pub old_dead_actions: Vec<String>,
    pub new_reachable_actions: Vec<String>,
    pub new_dead_actions: Vec<String>,

    // Safety, deadlock, and temporal diff
    pub old_safety_ok: bool,
    pub new_safety_ok: bool,
    pub safety_regression: bool,
    pub safety_fixed: bool,
    pub old_deadlock_ok: bool,
    pub new_deadlock_ok: bool,
    pub deadlock_regression: bool,
    pub deadlock_fixed: bool,
    pub old_temporal_ok: bool,
    pub new_temporal_ok: bool,
    pub temporal_regression: bool,
    pub temporal_fixed: bool,
    pub old_violation: Option<SafetyViolation>,
    pub new_violation: Option<SafetyViolation>,
    pub old_deadlock_witness: Option<Vec<WitnessStep>>,
    pub new_deadlock_witness: Option<Vec<WitnessStep>>,
    pub old_temporal_violation: Option<SafetyViolation>,
    pub new_temporal_violation: Option<SafetyViolation>,

    // Caveats
    pub incomplete_graph: bool,
    pub old_complete: bool,
    pub new_complete: bool,
    pub temporal_checked: bool,
    pub projected: bool,
    pub empty_projection: bool,
    pub view_or_symmetry: bool,
    pub constraints: bool,
    pub notes: Vec<String>,
}

impl DiffReport {
    pub fn has_regression(&self) -> bool {
        self.safety_regression
            || self.deadlock_regression
            || self.temporal_regression
            || !self.refines_old
    }

    pub fn to_json(&self) -> String {
        let graph_json = |g: &GraphStats| {
            Json::Obj(vec![
                ("complete".into(), Json::Bool(g.complete)),
                ("states".into(), ju(g.states)),
                ("projectedStates".into(), ju(g.projected_states)),
                ("expanded".into(), ju(g.expanded)),
                ("initialStates".into(), ju(g.initial_states)),
                ("transitions".into(), ju(g.transitions)),
                ("depth".into(), ju(g.depth as usize)),
            ])
        };
        let state_wits_json = |ws: &[StateWitness]| {
            Json::Arr(
                ws.iter()
                    .map(|w| {
                        Json::Obj(vec![
                            ("state".into(), Json::Obj(w.state.clone())),
                            ("depth".into(), ju(w.depth)),
                            ("trace".into(), Json::Arr(w.trace.iter().map(|s| s.to_json()).collect())),
                        ])
                    })
                    .collect(),
            )
        };
        let init_wits_json = Json::Arr(
            self.init_violations_witnesses
                .iter()
                .map(|w| {
                    Json::Obj(vec![
                        ("state".into(), Json::Obj(w.state.clone())),
                        ("trace".into(), Json::Arr(w.trace.iter().map(|s| s.to_json()).collect())),
                    ])
                })
                .collect(),
        );
        let ref_wits_json = Json::Arr(
            self.refinement_violations_witnesses
                .iter()
                .map(|w| {
                    Json::Obj(vec![
                        ("action".into(), js(&w.action)),
                        ("from".into(), Json::Obj(w.from.clone())),
                        ("to".into(), Json::Obj(w.to.clone())),
                        ("depth".into(), ju(w.depth)),
                        ("trace".into(), Json::Arr(w.trace.iter().map(|s| s.to_json()).collect())),
                    ])
                })
                .collect(),
        );
        let str_arr = |xs: &[String]| Json::Arr(xs.iter().map(|s| js(s)).collect());

        Json::Obj(vec![
            ("schemaVersion".into(), Json::Int(1)),
            ("oldSpec".into(), js(&self.old_spec)),
            ("newSpec".into(), js(&self.new_spec)),
            ("oldGraph".into(), graph_json(&self.old_graph)),
            ("newGraph".into(), graph_json(&self.new_graph)),
            (
                "variables".into(),
                Json::Obj(vec![
                    ("addedVars".into(), str_arr(&self.added_vars)),
                    ("removedVars".into(), str_arr(&self.removed_vars)),
                    ("sharedVars".into(), str_arr(&self.shared_vars)),
                    ("projectedVars".into(), str_arr(&self.projected_vars)),
                ]),
            ),
            (
                "states".into(),
                Json::Obj(vec![
                    ("oldReachableCount".into(), ju(self.old_reachable_count)),
                    ("newReachableCount".into(), ju(self.new_reachable_count)),
                    ("sharedReachableCount".into(), ju(self.shared_reachable_count)),
                    (
                        "newlyReachableStates".into(),
                        Json::Obj(vec![
                            ("count".into(), ju(self.newly_reachable_count)),
                            ("witnesses".into(), state_wits_json(&self.newly_reachable_witnesses)),
                        ]),
                    ),
                    (
                        "lostStates".into(),
                        Json::Obj(vec![
                            ("count".into(), ju(self.lost_states_count)),
                            ("witnesses".into(), state_wits_json(&self.lost_states_witnesses)),
                        ]),
                    ),
                ]),
            ),
            (
                "refinement".into(),
                Json::Obj(vec![
                    ("refinesOld".into(), Json::Bool(self.refines_old)),
                    ("status".into(), js(self.refinement_status)),
                    ("productStates".into(), ju(self.refinement_product_states)),
                    ("truncated".into(), Json::Bool(self.refinement_truncated)),
                    (
                        "initViolations".into(),
                        Json::Obj(vec![
                            ("count".into(), ju(self.init_violations_count)),
                            ("witnesses".into(), init_wits_json),
                        ]),
                    ),
                    (
                        "refinementViolations".into(),
                        Json::Obj(vec![
                            ("count".into(), ju(self.refinement_violations_count)),
                            ("witnesses".into(), ref_wits_json),
                        ]),
                    ),
                ]),
            ),
            (
                "actions".into(),
                Json::Obj(vec![
                    ("addedActions".into(), str_arr(&self.added_actions)),
                    ("removedActions".into(), str_arr(&self.removed_actions)),
                    ("newlyDeadActions".into(), str_arr(&self.newly_dead_actions)),
                    ("newlyLiveActions".into(), str_arr(&self.newly_live_actions)),
                    ("oldReachableActions".into(), str_arr(&self.old_reachable_actions)),
                    ("oldDeadActions".into(), str_arr(&self.old_dead_actions)),
                    ("newReachableActions".into(), str_arr(&self.new_reachable_actions)),
                    ("newDeadActions".into(), str_arr(&self.new_dead_actions)),
                ]),
            ),
            (
                "safety".into(),
                Json::Obj(vec![
                    ("oldSafetyOk".into(), Json::Bool(self.old_safety_ok)),
                    ("newSafetyOk".into(), Json::Bool(self.new_safety_ok)),
                    ("safetyRegression".into(), Json::Bool(self.safety_regression)),
                    ("safetyFixed".into(), Json::Bool(self.safety_fixed)),
                    ("oldDeadlockOk".into(), Json::Bool(self.old_deadlock_ok)),
                    ("newDeadlockOk".into(), Json::Bool(self.new_deadlock_ok)),
                    ("deadlockRegression".into(), Json::Bool(self.deadlock_regression)),
                    ("deadlockFixed".into(), Json::Bool(self.deadlock_fixed)),
                    ("oldTemporalOk".into(), Json::Bool(self.old_temporal_ok)),
                    ("newTemporalOk".into(), Json::Bool(self.new_temporal_ok)),
                    ("temporalRegression".into(), Json::Bool(self.temporal_regression)),
                    ("temporalFixed".into(), Json::Bool(self.temporal_fixed)),
                    (
                        "oldViolation".into(),
                        self.old_violation.as_ref().map(|v| v.to_json()).unwrap_or(Json::Null),
                    ),
                    (
                        "newViolation".into(),
                        self.new_violation.as_ref().map(|v| v.to_json()).unwrap_or(Json::Null),
                    ),
                    (
                        "oldDeadlockWitness".into(),
                        self.old_deadlock_witness
                            .as_ref()
                            .map(|tr| Json::Obj(vec![("trace".into(), Json::Arr(tr.iter().map(|s| s.to_json()).collect()))]))
                            .unwrap_or(Json::Null),
                    ),
                    (
                        "newDeadlockWitness".into(),
                        self.new_deadlock_witness
                            .as_ref()
                            .map(|tr| Json::Obj(vec![("trace".into(), Json::Arr(tr.iter().map(|s| s.to_json()).collect()))]))
                            .unwrap_or(Json::Null),
                    ),
                    (
                        "oldTemporalViolation".into(),
                        self.old_temporal_violation.as_ref().map(|v| v.to_json()).unwrap_or(Json::Null),
                    ),
                    (
                        "newTemporalViolation".into(),
                        self.new_temporal_violation.as_ref().map(|v| v.to_json()).unwrap_or(Json::Null),
                    ),
                ]),
            ),
            (
                "caveats".into(),
                Json::Obj(vec![
                    ("incompleteGraph".into(), Json::Bool(self.incomplete_graph)),
                    ("oldComplete".into(), Json::Bool(self.old_complete)),
                    ("newComplete".into(), Json::Bool(self.new_complete)),
                    ("refinementTruncated".into(), Json::Bool(self.refinement_truncated)),
                    ("temporalChecked".into(), Json::Bool(self.temporal_checked)),
                    ("projected".into(), Json::Bool(self.projected)),
                    ("emptyProjection".into(), Json::Bool(self.empty_projection)),
                    ("viewOrSymmetry".into(), Json::Bool(self.view_or_symmetry)),
                    ("constraints".into(), Json::Bool(self.constraints)),
                    ("notes".into(), str_arr(&self.notes)),
                ]),
            ),
        ])
        .text()
    }

    pub fn to_text(&self) -> String {
        let mut o = String::new();
        o += &format!("Semantic diff: {} -> {}\n", self.old_spec, self.new_spec);
        o += &format!(
            "  Old graph: {} states ({} projected), {} transitions, depth {}{}\n",
            self.old_graph.states,
            self.old_graph.projected_states,
            self.old_graph.transitions,
            self.old_graph.depth,
            if self.old_graph.complete { "" } else { " [INCOMPLETE]" }
        );
        o += &format!(
            "  New graph: {} states ({} projected), {} transitions, depth {}{}\n",
            self.new_graph.states,
            self.new_graph.projected_states,
            self.new_graph.transitions,
            self.new_graph.depth,
            if self.new_graph.complete { "" } else { " [INCOMPLETE]" }
        );

        o += &format!(
            "\nVariables: projected=[{}]",
            self.projected_vars.join(", ")
        );
        if !self.added_vars.is_empty() {
            o += &format!(", added=[{}]", self.added_vars.join(", "));
        }
        if !self.removed_vars.is_empty() {
            o += &format!(", removed=[{}]", self.removed_vars.join(", "));
        }
        o.push('\n');

        o += &format!(
            "\nReachable states (projected): old={}, new={}, shared={}, +{} newly reachable, -{} lost\n",
            self.old_reachable_count,
            self.new_reachable_count,
            self.shared_reachable_count,
            self.newly_reachable_count,
            self.lost_states_count
        );
        if !self.newly_reachable_witnesses.is_empty() {
            o += "  Newly reachable state witnesses:\n";
            for (idx, w) in self.newly_reachable_witnesses.iter().enumerate() {
                o += &format!(
                    "    #{}: {} (depth {}, path: {})\n",
                    idx + 1,
                    Json::Obj(w.state.clone()).text(),
                    w.depth,
                    format_trace_actions(&w.trace)
                );
            }
        }
        if !self.lost_states_witnesses.is_empty() {
            o += "  Lost state witnesses:\n";
            for (idx, w) in self.lost_states_witnesses.iter().enumerate() {
                o += &format!(
                    "    #{}: {} (depth {}, path: {})\n",
                    idx + 1,
                    Json::Obj(w.state.clone()).text(),
                    w.depth,
                    format_trace_actions(&w.trace)
                );
            }
        }

        o += &format!(
            "\nRefinement (New refines Old modulo stuttering): {} ({} init violations, {} step violations)\n",
            match self.refinement_status {
                "holds" => "YES",
                "unknown" => "UNKNOWN",
                _ => "NO",
            },
            self.init_violations_count,
            self.refinement_violations_count
        );
        for (idx, w) in self.init_violations_witnesses.iter().enumerate() {
            o += &format!("  Init violation #{}: {}\n", idx + 1, Json::Obj(w.state.clone()).text());
        }
        for (idx, w) in self.refinement_violations_witnesses.iter().enumerate() {
            o += &format!(
                "  Step violation #{}: {} : {} -> {} (depth {}, path: {})\n",
                idx + 1,
                w.action,
                Json::Obj(w.from.clone()).text(),
                Json::Obj(w.to.clone()).text(),
                w.depth,
                format_trace_actions(&w.trace)
            );
        }

        o += "\nActions:\n";
        if !self.added_actions.is_empty() {
            o += &format!("  Added: {}\n", self.added_actions.join(", "));
        }
        if !self.removed_actions.is_empty() {
            o += &format!("  Removed: {}\n", self.removed_actions.join(", "));
        }
        if !self.newly_dead_actions.is_empty() {
            o += &format!("  Newly dead: {}\n", self.newly_dead_actions.join(", "));
        }
        if !self.newly_live_actions.is_empty() {
            o += &format!("  Newly live: {}\n", self.newly_live_actions.join(", "));
        }
        if self.added_actions.is_empty()
            && self.removed_actions.is_empty()
            && self.newly_dead_actions.is_empty()
            && self.newly_live_actions.is_empty()
        {
            o += "  No action schema or liveness changes.\n";
        }

        o += &format!(
            "\nSafety & Deadlock: safety {} -> {}{}, deadlock {} -> {}{}\n",
            if self.old_safety_ok { "OK" } else { "VIOLATED" },
            if self.new_safety_ok { "OK" } else { "VIOLATED" },
            if self.safety_regression {
                " [REGRESSION]"
            } else if self.safety_fixed {
                " [FIXED]"
            } else {
                ""
            },
            if self.old_deadlock_ok { "OK" } else { "DEADLOCK" },
            if self.new_deadlock_ok { "OK" } else { "DEADLOCK" },
            if self.deadlock_regression {
                " [REGRESSION]"
            } else if self.deadlock_fixed {
                " [FIXED]"
            } else {
                ""
            }
        );
        if let Some(v) = &self.new_violation {
            o += &format!(
                "  New safety violation: {} {} ({} steps)\n",
                v.kind,
                v.name.as_deref().unwrap_or(""),
                v.trace.len()
            );
        }
        if !self.old_temporal_ok || !self.new_temporal_ok || !self.temporal_checked {
            o += &format!(
                "  Temporal: {} -> {}{}{}\n",
                if self.old_temporal_ok { "OK" } else { "VIOLATED" },
                if self.new_temporal_ok { "OK" } else { "VIOLATED" },
                if self.temporal_regression {
                    " [REGRESSION]"
                } else if self.temporal_fixed {
                    " [FIXED]"
                } else {
                    ""
                },
                if self.temporal_checked { "" } else { " [INCOMPLETE]" }
            );
        }

        if !self.notes.is_empty() {
            o += "\nCaveats:\n";
            for n in &self.notes {
                o += &format!("  - {}\n", n);
            }
        }

        o
    }
}

fn format_trace_actions(trace: &[WitnessStep]) -> String {
    if trace.len() <= 1 {
        return "<init>".into();
    }
    let acts: Vec<&str> = trace
        .iter()
        .skip(1)
        .map(|s| s.action.as_deref().unwrap_or("?"))
        .collect();
    acts.join(" -> ")
}

struct ProjectedView {
    /// For each `SnapshotState` index `si`, its projected canonical key and display fields.
    state_proj_key: Vec<String>,
    state_proj_display: Vec<Vec<(String, Json)>>,
    /// Distinct projected keys -> earliest (minimum BFS depth) concrete node index.
    key_to_first_node: HashMap<String, usize>,
    /// Distinct projected keys -> display fields.
    key_to_display: HashMap<String, Vec<(String, Json)>>,
    /// Distinct projected initial state keys -> earliest init node index.
    init_keys: HashMap<String, usize>,
}

fn project_snapshot(snap: &CanonicalSnapshot, projected_vars: &[String]) -> Result<ProjectedView, String> {
    let mut col_idx: Vec<usize> = Vec::with_capacity(projected_vars.len());
    for pv in projected_vars {
        match snap.dumped_vars.iter().position(|v| v == pv) {
            Some(i) => col_idx.push(i),
            None => {
                return Err(format!(
                    "Projected variable '{}' is missing from snapshot of '{}'",
                    pv, snap.spec
                ));
            }
        }
    }

    let mut state_proj_key = Vec::with_capacity(snap.states.len());
    let mut state_proj_display = Vec::with_capacity(snap.states.len());
    for s in &snap.states {
        let mut ks = Vec::with_capacity(col_idx.len());
        let mut disp = Vec::with_capacity(col_idx.len());
        for (pv, &ci) in projected_vars.iter().zip(col_idx.iter()) {
            ks.push(s.keys[ci].as_str());
            disp.push((pv.clone(), s.display[ci].clone()));
        }
        state_proj_key.push(format!("[{}]", ks.join(",")));
        state_proj_display.push(disp);
    }

    let mut key_to_first_node: HashMap<String, usize> = HashMap::new();
    let mut key_to_display: HashMap<String, Vec<(String, Json)>> = HashMap::new();
    for (nid, node) in snap.nodes.iter().enumerate() {
        let k = &state_proj_key[node.state_idx];
        if !key_to_first_node.contains_key(k) {
            key_to_first_node.insert(k.clone(), nid);
            key_to_display.insert(k.clone(), state_proj_display[node.state_idx].clone());
        }
    }

    let mut init_keys: HashMap<String, usize> = HashMap::new();
    for &nid in &snap.inits {
        if let Some(node) = snap.nodes.get(nid) {
            let k = &state_proj_key[node.state_idx];
            init_keys.entry(k.clone()).or_insert(nid);
        }
    }

    Ok(ProjectedView {
        state_proj_key,
        state_proj_display,
        key_to_first_node,
        key_to_display,
        init_keys,
    })
}

fn reconstruct_node_trace(
    snap: &CanonicalSnapshot,
    proj: &ProjectedView,
    target_node: usize,
) -> Vec<WitnessStep> {
    let mut chain: Vec<usize> = vec![];
    let mut cur = Some(target_node);
    // Guard against corrupted snapshots with parent cycles.
    let mut guard = 0usize;
    while let Some(nid) = cur {
        chain.push(nid);
        guard += 1;
        if guard > snap.nodes.len() {
            break;
        }
        cur = snap.nodes.get(nid).and_then(|n| n.parent);
    }
    chain.reverse();

    let mut out = Vec::with_capacity(chain.len());
    for (pos, &nid) in chain.iter().enumerate() {
        let node = &snap.nodes[nid];
        let action = if pos == 0 {
            None
        } else {
            node.action_idx
                .and_then(|ai| snap.actions.get(ai))
                .map(|a| a.name.clone())
        };
        let state = proj.state_proj_display[node.state_idx].clone();
        out.push(WitnessStep { action, state });
    }
    out
}

fn compute_node_depths(snap: &CanonicalSnapshot) -> Vec<usize> {
    let n = snap.nodes.len();
    let mut depths = vec![0usize; n];
    let mut stack: Vec<usize> = vec![];
    for start in 0..n {
        if depths[start] != 0 {
            continue;
        }
        stack.clear();
        let mut cur = Some(start);
        let mut base_depth = 0usize;
        while let Some(nid) = cur {
            if nid >= n {
                break;
            }
            if depths[nid] != 0 {
                base_depth = depths[nid];
                break;
            }
            depths[nid] = usize::MAX;
            stack.push(nid);
            cur = snap.nodes[nid].parent;
        }
        if base_depth == usize::MAX {
            base_depth = 0;
        }
        let mut d = base_depth;
        for &nid in stack.iter().rev() {
            d = (d + 1).min(n);
            depths[nid] = d;
        }
    }
    depths
}

struct ProdNode {
    new_state: usize,
    old_set: Rc<Vec<usize>>,
    parent: Option<usize>,
    action_idx: Option<usize>,
    depth: usize,
}

fn reconstruct_prod_trace(
    new: &CanonicalSnapshot,
    new_proj: &ProjectedView,
    prod_nodes: &[ProdNode],
    target_pid: usize,
) -> Vec<WitnessStep> {
    let mut chain: Vec<usize> = vec![];
    let mut cur = Some(target_pid);
    let mut guard = 0usize;
    while let Some(pid) = cur {
        chain.push(pid);
        guard += 1;
        if guard > prod_nodes.len() {
            break;
        }
        cur = prod_nodes.get(pid).and_then(|n| n.parent);
    }
    chain.reverse();

    let mut out = Vec::with_capacity(chain.len());
    for (pos, &pid) in chain.iter().enumerate() {
        let pnode = &prod_nodes[pid];
        let action = if pos == 0 {
            None
        } else {
            pnode
                .action_idx
                .and_then(|ai| new.actions.get(ai))
                .map(|a| a.name.clone())
        };
        let state = new_proj.state_proj_display[pnode.new_state].clone();
        out.push(WitnessStep { action, state });
    }
    out
}

fn stutter_close_old(
    seeds: &[usize],
    old_stutter_adj: &[Vec<usize>],
    stamp: &mut [u32],
    cur_stamp: &mut u32,
) -> Vec<usize> {
    *cur_stamp = cur_stamp.wrapping_add(1);
    if *cur_stamp == 0 {
        stamp.fill(0);
        *cur_stamp = 1;
    }
    let st = *cur_stamp;
    let mut q: VecDeque<usize> = VecDeque::new();
    let mut out: Vec<usize> = Vec::new();
    for &s in seeds {
        if s < stamp.len() && stamp[s] != st {
            stamp[s] = st;
            out.push(s);
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &v in &old_stutter_adj[u] {
            if v < stamp.len() && stamp[v] != st {
                stamp[v] = st;
                out.push(v);
                q.push_back(v);
            }
        }
    }
    out.sort_unstable();
    out
}

/// Pure, wasm32-compatible semantic diff between two isolated canonical snapshots.
pub fn diff_snapshots(
    old: &CanonicalSnapshot,
    new: &CanonicalSnapshot,
    opts: &DiffOptions,
) -> Result<DiffReport, String> {
    let old_var_set: BTreeSet<String> = old.vars.iter().cloned().collect();
    let new_var_set: BTreeSet<String> = new.vars.iter().cloned().collect();

    let added_vars: Vec<String> = new_var_set.difference(&old_var_set).cloned().collect();
    let removed_vars: Vec<String> = old_var_set.difference(&new_var_set).cloned().collect();
    let shared_vars: Vec<String> = old_var_set.intersection(&new_var_set).cloned().collect();

    let projected_vars: Vec<String> = match &opts.project {
        Some(req) => {
            let mut set = BTreeSet::new();
            for v in req {
                if !old_var_set.contains(v) {
                    return Err(format!(
                        "Variable '{}' requested by -project is not declared in old spec '{}' (declared: {}).",
                        v,
                        old.spec,
                        old.vars.join(", ")
                    ));
                }
                if !new_var_set.contains(v) {
                    return Err(format!(
                        "Variable '{}' requested by -project is not declared in new spec '{}' (declared: {}).",
                        v,
                        new.spec,
                        new.vars.join(", ")
                    ));
                }
                set.insert(v.clone());
            }
            set.into_iter().collect()
        }
        None => shared_vars.clone(),
    };

    let old_proj = project_snapshot(old, &projected_vars)?;
    let new_proj = project_snapshot(new, &projected_vars)?;
    let old_depths = compute_node_depths(old);
    let new_depths = compute_node_depths(new);

    // Reachable projected state diff.
    let old_reachable_count = old_proj.key_to_first_node.len();
    let new_reachable_count = new_proj.key_to_first_node.len();
    let shared_reachable_count = old_proj
        .key_to_first_node
        .keys()
        .filter(|k| new_proj.key_to_first_node.contains_key(*k))
        .count();

    let mut newly_candidates: Vec<(usize, String, usize)> = vec![];
    for (k, &nid) in &new_proj.key_to_first_node {
        if !old_proj.key_to_first_node.contains_key(k) {
            newly_candidates.push((new_depths[nid], k.clone(), nid));
        }
    }
    newly_candidates.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let newly_reachable_count = newly_candidates.len();
    let mut newly_reachable_witnesses = Vec::new();
    for (depth, k, nid) in newly_candidates.into_iter().take(opts.max_witnesses) {
        let trace = reconstruct_node_trace(new, &new_proj, nid);
        let state = new_proj.key_to_display[&k].clone();
        newly_reachable_witnesses.push(StateWitness { state, depth, trace });
    }

    let mut lost_candidates: Vec<(usize, String, usize)> = vec![];
    for (k, &nid) in &old_proj.key_to_first_node {
        if !new_proj.key_to_first_node.contains_key(k) {
            lost_candidates.push((old_depths[nid], k.clone(), nid));
        }
    }
    lost_candidates.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let lost_states_count = lost_candidates.len();
    let mut lost_states_witnesses = Vec::new();
    for (depth, k, nid) in lost_candidates.into_iter().take(opts.max_witnesses) {
        let trace = reconstruct_node_trace(old, &old_proj, nid);
        let state = old_proj.key_to_display[&k].clone();
        lost_states_witnesses.push(StateWitness { state, depth, trace });
    }

    let old_exact_and_complete = old.complete && !old.has_view && !old.has_symmetry;
    let new_exact_and_complete = new.complete && !new.has_view && !new.has_symmetry;

    // Behavioral refinement check modulo stuttering:
    // Only prove refinement violations when Old's graph is complete and exact; when Old is
    // truncated or lossy, missing Old transitions cannot certify a violation (report unknown).
    let mut init_viol_cands: Vec<(String, usize)> = vec![];
    if old_exact_and_complete {
        for (k, &nid) in &new_proj.init_keys {
            if !old_proj.init_keys.contains_key(k) {
                init_viol_cands.push((k.clone(), nid));
            }
        }
    }
    init_viol_cands.sort_by(|a, b| a.0.cmp(&b.0));
    let init_violations_count = init_viol_cands.len();
    let mut init_violations_witnesses = Vec::new();
    for (k, _nid) in init_viol_cands.into_iter().take(opts.max_witnesses) {
        let state = new_proj.key_to_display[&k].clone();
        let trace = vec![WitnessStep { action: None, state: state.clone() }];
        init_violations_witnesses.push(InitViolationWitness { state, trace });
    }

    // 2. Exact projected behavioral refinement via product exploration of
    //    (new_concrete_state, stutter_closed_compatible_old_concrete_states).
    let mut old_stutter_adj: Vec<Vec<usize>> = vec![vec![]; old.states.len()];
    let mut old_vis_adj: Vec<HashMap<&str, Vec<usize>>> = vec![HashMap::new(); old.states.len()];
    for e in &old.edges {
        let Some(from_node) = old.nodes.get(e.from_node) else {
            continue;
        };
        let u = from_node.state_idx;
        let v = e.to_state_idx;
        if u >= old.states.len() || v >= old.states.len() {
            continue;
        }
        let fk = old_proj.state_proj_key[u].as_str();
        let tk = old_proj.state_proj_key[v].as_str();
        if fk == tk {
            if u != v {
                old_stutter_adj[u].push(v);
            }
        } else {
            old_vis_adj[u].entry(tk).or_default().push(v);
        }
    }
    for adj in &mut old_stutter_adj {
        adj.sort_unstable();
        adj.dedup();
    }
    for map in &mut old_vis_adj {
        for targets in map.values_mut() {
            targets.sort_unstable();
            targets.dedup();
        }
    }

    let mut new_adj: Vec<Vec<(usize, usize)>> = vec![vec![]; new.states.len()];
    for e in &new.edges {
        let Some(from_node) = new.nodes.get(e.from_node) else {
            continue;
        };
        let u = from_node.state_idx;
        let v = e.to_state_idx;
        if u >= new.states.len() || v >= new.states.len() {
            continue;
        }
        new_adj[u].push((e.action_idx, v));
    }

    let mut stamp = vec![0u32; old.states.len()];
    let mut cur_stamp = 0u32;

    let mut old_inits_raw: HashMap<&str, Vec<usize>> = HashMap::new();
    for &nid in &old.inits {
        if let Some(node) = old.nodes.get(nid) {
            let s = node.state_idx;
            if s < old.states.len() {
                old_inits_raw
                    .entry(old_proj.state_proj_key[s].as_str())
                    .or_default()
                    .push(s);
            }
        }
    }
    let mut old_inits_closed: HashMap<&str, Rc<Vec<usize>>> = HashMap::new();
    for (k, seeds) in old_inits_raw {
        let closed = stutter_close_old(&seeds, &old_stutter_adj, &mut stamp, &mut cur_stamp);
        old_inits_closed.insert(k, Rc::new(closed));
    }

    let max_prod = if opts.max_product_states == 0 {
        usize::MAX
    } else {
        opts.max_product_states
    };
    let mut prod_nodes: Vec<ProdNode> = vec![];
    let mut visited_prod: HashSet<(usize, Rc<Vec<usize>>)> = HashSet::new();
    let mut prod_queue: VecDeque<usize> = VecDeque::new();
    let mut refinement_truncated = false;

    // Map (from_key, to_key, action_name) -> (min_depth, prod_pid, to_state_idx).
    let mut ref_viol_map: HashMap<(String, String, String), (usize, usize, usize)> = HashMap::new();
    let mut raw_next: Vec<usize> = vec![];

    if old_exact_and_complete {
        for &init_nid in &new.inits {
            let Some(node) = new.nodes.get(init_nid) else {
                continue;
            };
            let t0 = node.state_idx;
            if t0 >= new.states.len() {
                continue;
            }
            let p0 = new_proj.state_proj_key[t0].as_str();
            let Some(os) = old_inits_closed.get(p0) else {
                continue;
            };
            if os.is_empty() {
                continue;
            }
            if visited_prod.insert((t0, Rc::clone(os))) {
                if prod_nodes.len() >= max_prod {
                    refinement_truncated = true;
                    break;
                }
                let pid = prod_nodes.len();
                prod_nodes.push(ProdNode {
                    new_state: t0,
                    old_set: Rc::clone(os),
                    parent: None,
                    action_idx: None,
                    depth: 1,
                });
                prod_queue.push_back(pid);
            }
        }

        while !refinement_truncated {
            let Some(pid) = prod_queue.pop_front() else {
                break;
            };
            let u_new = prod_nodes[pid].new_state;
            let u_proj = new_proj.state_proj_key[u_new].as_str();
            let u_depth = prod_nodes[pid].depth;
            let u_old_set = Rc::clone(&prod_nodes[pid].old_set);

            for &(act_idx, v_new) in &new_adj[u_new] {
                let v_proj = new_proj.state_proj_key[v_new].as_str();
                let next_old_rc: Rc<Vec<usize>> = if v_proj == u_proj {
                    Rc::clone(&u_old_set)
                } else {
                    raw_next.clear();
                    for &os in u_old_set.iter() {
                        if let Some(targets) = old_vis_adj[os].get(v_proj) {
                            raw_next.extend_from_slice(targets);
                        }
                    }
                    if raw_next.is_empty() {
                        let act_name = new
                            .actions
                            .get(act_idx)
                            .map(|a| a.name.clone())
                            .unwrap_or_else(|| "?".into());
                        let d = u_depth + 1;
                        let key = (u_proj.to_string(), v_proj.to_string(), act_name);
                        ref_viol_map
                            .entry(key)
                            .and_modify(|best| {
                                if d < best.0 || (d == best.0 && pid < best.1) {
                                    *best = (d, pid, v_new);
                                }
                            })
                            .or_insert((d, pid, v_new));
                        continue;
                    }
                    Rc::new(stutter_close_old(&raw_next, &old_stutter_adj, &mut stamp, &mut cur_stamp))
                };

                if visited_prod.insert((v_new, Rc::clone(&next_old_rc))) {
                    if prod_nodes.len() >= max_prod {
                        refinement_truncated = true;
                        break;
                    }
                    let child_pid = prod_nodes.len();
                    prod_nodes.push(ProdNode {
                        new_state: v_new,
                        old_set: next_old_rc,
                        parent: Some(pid),
                        action_idx: Some(act_idx),
                        depth: u_depth + 1,
                    });
                    prod_queue.push_back(child_pid);
                }
            }
        }
    }

    let refinement_product_states = prod_nodes.len();
    let mut ref_viol_list: Vec<(usize, String, String, String, usize, usize)> = ref_viol_map
        .into_iter()
        .map(|((fk, tk, act), (d, pid, to_si))| (d, fk, tk, act, pid, to_si))
        .collect();
    ref_viol_list.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| a.3.cmp(&b.3))
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.cmp(&b.2))
    });
    let refinement_violations_count = ref_viol_list.len();
    let mut refinement_violations_witnesses = Vec::new();
    for (depth, _fk, _tk, action, pid, to_si) in
        ref_viol_list.into_iter().take(opts.max_witnesses)
    {
        let mut trace = reconstruct_prod_trace(new, &new_proj, &prod_nodes, pid);
        let from = new_proj.state_proj_display[prod_nodes[pid].new_state].clone();
        let to = new_proj.state_proj_display[to_si].clone();
        trace.push(WitnessStep {
            action: Some(action.clone()),
            state: to.clone(),
        });
        refinement_violations_witnesses.push(RefinementViolationWitness {
            action,
            from,
            to,
            depth,
            trace,
        });
    }

    let (refinement_status, refines_old) = if !old_exact_and_complete {
        ("unknown", false)
    } else if init_violations_count > 0 || refinement_violations_count > 0 {
        ("violated", false)
    } else if refinement_truncated || !new_exact_and_complete {
        ("unknown", false)
    } else {
        ("holds", true)
    };

    // Action diff.
    let old_act_map: BTreeMap<String, u64> = old.actions.iter().map(|a| (a.name.clone(), a.count)).collect();
    let new_act_map: BTreeMap<String, u64> = new.actions.iter().map(|a| (a.name.clone(), a.count)).collect();

    let added_actions: Vec<String> = new_act_map
        .keys()
        .filter(|k| !old_act_map.contains_key(*k))
        .cloned()
        .collect();
    let removed_actions: Vec<String> = old_act_map
        .keys()
        .filter(|k| !new_act_map.contains_key(*k))
        .cloned()
        .collect();
    let newly_dead_actions: Vec<String> = old_act_map
        .iter()
        .filter(|(k, &oc)| oc > 0 && new_act_map.get(*k).copied() == Some(0))
        .map(|(k, _)| k.clone())
        .collect();
    let newly_live_actions: Vec<String> = old_act_map
        .iter()
        .filter(|(k, &oc)| oc == 0 && new_act_map.get(*k).copied().unwrap_or(0) > 0)
        .map(|(k, _)| k.clone())
        .collect();
    let old_reachable_actions: Vec<String> = old_act_map.iter().filter(|(_, &c)| c > 0).map(|(k, _)| k.clone()).collect();
    let old_dead_actions: Vec<String> = old_act_map.iter().filter(|(_, &c)| c == 0).map(|(k, _)| k.clone()).collect();
    let new_reachable_actions: Vec<String> = new_act_map.iter().filter(|(_, &c)| c > 0).map(|(k, _)| k.clone()).collect();
    let new_dead_actions: Vec<String> = new_act_map.iter().filter(|(_, &c)| c == 0).map(|(k, _)| k.clone()).collect();

    // Safety, deadlock, and temporal diff.
    let old_safety_ok = old.violations.safety_ok;
    let new_safety_ok = new.violations.safety_ok;
    let safety_regression = old_safety_ok && !new_safety_ok;
    let safety_fixed = !old_safety_ok && new_safety_ok;

    let old_deadlock_ok = old.violations.deadlock_ok;
    let new_deadlock_ok = new.violations.deadlock_ok;
    let deadlock_regression = old_deadlock_ok && !new_deadlock_ok;
    let deadlock_fixed = !old_deadlock_ok && new_deadlock_ok;

    let old_temporal_ok = old.violations.temporal_ok;
    let new_temporal_ok = new.violations.temporal_ok;
    let temporal_checked = (!old.has_temporal_props || old.violations.temporal_checked)
        && (!new.has_temporal_props || new.violations.temporal_checked);
    let temporal_regression = old_temporal_ok && !new_temporal_ok;
    let temporal_fixed = !old_temporal_ok && new_temporal_ok;

    // Caveats.
    let incomplete_graph = !old.complete || !new.complete;
    let projected = !added_vars.is_empty()
        || !removed_vars.is_empty()
        || projected_vars.len() < old.vars.len()
        || projected_vars.len() < new.vars.len();
    let empty_projection = projected_vars.is_empty();
    let view_or_symmetry = old.has_view || new.has_view || old.has_symmetry || new.has_symmetry;
    let constraints = old.has_constraints || new.has_constraints;

    let mut notes = vec![];
    if incomplete_graph {
        notes.push(format!(
            "State graph exploration was truncated (old complete: {}, new complete: {}); state, refinement, and dead-action results are bounded.",
            old.complete, new.complete
        ));
    }
    if refinement_truncated {
        notes.push(format!(
            "Refinement product exploration exceeded the state budget ({} product states); refinement status is unknown (failing closed).",
            refinement_product_states
        ));
    }
    if !temporal_checked {
        notes.push("At least one spec defines temporal PROPERTY formulas, but temporal checking was skipped because graph exploration was incomplete.".into());
    }
    if projected {
        notes.push(format!(
            "States and refinement were projected onto [{}] (old vars: {}, new vars: {}).",
            projected_vars.join(", "),
            old.vars.len(),
            new.vars.len()
        ));
    }
    if empty_projection {
        notes.push("Projected variable set is empty; state and refinement comparisons are vacuous.".into());
    }
    if view_or_symmetry {
        notes.push("At least one spec uses VIEW or SYMMETRY; concrete transitions may reflect representative states.".into());
    }
    if constraints {
        notes.push("At least one spec defines CONSTRAINT or ACTION_CONSTRAINT; comparison is restricted to constrained states.".into());
    }

    Ok(DiffReport {
        old_spec: old.spec.clone(),
        new_spec: new.spec.clone(),
        old_graph: GraphStats {
            complete: old.complete,
            states: old.total_states,
            projected_states: old_reachable_count,
            expanded: old.expanded_states,
            initial_states: old.inits.len(),
            transitions: old.edges.len(),
            depth: old.depth,
        },
        new_graph: GraphStats {
            complete: new.complete,
            states: new.total_states,
            projected_states: new_reachable_count,
            expanded: new.expanded_states,
            initial_states: new.inits.len(),
            transitions: new.edges.len(),
            depth: new.depth,
        },
        added_vars,
        removed_vars,
        shared_vars,
        projected_vars,
        old_reachable_count,
        new_reachable_count,
        shared_reachable_count,
        newly_reachable_count,
        newly_reachable_witnesses,
        lost_states_count,
        lost_states_witnesses,
        refines_old,
        refinement_status,
        refinement_product_states,
        refinement_truncated,
        init_violations_count,
        init_violations_witnesses,
        refinement_violations_count,
        refinement_violations_witnesses,
        added_actions,
        removed_actions,
        newly_dead_actions,
        newly_live_actions,
        old_reachable_actions,
        old_dead_actions,
        new_reachable_actions,
        new_dead_actions,
        old_safety_ok,
        new_safety_ok,
        safety_regression,
        safety_fixed,
        old_deadlock_ok,
        new_deadlock_ok,
        deadlock_regression,
        deadlock_fixed,
        old_temporal_ok,
        new_temporal_ok,
        temporal_regression,
        temporal_fixed,
        old_violation: old.violations.safety_violation.clone(),
        new_violation: new.violations.safety_violation.clone(),
        old_deadlock_witness: old.violations.deadlock_witness.clone(),
        new_deadlock_witness: new.violations.deadlock_witness.clone(),
        old_temporal_violation: old.violations.temporal_violation.clone(),
        new_temporal_violation: new.violations.temporal_violation.clone(),
        incomplete_graph,
        old_complete: old.complete,
        new_complete: new.complete,
        temporal_checked,
        projected,
        empty_projection,
        view_or_symmetry,
        constraints,
        notes,
    })
}

// ---------------------------------------------------------------------------------------------
// CLI driver (`everystate diff` & `everystate diff --dump-canonical`)
// ---------------------------------------------------------------------------------------------

fn parse_project_list(raw: &str) -> Vec<String> {
    raw.split(',')
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(|s| s.to_string())
        .collect()
}

fn load_spec_for_dump(
    spec: &str,
    config: Option<&str>,
    host: &HostRef,
    library_paths: &[String],
) -> R<Model> {
    let spec_path = if spec.ends_with(".tla") {
        spec.to_string()
    } else {
        format!("{}.tla", spec)
    };
    let dir = dirname(&path_resolve(&host.cwd(), &spec_path));
    let root_name = basename(&spec_path, ".tla").to_string();

    let mut cfg: Config = match config {
        Some(explicit) => {
            let mut cfg_path = explicit.to_string();
            if !cfg_path.ends_with(".cfg")
                && !host.exists(&cfg_path)
                && !host.exists(&path_join(&dir, &cfg_path))
            {
                cfg_path.push_str(".cfg");
            }
            if !host.exists(&cfg_path) {
                let in_dir = path_join(&dir, &cfg_path);
                if host.exists(&in_dir) {
                    cfg_path = in_dir;
                }
            }
            if !host.exists(&cfg_path) {
                return err(
                    "config",
                    format!(
                        "TLC encountered the following error reading the configuration file {}:\nFile not found.",
                        cfg_path
                    ),
                );
            }
            let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
            parse_config(&text)?
        }
        None => {
            let default_name = format!("{}.cfg", root_name);
            let in_dir = path_join(&dir, &default_name);
            let chosen = if host.exists(&in_dir) {
                Some(in_dir)
            } else if host.exists(&default_name) {
                Some(default_name)
            } else {
                None
            };
            match chosen {
                Some(cfg_path) => {
                    let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
                    parse_config(&text)?
                }
                None => Config {
                    init: Some("Init".into()),
                    next: Some("Next".into()),
                    ..Default::default()
                },
            }
        }
    };

    // Explore exact concrete state spaces for semantic diff so lossy VIEW or SYMMETRY
    // reductions cannot hide violations or introduce spurious quotient transitions.
    cfg.view = None;
    cfg.symmetry = None;

    let mut libs = vec![dir];
    libs.extend(library_paths.iter().cloned());
    let resolve = file_resolver(host.clone(), libs, Rc::new(RefCell::new(vec![])));
    // Silence Print/PrintT inside the spec so subprocess stdout stays pure canonical JSON.
    let quiet_host: HostRef = Rc::new(Quiet(host.clone()));
    build_model(&root_name, resolve, &cfg, quiet_host)
}

fn run_dump_canonical(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut opts = DumpOptions::default();
    let mut spec: Option<String> = None;

    let fail_json = |host: &HostRef, msg: &str, code: i32| -> i32 {
        host.print(&format!(
            "{{\"status\":\"error\",\"message\":{}}}\n",
            Json::Str(msg.to_string()).text()
        ));
        code
    };

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "--dump-canonical" => {}
            "-config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => opts.config = Some(v.clone()),
                    None => return fail_json(&host, "-config needs a file path", 1),
                }
            }
            "-project" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => opts.project = Some(parse_project_list(v)),
                    None => return fail_json(&host, "-project needs a variable list", 1),
                }
            }
            "-max-states" => {
                i += 1;
                match argv.get(i).and_then(|v| v.parse::<u64>().ok()) {
                    Some(0) => opts.max_states = None,
                    Some(n) => opts.max_states = Some(n as usize),
                    None => return fail_json(&host, "-max-states needs a number", 1),
                }
            }
            "-max-depth" => {
                i += 1;
                match argv.get(i).and_then(|v| v.parse::<u64>().ok()) {
                    Some(n) => opts.max_depth = Some(n as u32),
                    None => return fail_json(&host, "-max-depth needs a number", 1),
                }
            }
            _ if a.starts_with('-') => {
                return fail_json(&host, &format!("unknown option {}", a), 1);
            }
            _ => {
                if spec.is_none() {
                    spec = Some(a.to_string());
                } else {
                    return fail_json(&host, &format!("unexpected argument {}", a), 1);
                }
            }
        }
        i += 1;
    }

    let spec = match spec {
        Some(s) => s,
        None => return fail_json(&host, "missing input TLA+ module for --dump-canonical", 1),
    };

    let model = match load_spec_for_dump(&spec, opts.config.as_deref(), &host, library_paths) {
        Ok(m) => m,
        Err(e) => {
            let (o, code) = setup_error_json(&e);
            host.print(&format!("{}\n", o));
            return code;
        }
    };

    match build_canonical_snapshot(&model, &opts) {
        Ok(snap) => {
            host.print(&format!("{}\n", snap.to_json().text()));
            0
        }
        Err(e) => {
            let (code, msg) = match &*e {
                Fail::Check { status: "assumption", message } => (10, message.clone()),
                Fail::Check { status: "incomplete", message } => (75, message.clone()),
                Fail::Check { message, .. } => (1, message.clone()),
                Fail::Tla(t) => (75, t.msg.clone()),
                Fail::Found => (1, "internal error".into()),
            };
            fail_json(&host, &msg, code)
        }
    }
}

fn spawn_canonical_dump(
    host: &HostRef,
    exe: &str,
    label: &str,
    spec: &str,
    config: Option<&str>,
    project: Option<&[String]>,
    max_states: Option<usize>,
    max_depth: Option<u32>,
    library_paths: &[String],
) -> Result<CanonicalSnapshot, (i32, String)> {
    let mut cmd: Vec<String> = vec![exe.to_string()];
    if !library_paths.is_empty() {
        let sep = if cfg!(windows) { ";" } else { ":" };
        cmd.push(format!("-DTLA-Library={}", library_paths.join(sep)));
    }
    cmd.push("diff".into());
    cmd.push("--dump-canonical".into());
    if let Some(c) = config {
        cmd.push("-config".into());
        cmd.push(c.to_string());
    }
    if let Some(p) = project {
        if !p.is_empty() {
            cmd.push("-project".into());
            cmd.push(p.join(","));
        }
    }
    if let Some(ms) = max_states {
        cmd.push("-max-states".into());
        cmd.push(ms.to_string());
    }
    if let Some(md) = max_depth {
        cmd.push("-max-depth".into());
        cmd.push(md.to_string());
    }
    cmd.push(spec.to_string());

    let (code, stdout, stderr) = host
        .exec(&cmd, None)
        .map_err(|e| (1, format!("failed to run isolated subprocess for {} spec '{}': {}", label, spec, e)))?;

    if code != 0 {
        let detail = parse_json(stdout.trim())
            .ok()
            .and_then(|j| match j.get("message") {
                Some(Json::Str(s)) => Some(s.clone()),
                _ => None,
            })
            .unwrap_or_else(|| {
                let s = stdout.trim();
                if !s.is_empty() {
                    s.to_string()
                } else {
                    stderr.trim().to_string()
                }
            });
        return Err((code, format!("{} spec '{}' failed: {}", label, spec, detail)));
    }

    let parsed = parse_json(stdout.trim()).map_err(|e| {
        (
            1,
            format!(
                "failed to parse canonical snapshot JSON from {} spec '{}' (line {}): {}",
                label, spec, e.line, e.message
            ),
        )
    })?;
    CanonicalSnapshot::from_json(&parsed)
        .map_err(|e| (1, format!("invalid canonical snapshot from {} spec '{}': {}", label, spec, e)))
}

/// `everystate diff ...` (arguments after `diff`).
pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    if argv.iter().any(|a| a == "--dump-canonical") {
        return run_dump_canonical(argv, host, library_paths);
    }

    let mut old_config: Option<String> = None;
    let mut new_config: Option<String> = None;
    let mut project: Option<Vec<String>> = None;
    let mut max_states: Option<usize> = None;
    let mut max_depth: Option<u32> = None;
    let mut max_witnesses: usize = 5;
    let mut fail_on_regression = false;
    let mut json = false;
    let mut specs: Vec<String> = vec![];

    let usage_error = |m: &str, as_json: bool| -> i32 {
        if as_json {
            host.print(&format!(
                "{{\"status\":\"error\",\"message\":{}}}\n",
                Json::Str(m.to_string()).text()
            ));
        } else {
            host.print(&format!("Error: {}\n\n{}", m, USAGE));
        }
        1
    };

    // Pre-scan for -json so usage errors also format nicely when requested.
    for a in argv {
        if a == "-json" {
            json = true;
        }
    }

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        let mut number = |what: &str| -> Result<u64, String> {
            i += 1;
            argv.get(i)
                .and_then(|v| v.parse::<u64>().ok())
                .ok_or_else(|| format!("{} needs a number", what))
        };
        match a {
            "-old-config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => old_config = Some(v.clone()),
                    None => return usage_error("-old-config needs a file path", json),
                }
            }
            "-new-config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => new_config = Some(v.clone()),
                    None => return usage_error("-new-config needs a file path", json),
                }
            }
            "-project" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => project = Some(parse_project_list(v)),
                    None => return usage_error("-project needs a comma-separated variable list", json),
                }
            }
            "-max-states" => match number("-max-states") {
                Ok(0) => max_states = None,
                Ok(n) => max_states = Some(n as usize),
                Err(m) => return usage_error(&m, json),
            },
            "-max-depth" => match number("-max-depth") {
                Ok(n) => max_depth = Some(n as u32),
                Err(m) => return usage_error(&m, json),
            },
            "-max-witnesses" => match number("-max-witnesses") {
                Ok(n) => max_witnesses = n as usize,
                Err(m) => return usage_error(&m, json),
            },
            "-fail-on-regression" => fail_on_regression = true,
            "-json" => json = true,
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            _ if a.starts_with('-') => return usage_error(&format!("unknown option {}", a), json),
            _ => specs.push(a.to_string()),
        }
        i += 1;
    }

    if specs.len() != 2 {
        return usage_error(
            &format!(
                "expected exactly two TLA+ specs (OLD_SPEC NEW_SPEC), got {}",
                specs.len()
            ),
            json,
        );
    }

    let exe = host.install();
    if exe.is_empty() || exe == "unknown" {
        let msg = "everystate diff requires process execution (Host::exec / Host::install) to isolate Old and New checks, which is unavailable in this environment.";
        if json {
            host.print(&format!(
                "{{\"status\":\"error\",\"message\":{}}}\n",
                Json::Str(msg.to_string()).text()
            ));
        } else {
            host.print(&format!("Error: {}\n", msg));
        }
        return 1;
    }

    // Spawn two strictly isolated child processes (one check per process).
    // Always dump full concrete state variables so projected behavioral refinement retains
    // hidden-variable correlations across multi-step traces.
    let old_snap = match spawn_canonical_dump(
        &host,
        &exe,
        "old",
        &specs[0],
        old_config.as_deref(),
        None,
        max_states,
        max_depth,
        library_paths,
    ) {
        Ok(s) => s,
        Err((code, msg)) => {
            if json {
                host.print(&format!(
                    "{{\"status\":\"error\",\"message\":{}}}\n",
                    Json::Str(msg).text()
                ));
            } else {
                host.print(&format!("Error: {}\n", msg));
            }
            return code;
        }
    };

    let new_snap = match spawn_canonical_dump(
        &host,
        &exe,
        "new",
        &specs[1],
        new_config.as_deref(),
        None,
        max_states,
        max_depth,
        library_paths,
    ) {
        Ok(s) => s,
        Err((code, msg)) => {
            if json {
                host.print(&format!(
                    "{{\"status\":\"error\",\"message\":{}}}\n",
                    Json::Str(msg).text()
                ));
            } else {
                host.print(&format!("Error: {}\n", msg));
            }
            return code;
        }
    };

    let diff_opts = DiffOptions {
        project,
        max_witnesses,
        fail_on_regression,
        ..DiffOptions::default()
    };

    let report = match diff_snapshots(&old_snap, &new_snap, &diff_opts) {
        Ok(r) => r,
        Err(msg) => {
            if json {
                host.print(&format!(
                    "{{\"status\":\"error\",\"message\":{}}}\n",
                    Json::Str(msg).text()
                ));
            } else {
                host.print(&format!("Error: {}\n", msg));
            }
            return 1;
        }
    };

    if json {
        host.print(&format!("{}\n", report.to_json()));
    } else {
        host.print(&report.to_text());
    }

    if fail_on_regression && report.has_regression() {
        1
    } else {
        0
    }
}

// ---------------------------------------------------------------------------------------------
// Unit tests (pure diff_snapshots + snapshot JSON round-trip + NullHost isolation)
// ---------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::NullHost;

    fn mk_state(pairs: &[(&str, Json)]) -> SnapshotState {
        let mut keys = Vec::with_capacity(pairs.len());
        let mut display = Vec::with_capacity(pairs.len());
        for (k, d) in pairs {
            keys.push((*k).to_string());
            display.push(d.clone());
        }
        SnapshotState { keys, display }
    }

    fn simple_counter_snapshot(spec: &str, max_val: i64, include_skip: bool) -> CanonicalSnapshot {
        let mut states = vec![];
        let mut nodes = vec![];
        let mut edges = vec![];
        let mut actions = vec![ActionCount { name: "Inc".into(), count: 0 }];
        if include_skip {
            actions.push(ActionCount { name: "Skip".into(), count: 0 });
        }
        for v in 0..=max_val {
            states.push(mk_state(&[(&v.to_string(), Json::Int(v))]));
            nodes.push(SnapshotNode {
                state_idx: v as usize,
                parent: if v == 0 { None } else { Some((v - 1) as usize) },
                action_idx: if v == 0 { None } else { Some(0) },
            });
        }
        for v in 0..max_val {
            edges.push(SnapshotEdge {
                from_node: v as usize,
                to_state_idx: (v + 1) as usize,
                action_idx: 0,
            });
            actions[0].count += 1;
        }
        if include_skip && max_val >= 2 {
            edges.push(SnapshotEdge {
                from_node: 0,
                to_state_idx: 2,
                action_idx: 1,
            });
            actions[1].count += 1;
        }
        CanonicalSnapshot {
            spec: spec.into(),
            vars: vec!["x".into()],
            dumped_vars: vec!["x".into()],
            actions,
            states,
            nodes,
            inits: vec![0],
            edges,
            violations: SnapshotViolations::default(),
            complete: true,
            total_states: (max_val + 1) as usize,
            expanded_states: (max_val + 1) as usize,
            depth: (max_val + 1) as u32,
            has_view: false,
            has_symmetry: false,
            has_constraints: false,
            has_temporal_props: false,
        }
    }

    #[test]
    fn snapshot_json_round_trip() {
        let snap = simple_counter_snapshot("Counter", 2, true);
        let text = snap.to_json().text();
        let parsed = parse_json(&text).expect("valid json");
        let back = CanonicalSnapshot::from_json(&parsed).expect("valid snapshot");
        assert_eq!(snap, back);
    }

    #[test]
    fn identical_specs_zero_delta() {
        let old = simple_counter_snapshot("Old", 3, false);
        let new = simple_counter_snapshot("New", 3, false);
        let rep = diff_snapshots(&old, &new, &DiffOptions::default()).unwrap();
        assert!(rep.refines_old);
        assert_eq!(rep.newly_reachable_count, 0);
        assert_eq!(rep.lost_states_count, 0);
        assert_eq!(rep.init_violations_count, 0);
        assert_eq!(rep.refinement_violations_count, 0);
        assert!(!rep.has_regression());
        assert!(!rep.projected);
        assert!(!rep.incomplete_graph);
    }

    #[test]
    fn strict_refinement_reduces_states_and_still_refines() {
        let old = simple_counter_snapshot("Old", 3, false);
        let new = simple_counter_snapshot("New", 2, false);
        let rep = diff_snapshots(&old, &new, &DiffOptions::default()).unwrap();
        assert!(rep.refines_old);
        assert_eq!(rep.newly_reachable_count, 0);
        assert_eq!(rep.lost_states_count, 1);
        assert_eq!(rep.lost_states_witnesses.len(), 1);
        assert_eq!(rep.lost_states_witnesses[0].depth, 4);
        assert!(!rep.has_regression());
    }

    #[test]
    fn skip_step_is_refinement_violation_with_shortest_witness() {
        let old = simple_counter_snapshot("Old", 2, false);
        let new = simple_counter_snapshot("New", 2, true);
        let rep = diff_snapshots(&old, &new, &DiffOptions::default()).unwrap();
        assert!(!rep.refines_old);
        assert_eq!(rep.init_violations_count, 0);
        assert_eq!(rep.refinement_violations_count, 1);
        let w = &rep.refinement_violations_witnesses[0];
        assert_eq!(w.action, "Skip");
        assert_eq!(w.depth, 2);
        assert_eq!(w.trace.len(), 2);
        assert!(rep.has_regression());
    }

    #[test]
    fn auto_projection_allows_auxiliary_stuttering() {
        let old = simple_counter_snapshot("Old", 1, false);
        // New adds `aux` and takes (aux=0,x=0) --AuxStep--> (aux=1,x=0) --Inc--> (aux=1,x=1).
        let new = CanonicalSnapshot {
            spec: "New".into(),
            vars: vec!["aux".into(), "x".into()],
            dumped_vars: vec!["aux".into(), "x".into()],
            actions: vec![
                ActionCount { name: "AuxStep".into(), count: 1 },
                ActionCount { name: "Inc".into(), count: 1 },
            ],
            states: vec![
                mk_state(&[("0", Json::Int(0)), ("0", Json::Int(0))]),
                mk_state(&[("1", Json::Int(1)), ("0", Json::Int(0))]),
                mk_state(&[("1", Json::Int(1)), ("1", Json::Int(1))]),
            ],
            nodes: vec![
                SnapshotNode { state_idx: 0, parent: None, action_idx: None },
                SnapshotNode { state_idx: 1, parent: Some(0), action_idx: Some(0) },
                SnapshotNode { state_idx: 2, parent: Some(1), action_idx: Some(1) },
            ],
            inits: vec![0],
            edges: vec![
                SnapshotEdge { from_node: 0, to_state_idx: 1, action_idx: 0 },
                SnapshotEdge { from_node: 1, to_state_idx: 2, action_idx: 1 },
            ],
            violations: SnapshotViolations::default(),
            complete: true,
            total_states: 3,
            expanded_states: 3,
            depth: 3,
            has_view: false,
            has_symmetry: false,
            has_constraints: false,
            has_temporal_props: false,
        };

        let rep = diff_snapshots(&old, &new, &DiffOptions::default()).unwrap();
        assert_eq!(rep.added_vars, vec!["aux"]);
        assert_eq!(rep.shared_vars, vec!["x"]);
        assert_eq!(rep.projected_vars, vec!["x"]);
        assert!(rep.projected);
        assert!(rep.refines_old);
        assert_eq!(rep.refinement_status, "holds");
        assert_eq!(rep.newly_reachable_count, 0);
        assert_eq!(rep.lost_states_count, 0);
        assert_eq!(rep.refinement_violations_count, 0);
    }

    #[test]
    fn product_budget_exhaustion_fails_closed_as_unknown() {
        let old = simple_counter_snapshot("Old", 5, false);
        let new = simple_counter_snapshot("New", 5, false);
        let opts = DiffOptions {
            max_product_states: 2,
            ..DiffOptions::default()
        };
        let rep = diff_snapshots(&old, &new, &opts).unwrap();
        assert!(rep.refinement_truncated);
        assert_eq!(rep.refinement_status, "unknown");
        assert!(!rep.refines_old);
        assert!(rep.has_regression());
    }

    #[test]
    fn null_host_reports_clean_error() {
        let host: HostRef = Rc::new(NullHost);
        let code = run_cli(&["Old.tla".into(), "New.tla".into()], host, &[]);
        assert_eq!(code, 1);
    }
}
