//! Live stateful TLA+ oracle (stepper) shared by CLI JSON-RPC and WebAssembly exports.
//!
//! Holds one `Model` and one `Checker` for the lifetime of a session (never calling `Checker::new`
//! again, so `hashcons` stays intact). Exposes `init`, `enabled`, `step`, `checkInvariants`,
//! `state`, `reset`, `trace`, and `quit` over a uniform JSON-RPC protocol.
use crate::cfg::parse_config;
use crate::checker::{CheckOptions, Checker, LnCheck};
use crate::cli::{basename, dirname, file_resolver, path_join, path_resolve, setup_error_json};
use crate::conform::{matches as json_matches_val, parse_json, to_json, Json};
use crate::eval::{StateData, StateRef};
use crate::host::{Host, HostRef};
use crate::intern::{err, is_model_value, name_str, str_id, Fail, R};
use crate::model::{build_model, Action, Model};
use crate::value::{make_fcn_from_pairs, make_record, mk_set, val_eq, value_word, TupleV, Value};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

const DEFAULT_INIT_LIMIT: usize = 256;

struct CaptureHost {
    inner: HostRef,
    prints: Rc<RefCell<Vec<String>>>,
}

impl Host for CaptureHost {
    fn read_file(&self, path: &str) -> Result<Vec<u8>, String> {
        self.inner.read_file(path)
    }
    fn write_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.inner.write_file(path, data)
    }
    fn append_file(&self, path: &str, data: &[u8]) -> Result<(), String> {
        self.inner.append_file(path, data)
    }
    fn remove_file(&self, path: &str) -> Result<(), String> {
        self.inner.remove_file(path)
    }
    fn make_parent(&self, path: &str) {
        self.inner.make_parent(path)
    }
    fn exists(&self, path: &str) -> bool {
        self.inner.exists(path)
    }
    fn env(&self) -> Vec<(String, String)> {
        self.inner.env()
    }
    fn exec(&self, command: &[String], env: Option<&[(String, String)]>) -> Result<(i32, String, String), String> {
        self.inner.exec(command, env)
    }
    fn print(&self, s: &str) {
        let line = s.strip_suffix('\n').unwrap_or(s);
        self.prints.borrow_mut().push(line.to_string());
    }
    fn now_ms(&self) -> f64 {
        self.inner.now_ms()
    }
    fn list_dir(&self, path: &str) -> Result<Vec<String>, String> {
        self.inner.list_dir(path)
    }
    fn cwd(&self) -> String {
        self.inner.cwd()
    }
    fn install(&self) -> String {
        self.inner.install()
    }
}

pub const USAGE: &str = concat!(
    "everystate stepper - live stateful TLA+ oracle over stdin/stdout JSON-RPC\n\n",
    "Usage: everystate stepper [options] SPEC[.tla]\n\n",
    "Options:\n",
    "  -config FILE    TLC configuration file (default: SPEC.cfg)\n",
    "  -h, -help       show this help\n\n",
    "Protocol (newline-delimited JSON on stdin -> one JSON response per line on stdout):\n",
    "  Request:  {\"id\": 1, \"method\": \"init\"|\"enabled\"|\"step\"|\"checkInvariants\"|\"state\"|\"reset\"|\"trace\"|\"quit\", \"params\": {...}}\n",
    "  Response: {\"id\": 1, \"ok\": true, \"result\": {...}} or {\"id\": 1, \"ok\": false, \"error\": \"...\"}\n"
);

pub struct Stepper {
    model: &'static Model,
    checker: Checker<'static>,
    init_states: Vec<StateRef>,
    current: Option<StateRef>,
    history: Vec<(Option<usize>, StateRef)>,
    cached_enabled: Option<Vec<(usize, StateRef)>>,
    prints: Option<Rc<RefCell<Vec<String>>>>,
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

fn states_equal(nvars: usize, a: &StateRef, b: &StateRef) -> bool {
    (0..nvars).all(|i| matches!(val_eq(&a.get(i), &b.get(i)), Ok(true)))
}

fn state_hash(nvars: usize, s: &StateRef) -> u64 {
    let mut h = 0x243F_6A88_85A3_08D3u64;
    for i in 0..nvars {
        let w = value_word(&s.get(i)).unwrap_or(0);
        let mut x = w ^ ((i as u64).wrapping_add(1)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        x ^= x >> 30;
        x = x.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94D0_49BB_1331_11EB);
        h = h.wrapping_add(x ^ (x >> 31));
    }
    h
}

fn parse_nonneg_u64(j: &Json, field: &str) -> Result<u64, String> {
    match j {
        Json::Int(n) if *n >= 0 => Ok(*n as u64),
        Json::Int(_) => Err(format!("\"{}\" must be a nonnegative integer", field)),
        _ => Err(format!("\"{}\" must be a nonnegative integer", field)),
    }
}

fn parse_bounded_index(j: &Json, field: &str, max_len: usize, empty_err: Option<&str>, kind: &str) -> Result<usize, String> {
    let raw = parse_nonneg_u64(j, field)?;
    if max_len == 0 {
        if let Some(msg) = empty_err {
            return Err(msg.to_string());
        }
        return Err(format!("{} index {} out of range (empty)", kind, raw));
    }
    if raw >= max_len as u64 {
        return Err(format!("{} index {} out of range (0..{})", kind, raw, max_len));
    }
    usize::try_from(raw).map_err(|_| format!("{} index {} out of range (0..{})", kind, raw, max_len))
}

fn parse_nonneg_usize_opt(params: Option<&Json>, field: &str, default: usize) -> Result<usize, String> {
    match params.and_then(|p| p.get(field)) {
        None | Some(Json::Null) => Ok(default),
        Some(j) => {
            let raw = parse_nonneg_u64(j, field)?;
            usize::try_from(raw).map_err(|_| format!("\"{}\" value {} exceeds maximum supported integer", field, raw))
        }
    }
}

fn fail_msg(e: &Fail) -> String {
    match e {
        Fail::Tla(t) => t.msg.clone(),
        Fail::Check { message, .. } => message.clone(),
        Fail::Found => "internal evaluation error".into(),
    }
}

fn params_match(p: &Json, a: &Action) -> bool {
    match p {
        Json::Arr(items) => {
            items.len() == a.part_vals().len()
                && items
                    .iter()
                    .zip(a.part_vals().iter())
                    .all(|(j, (_, v))| json_matches_val(j, v))
        }
        Json::Obj(o) => o
            .iter()
            .all(|(k, j)| a.part_vals().iter().any(|(n, v)| n == k && json_matches_val(j, v))),
        _ => false,
    }
}

fn json_to_value(j: &Json, hint: Option<&Value>) -> Result<Value, String> {
    match j {
        Json::Null => Err("null is not a valid TLA+ value".into()),
        Json::Bool(b) => Ok(Value::Bool(*b)),
        Json::Int(i) => Ok(Value::Int(*i)),
        Json::Num(f) => {
            if f.fract() == 0.0 && f.abs() <= 9007199254740992.0 {
                Ok(Value::Int(*f as i64))
            } else {
                Err(format!("non-integer number {} is not a valid TLA+ value", f))
            }
        }
        Json::Str(s) => {
            if matches!(hint, Some(Value::Model(_))) || is_model_value(s) {
                Ok(Value::Model(str_id(s)))
            } else {
                Ok(Value::Str(str_id(s)))
            }
        }
        Json::Arr(items) => {
            if let Some(Value::Set(set_hint)) = hint {
                let elem_hint = set_hint.elems().ok().and_then(|e| e.first()).cloned();
                let mut vals = Vec::with_capacity(items.len());
                for it in items {
                    vals.push(json_to_value(it, elem_hint.as_ref())?);
                }
                return mk_set(vals).map_err(|e| fail_msg(&e));
            }
            let elem_hint = match hint {
                Some(Value::Tuple(t)) => t.first(),
                _ => None,
            };
            let mut vals = Vec::with_capacity(items.len());
            for it in items {
                vals.push(json_to_value(it, elem_hint)?);
            }
            Ok(Value::Tuple(TupleV::rc(vals)))
        }
        Json::Obj(entries) => {
            if let Some(Value::Fcn(f)) = hint {
                let dom_hint = f.dom.first();
                let val_hint = f.vals.first();
                let mut pairs = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let key_val = match dom_hint {
                        Some(Value::Int(_)) => k
                            .parse::<i64>()
                            .map(Value::Int)
                            .unwrap_or_else(|_| Value::Str(str_id(k))),
                        Some(Value::Model(_)) => Value::Model(str_id(k)),
                        _ => {
                            if is_model_value(k) {
                                Value::Model(str_id(k))
                            } else {
                                Value::Str(str_id(k))
                            }
                        }
                    };
                    pairs.push((key_val, json_to_value(v, val_hint)?));
                }
                return make_fcn_from_pairs(pairs).map_err(|e| fail_msg(&e));
            }
            if entries.is_empty() {
                return make_fcn_from_pairs(vec![]).map_err(|e| fail_msg(&e));
            }
            let mut names = Vec::with_capacity(entries.len());
            let mut vals = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                let sid = str_id(k);
                let field_hint = match hint {
                    Some(Value::Record(r)) => r.get(sid),
                    _ => None,
                };
                names.push(sid);
                vals.push(json_to_value(v, field_hint)?);
            }
            Ok(make_record(&names, vals))
        }
    }
}

fn json_to_state(model: &Model, j: &Json, hint: Option<&StateRef>) -> Result<StateRef, String> {
    let Json::Obj(entries) = j else {
        return Err("\"state\" must be a JSON object mapping variable names to values".into());
    };
    let nvars = model.vars.len();
    let mut vals: Vec<Option<Value>> = vec![None; nvars];
    for (k, v) in entries {
        let Some(vi) = model.vars.iter().position(|d| &*name_str(d.name) == k.as_str()) else {
            return Err(format!("unknown variable \"{}\" in state", k));
        };
        let vh = hint.map(|st| st.get(vi));
        vals[vi] = Some(json_to_value(v, vh.as_ref())?);
    }
    let mut out = Vec::with_capacity(nvars);
    for (vi, slot) in vals.into_iter().enumerate() {
        match slot {
            Some(v) => out.push(v),
            None => return Err(format!("missing variable \"{}\" in state", model.vars[vi].name)),
        }
    }
    Ok(StateData::new(out))
}

impl Stepper {
    /// Creates a new stepper owning one `Model` and one `Checker` for the entire session.
    pub fn new(model: Model) -> Result<Stepper, String> {
        Self::new_internal(model, None)
    }

    fn new_with_prints(model: Model, prints: Rc<RefCell<Vec<String>>>) -> Result<Stepper, String> {
        Self::new_internal(model, Some(prints))
    }

    fn new_internal(model: Model, prints: Option<Rc<RefCell<Vec<String>>>>) -> Result<Stepper, String> {
        // Leak Model to obtain &'static Model so Checker<'static> can live inside Stepper
        // with zero unsafe code (matching ARCHITECTURE.md's "One check per process" design).
        let model: &'static Model = Box::leak(Box::new(model));
        let checker = Checker::new(
            model,
            CheckOptions {
                check_deadlock: false,
                record_graph: false,
                lncheck: LnCheck::Off,
                par: None,
                store: None,
                coverage: false,
                analyze: false,
            },
        );
        if let Some(res) = checker.check_assumptions() {
            return Err(res.message.unwrap_or_else(|| "Assumption violated.".into()));
        }
        let raw_inits = if model.inits.is_empty() {
            vec![]
        } else {
            checker.enumerate_init().map_err(|e| fail_msg(&e))?
        };
        let nvars = model.vars.len();
        let mut init_states: Vec<StateRef> = vec![];
        let mut init_buckets: HashMap<u64, Vec<usize>> = HashMap::new();
        for s in raw_inits {
            let mut ok = true;
            for c in &model.constraints {
                if !checker.eval_pred(c, &s, None).map_err(|e| fail_msg(&e))? {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let h = state_hash(nvars, &s);
            let bucket = init_buckets.entry(h).or_default();
            if !bucket.iter().any(|&idx| states_equal(nvars, &init_states[idx], &s)) {
                let idx = init_states.len();
                init_states.push(s);
                bucket.push(idx);
            }
        }
        Ok(Stepper {
            model,
            checker,
            init_states,
            current: None,
            history: vec![],
            cached_enabled: None,
            prints,
        })
    }

    fn parse_index(params: Option<&Json>, max_len: usize) -> Result<usize, String> {
        match params.and_then(|p| p.get("index")) {
            None | Some(Json::Null) => {
                if max_len == 0 {
                    return Err("specification has no initial states".into());
                }
                Ok(0)
            }
            Some(j) => parse_bounded_index(
                j,
                "index",
                max_len,
                Some("specification has no initial states"),
                "initial state",
            ),
        }
    }

    fn compute_enabled(&mut self) -> Result<&[(usize, StateRef)], String> {
        if self.cached_enabled.is_none() {
            let cur = self
                .current
                .clone()
                .ok_or_else(|| "stepper not initialized; call init first".to_string())?;
            let (mut succs, mut acts) = (vec![], vec![]);
            self.checker
                .successors(&cur, &mut succs, &mut acts)
                .map_err(|e| fail_msg(&e))?;
            let nvars = self.model.vars.len();
            let mut transitions: Vec<(usize, StateRef)> = vec![];
            let mut buckets: HashMap<(usize, u64), Vec<usize>> = HashMap::new();
            'next: for (t, ai) in succs.into_iter().zip(acts) {
                for c in &self.model.constraints {
                    if !self.checker.eval_pred(c, &t, None).map_err(|e| fail_msg(&e))? {
                        continue 'next;
                    }
                }
                for c in &self.model.action_constraints {
                    if !self
                        .checker
                        .eval_pred(c, &cur, Some(&t))
                        .map_err(|e| fail_msg(&e))?
                    {
                        continue 'next;
                    }
                }
                let ai_u = ai as usize;
                let h = state_hash(nvars, &t);
                let bucket = buckets.entry((ai_u, h)).or_default();
                if !bucket
                    .iter()
                    .any(|&idx| states_equal(nvars, &transitions[idx].1, &t))
                {
                    let idx = transitions.len();
                    transitions.push((ai_u, t));
                    bucket.push(idx);
                }
            }
            self.cached_enabled = Some(transitions);
        }
        Ok(self.cached_enabled.as_deref().unwrap_or(&[]))
    }

    /// Evaluates every model invariant independently on `state` using the tree-walker.
    fn eval_invariants(&self, state: &StateRef) -> Result<Vec<String>, String> {
        let mut violated = vec![];
        for inv in &self.model.invariants {
            let holds = self
                .checker
                .eval_pred(inv, state, None)
                .map_err(|e| format!("evaluating invariant {} failed: {}", inv.name, fail_msg(&e)))?;
            if !holds {
                violated.push(inv.name.clone());
            }
        }
        Ok(violated)
    }

    pub fn op_init(&mut self, params: Option<&Json>) -> Result<Json, String> {
        let filter_fields: Option<Vec<(usize, &Json)>> = match params.and_then(|p| p.get("filter")) {
            None | Some(Json::Null) => None,
            Some(Json::Obj(entries)) => {
                let mut fields = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let Some(vi) = self.model.vars.iter().position(|d| &*name_str(d.name) == k.as_str()) else {
                        return Err(format!("unknown variable \"{}\" in filter", k));
                    };
                    fields.push((vi, v));
                }
                Some(fields)
            }
            Some(_) => return Err("\"filter\" must be a JSON object".into()),
        };

        let limit = parse_nonneg_usize_opt(params, "limit", DEFAULT_INIT_LIMIT)?;
        let offset = parse_nonneg_usize_opt(params, "offset", 0)?;

        let explicit_idx = match params.and_then(|p| p.get("index")) {
            None | Some(Json::Null) => None,
            Some(j) => Some(parse_bounded_index(
                j,
                "index",
                self.init_states.len(),
                Some("specification has no initial states"),
                "initial state",
            )?),
        };

        if self.init_states.is_empty() {
            return Err("specification has no initial states".into());
        }

        let state_matches = |st: &StateRef| -> bool {
            match &filter_fields {
                None => true,
                Some(fs) => fs.iter().all(|(vi, jv)| json_matches_val(jv, &st.get(*vi))),
            }
        };

        let matching_indices: Vec<usize> = match &filter_fields {
            None => (0..self.init_states.len()).collect(),
            Some(_) => self
                .init_states
                .iter()
                .enumerate()
                .filter_map(|(i, s)| if state_matches(s) { Some(i) } else { None })
                .collect(),
        };

        let idx = match explicit_idx {
            Some(i) => {
                if !state_matches(&self.init_states[i]) {
                    return Err(format!("initial state index {} does not match \"filter\"", i));
                }
                i
            }
            None => {
                if matching_indices.is_empty() {
                    return Err("no initial state matches \"filter\"".into());
                }
                matching_indices[0]
            }
        };

        let chosen = self.init_states[idx].clone();
        self.current = Some(chosen.clone());
        self.history.clear();
        self.history.push((None, chosen));
        self.cached_enabled = None;

        let init_count = self.init_states.len();
        let matched_count = matching_indices.len();
        let init_arr: Vec<Json> = matching_indices
            .iter()
            .skip(offset)
            .take(limit)
            .map(|&i| {
                Json::Obj(vec![
                    ("index".into(), Json::Int(i as i64)),
                    ("state".into(), state_to_json(self.model, &self.init_states[i])),
                ])
            })
            .collect();
        let truncated = offset.saturating_add(init_arr.len()) < matched_count;

        let vars: Vec<Json> = self
            .model
            .vars
            .iter()
            .map(|v| Json::Str(v.name.to_string()))
            .collect();
        let actions: Vec<Json> = self
            .model
            .actions
            .iter()
            .map(|a| Json::Str(format!("{}{}", a.part_name(), a.part_params())))
            .collect();
        let invariants: Vec<Json> = self
            .model
            .invariants
            .iter()
            .map(|p| Json::Str(p.name.clone()))
            .collect();

        Ok(Json::Obj(vec![
            ("initStates".into(), Json::Arr(init_arr)),
            ("initCount".into(), Json::Int(init_count as i64)),
            ("matchedCount".into(), Json::Int(matched_count as i64)),
            ("truncated".into(), Json::Bool(truncated)),
            ("selectedIndex".into(), Json::Int(idx as i64)),
            ("vars".into(), Json::Arr(vars)),
            ("actions".into(), Json::Arr(actions)),
            ("invariants".into(), Json::Arr(invariants)),
        ]))
    }

    pub fn op_enabled(&mut self) -> Result<Json, String> {
        let cur = self
            .current
            .clone()
            .ok_or_else(|| "stepper not initialized; call init first".to_string())?;
        let model = self.model;
        let transitions = self.compute_enabled()?;
        let arr: Vec<Json> = transitions
            .iter()
            .enumerate()
            .map(|(idx, (ai, st))| {
                let a = &model.actions[*ai];
                let mut fields = vec![
                    ("index".into(), Json::Int(idx as i64)),
                    ("action".into(), Json::Str(a.part_name().to_string())),
                ];
                let pvals = a.part_vals();
                if !pvals.is_empty() {
                    fields.push((
                        "params".into(),
                        Json::Arr(pvals.iter().map(|(_, v)| to_json(v)).collect()),
                    ));
                }
                fields.push(("nextState".into(), state_to_json(model, st)));
                Json::Obj(fields)
            })
            .collect();
        Ok(Json::Obj(vec![
            ("state".into(), state_to_json(model, &cur)),
            ("transitions".into(), Json::Arr(arr)),
        ]))
    }

    pub fn op_step(&mut self, params: Option<&Json>) -> Result<Json, String> {
        let Some(p) = params else {
            return Err("step requires params with \"index\" or \"action\"".into());
        };
        let model = self.model;
        let transitions = self.compute_enabled()?.to_vec();

        let chosen = if let Some(idx_j) = p.get("index").filter(|v| !matches!(v, Json::Null)) {
            let idx = parse_bounded_index(idx_j, "index", transitions.len(), None, "transition")?;
            transitions[idx].clone()
        } else if let Some(act_j) = p.get("action").filter(|v| !matches!(v, Json::Null)) {
            let Json::Str(act_name) = act_j else {
                return Err("\"action\" must be a string".into());
            };
            let req_params = p.get("params").filter(|v| !matches!(v, Json::Null));
            let req_state: Option<Vec<(usize, &Json)>> = match p.get("nextState") {
                None | Some(Json::Null) => None,
                Some(Json::Obj(entries)) => {
                    let mut fields = Vec::with_capacity(entries.len());
                    for (k, v) in entries {
                        let Some(vi) = model.vars.iter().position(|d| &*name_str(d.name) == k.as_str()) else {
                            return Err(format!("unknown variable \"{}\" in nextState", k));
                        };
                        fields.push((vi, v));
                    }
                    Some(fields)
                }
                Some(_) => return Err("\"nextState\" must be a JSON object".into()),
            };
            let found = transitions.iter().find(|(ai, st)| {
                let a = &model.actions[*ai];
                let full = format!("{}{}", a.part_name(), a.part_params());
                if a.part_name() != act_name && full != *act_name && a.name != *act_name {
                    return false;
                }
                if let Some(rp) = req_params {
                    if !params_match(rp, a) {
                        return false;
                    }
                }
                if let Some(rs) = &req_state {
                    if !rs.iter().all(|(vi, jv)| json_matches_val(jv, &st.get(*vi))) {
                        return false;
                    }
                }
                true
            });
            match found {
                Some(tr) => tr.clone(),
                None => {
                    return Err(format!(
                        "action \"{}\" is not enabled for the requested transition in the current state",
                        act_name
                    ));
                }
            }
        } else {
            return Err("step requires \"index\" or \"action\"".into());
        };

        let (chosen_ai, chosen_state) = chosen;
        let violated = self.eval_invariants(&chosen_state)?;
        self.current = Some(chosen_state.clone());
        self.history.push((Some(chosen_ai), chosen_state.clone()));
        self.cached_enabled = None;
        let invariants_ok = violated.is_empty();
        let step_num = self.history.len() - 1;
        let a = &model.actions[chosen_ai];

        let mut fields = vec![
            ("ok".into(), Json::Bool(true)),
            ("step".into(), Json::Int(step_num as i64)),
            ("action".into(), Json::Str(a.part_name().to_string())),
        ];
        let pvals = a.part_vals();
        if !pvals.is_empty() {
            fields.push((
                "params".into(),
                Json::Arr(pvals.iter().map(|(_, v)| to_json(v)).collect()),
            ));
        }
        fields.push(("state".into(), state_to_json(model, &chosen_state)));
        fields.push(("invariantsOk".into(), Json::Bool(invariants_ok)));
        fields.push((
            "violatedInvariants".into(),
            Json::Arr(violated.into_iter().map(Json::Str).collect()),
        ));

        Ok(Json::Obj(fields))
    }

    pub fn op_check_invariants(&self, params: Option<&Json>) -> Result<Json, String> {
        let target = match params.and_then(|p| p.get("state")).filter(|v| !matches!(v, Json::Null)) {
            Some(st_json) => {
                let hint = self.current.as_ref().or_else(|| self.init_states.first());
                json_to_state(self.model, st_json, hint)?
            }
            None => self
                .current
                .clone()
                .ok_or_else(|| "stepper not initialized; call init first or supply \"state\"".to_string())?,
        };
        let violated = self.eval_invariants(&target)?;
        Ok(Json::Obj(vec![
            ("ok".into(), Json::Bool(violated.is_empty())),
            (
                "violated".into(),
                Json::Arr(violated.into_iter().map(Json::Str).collect()),
            ),
        ]))
    }

    pub fn op_state(&self) -> Result<Json, String> {
        let step = self.history.len().saturating_sub(1);
        let state = match &self.current {
            Some(s) => state_to_json(self.model, s),
            None => Json::Null,
        };
        Ok(Json::Obj(vec![
            ("step".into(), Json::Int(step as i64)),
            ("state".into(), state),
            ("historyLen".into(), Json::Int(self.history.len() as i64)),
        ]))
    }

    pub fn op_reset(&mut self, params: Option<&Json>) -> Result<Json, String> {
        let idx = Self::parse_index(params, self.init_states.len())?;
        let chosen = self.init_states[idx].clone();
        self.current = Some(chosen.clone());
        self.history.clear();
        self.history.push((None, chosen.clone()));
        self.cached_enabled = None;
        Ok(Json::Obj(vec![
            ("index".into(), Json::Int(idx as i64)),
            ("step".into(), Json::Int(0)),
            ("state".into(), state_to_json(self.model, &chosen)),
        ]))
    }

    pub fn op_trace(&self) -> Result<Json, String> {
        let items: Vec<Json> = self
            .history
            .iter()
            .map(|(act_opt, st)| {
                let mut fields: Vec<(String, Json)> = vec![];
                match act_opt {
                    None => fields.push(("action".into(), Json::Null)),
                    Some(ai) => {
                        let a = &self.model.actions[*ai];
                        fields.push(("action".into(), Json::Str(a.part_name().to_string())));
                        let pvals = a.part_vals();
                        if !pvals.is_empty() {
                            fields.push((
                                "params".into(),
                                Json::Arr(pvals.iter().map(|(_, v)| to_json(v)).collect()),
                            ));
                        }
                    }
                }
                fields.push(("state".into(), state_to_json(self.model, st)));
                Json::Obj(fields)
            })
            .collect();
        Ok(Json::Arr(items))
    }

    /// Processes one JSON-RPC request and returns `(response_json, should_quit)`.
    pub fn handle_json(&mut self, req_text: &str) -> (String, bool) {
        let req = match parse_json(req_text) {
            Ok(v) => v,
            Err(e) => {
                return (
                    err_resp(Json::Null, &format!("invalid JSON request: {}", e.message)),
                    false,
                );
            }
        };
        if !matches!(req, Json::Obj(_)) {
            return (err_resp(Json::Null, "request must be a JSON object"), false);
        }
        let id = req.get("id").cloned().unwrap_or(Json::Null);
        let method = match req.get("method") {
            Some(Json::Str(m)) => m.as_str(),
            _ => return (err_resp(id, "request requires string \"method\""), false),
        };
        let params = req.get("params");

        if method == "quit" {
            let captured = self.drain_prints();
            return (
                ok_resp(id, Json::Obj(vec![("quit".into(), Json::Bool(true))]), captured),
                true,
            );
        }

        let res = match method {
            "init" => self.op_init(params),
            "enabled" => self.op_enabled(),
            "step" => self.op_step(params),
            "checkInvariants" => self.op_check_invariants(params),
            "state" => self.op_state(),
            "reset" => self.op_reset(params),
            "trace" => self.op_trace(),
            other => Err(format!("unknown method \"{}\"", other)),
        };

        let captured = self.drain_prints();
        match res {
            Ok(val) => (ok_resp(id, val, captured), false),
            Err(msg) => (err_resp_with_prints(id, &msg, captured), false),
        }
    }

    fn drain_prints(&self) -> Vec<String> {
        match &self.prints {
            Some(buf) => std::mem::take(&mut *buf.borrow_mut()),
            None => vec![],
        }
    }
}

fn ok_resp(id: Json, result: Json, prints: Vec<String>) -> String {
    let mut fields = vec![
        ("id".into(), id),
        ("ok".into(), Json::Bool(true)),
        ("result".into(), result),
    ];
    if !prints.is_empty() {
        fields.push(("prints".into(), Json::Arr(prints.into_iter().map(Json::Str).collect())));
    }
    Json::Obj(fields).text()
}

fn err_resp_with_prints(id: Json, message: &str, prints: Vec<String>) -> String {
    let mut fields = vec![
        ("id".into(), id),
        ("ok".into(), Json::Bool(false)),
        ("error".into(), Json::Str(message.to_string())),
    ];
    if !prints.is_empty() {
        fields.push(("prints".into(), Json::Arr(prints.into_iter().map(Json::Str).collect())));
    }
    Json::Obj(fields).text()
}

fn err_resp(id: Json, message: &str) -> String {
    err_resp_with_prints(id, message, vec![])
}

pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut config: Option<String> = None;
    let mut spec: Option<String> = None;
    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "-config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => config = Some(v.clone()),
                    None => {
                        host.print(&format!("Error: -config needs a file path\n{}", USAGE));
                        return 1;
                    }
                }
            }
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            _ if a.starts_with('-') => {
                host.print(&format!("Error: unknown option {}\n{}", a, USAGE));
                return 1;
            }
            _ => {
                if spec.is_none() {
                    spec = Some(a.to_string());
                } else {
                    host.print(&format!("Error: unexpected argument {}\n{}", a, USAGE));
                    return 1;
                }
            }
        }
        i += 1;
    }

    let spec = match spec {
        Some(s) => s,
        None => {
            host.print(&format!("Error: Missing input TLA+ module.\n{}", USAGE));
            return 1;
        }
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
    let prints_buf: Rc<RefCell<Vec<String>>> = Rc::new(RefCell::new(vec![]));
    let isolated_host: HostRef = Rc::new(CaptureHost {
        inner: host.clone(),
        prints: prints_buf.clone(),
    });
    let mut libs = vec![dir];
    libs.extend(library_paths.iter().cloned());
    let resolve = file_resolver(isolated_host.clone(), libs, Rc::new(RefCell::new(vec![])));
    let setup: R<Model> = (|| {
        if !host.exists(&cfg_path) {
            return err(
                "config",
                format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path),
            );
        }
        let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
        let cfg = parse_config(&text)?;
        build_model(&root_name, resolve, &cfg, isolated_host.clone())
    })();

    let model = match setup {
        Ok(m) => m,
        Err(e) => {
            let (o, code) = setup_error_json(&e);
            host.print(&format!("{}\n", o));
            return code;
        }
    };

    let mut stepper = match Stepper::new_with_prints(model, prints_buf) {
        Ok(s) => s,
        Err(msg) => {
            host.print(&format!("{}\n", err_resp(Json::Null, &msg)));
            return 1;
        }
    };

    #[cfg(not(target_arch = "wasm32"))]
    {
        use std::io::{BufRead, Write};
        let stdin = std::io::stdin();
        let stdout = std::io::stdout();
        let mut out = stdout.lock();
        let mut line = String::new();
        let mut reader = stdin.lock();
        loop {
            line.clear();
            match reader.read_line(&mut line) {
                Ok(0) => break,
                Ok(_) => {
                    let trimmed = line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let (resp, quit) = stepper.handle_json(trimmed);
                    if writeln!(out, "{}", resp).is_err() {
                        break;
                    }
                    let _ = out.flush();
                    if quit {
                        break;
                    }
                }
                Err(_) => break,
            }
        }
        0
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = &mut stepper;
        host.print("Error: CLI stdin stepper is not available in WebAssembly; use es_stepper_* exports.\n");
        1
    }
}
