//! Canonical cross-run SQLite state graph and offline graph probing (`everystate probe`).
//!
//! Stores a self-contained, `GLOBAL_STRS`-independent reachable state graph in SQLite
//! (`meta`, `vars`, `actions`, `states`, `edges`) using lossless canonical JSON for TLA+
//! values, and supports offline queries without re-exploring the state space:
//!   - `-stats`: per-variable scalar bounds, distinct counts, set/seq/fcn cardinalities,
//!     graph summary, and dead actions
//!   - `-inv "TLA+ expr"` (repeatable): batch candidate invariant screening with vacuity
//!     detection and shortest BFS counterexample reconstruction from `states.parent`
//!   - `-inductive "TLA+ expr"` (repeatable): 1-step inductiveness checking over the stored
//!     reachable graph (`inductiveOnGraph`: `Init => Inv` and `Inv /\ Next => Inv'` on saved
//!     and frontier states, not universal unreachable-state inductiveness) with concrete CTIs
//!     `(preState, action, postState)`
use crate::ast::{Res, E, K, N};
use crate::cfg::parse_config;
use crate::checker::{CheckOptions, Checker, LnCheck, NoEvents, NO_PARENT};
use crate::cli::{basename, dirname, file_resolver, path_join, path_resolve, setup_error_json, VERSION};
use crate::conform::{parse_json, to_json as conform_to_json, Json};
use crate::eval::{Evaluator, StateData, StateRef};
use crate::host::{timestamp, HostRef};
use crate::intern::{err, model_value, str_id, str_of, Fail, R};
use crate::model::{build_model, Model};
use crate::modules::{leak, level_of, SourceResolver};
use crate::parser::parse_expr_str;
use crate::value::{empty_tuple, fmt, make_fcn_from_pairs, make_record, mk_set, TupleV, Value};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub const SCHEMA_VERSION: &str = "1";

pub const USAGE: &str = concat!(
    "everystate probe - build and query canonical SQLite state graphs\n\n",
    "Usage:\n",
    "  everystate probe --build FILE.db [options] SPEC[.tla]\n",
    "  everystate probe [options] GRAPH.db [SPEC[.tla]]\n\n",
    "Build options:\n",
    "  --build FILE.db        run bounded BFS and write canonical SQLite state graph\n",
    "  -config FILE           TLC configuration file (default: SPEC.cfg)\n",
    "  -max-states N          cap BFS graph states\n",
    "  -max-depth N           cap BFS graph depth\n\n",
    "Query options:\n",
    "  -inv \"TLA+ expr\"       screen a candidate invariant across all saved states (repeatable)\n",
    "  -inductive \"TLA+ expr\" check 1-step inductiveness over the stored reachable graph\n",
    "                         (inductiveOnGraph: Init => Inv and Inv /\\ Next => Inv' on saved and\n",
    "                         frontier states; does NOT prove universal unreachable-state\n",
    "                         inductiveness) (repeatable)\n",
    "  -stats                 compute graph summary, action counts, dead actions, and variable stats\n",
    "  --ignore-digest        skip semantic digest verification when querying a graph with SPEC[.tla]\n",
    "  --force                alias for --ignore-digest\n",
    "  -json                  print a single machine-readable JSON report\n\n",
    "Exit status: 0 success, 1 CLI/feature error, 12 invariant/inductive failure,\n",
    "75 evaluation error, 150 parse/semantic error, 151 config/database error.\n"
);

// ---------------------------------------------------------------------------------------------
// Pure-Rust SHA-256 and canonical semantic digest
// ---------------------------------------------------------------------------------------------

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = String::with_capacity(64);
    for word in h {
        out += &format!("{:08x}", word);
    }
    out
}

fn push_len_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u64).to_be_bytes());
    buf.extend_from_slice(s.as_bytes());
}

/// Computes a canonical SHA-256 semantic digest over loaded module sources, cfg text,
/// checker version, reduction flags, and runtime TLCGet("config") settings.
pub fn compute_semantic_digest(
    model: &Model,
    cfg_text: &str,
    sources: &[(String, String)],
    check_deadlock: bool,
    workers: usize,
    fp: usize,
) -> String {
    let mut buf = Vec::with_capacity(1024);
    push_len_str(&mut buf, "everystate_semantic_digest_v2");
    push_len_str(&mut buf, VERSION);
    push_len_str(&mut buf, &model.root_name);
    push_len_str(&mut buf, cfg_text);
    let flags = format!(
        "symmetry={};view={};cdot={};constraints={};action_constraints={};deadlock={};workers={};fp={}",
        if model.symmetry.is_some() { 1 } else { 0 },
        if model.view.is_some() { 1 } else { 0 },
        if crate::eval::CDOT.load(std::sync::atomic::Ordering::Relaxed) { 1 } else { 0 },
        model.constraints.len(),
        model.action_constraints.len(),
        if check_deadlock { 1 } else { 0 },
        workers,
        fp,
    );
    push_len_str(&mut buf, &flags);
    let mut canon_mods: BTreeMap<&str, &str> = BTreeMap::new();
    for (name, src) in sources {
        canon_mods.insert(name.as_str(), src.as_str());
    }
    buf.extend_from_slice(&(canon_mods.len() as u64).to_be_bytes());
    for (name, src) in canon_mods {
        push_len_str(&mut buf, name);
        push_len_str(&mut buf, src);
    }
    format!("sha256:{}", sha256_hex(&buf))
}

// ---------------------------------------------------------------------------------------------
// Canonical lossless JSON codec for TLA+ Values (GLOBAL_STRS-independent)
// ---------------------------------------------------------------------------------------------

fn fail_msg(e: Box<Fail>) -> String {
    match *e {
        Fail::Tla(t) => t.msg,
        Fail::Check { message, .. } => message,
        Fail::Found => "internal error".into(),
    }
}

fn is_reserved_tag(k: &str) -> bool {
    matches!(k, "$model" | "$set" | "$fcn" | "$rec")
}

/// Encodes a TLA+ `Value` into canonical JSON independent of process-local `GLOBAL_STRS` ids.
///
/// Representation:
/// - `Bool`, `Int`, `Str`, `Tuple` (sequence), plain `Record` -> native JSON bool/int/string/array/object
/// - `Model(m)` -> `{"$model": "m"}`
/// - `Set(S)` -> `{"$set": [...]}` with canonically sorted elements
/// - `Fcn(f)` -> `{"$fcn": [[k, v], ...]}` with canonically sorted key-value pairs
/// - A single-field `Record` whose sole field name is a reserved tag -> `{"$rec": {...}}`
pub fn value_to_json(v: &Value) -> Result<Json, String> {
    match v {
        Value::Bool(b) => Ok(Json::Bool(*b)),
        Value::Int(i) => Ok(Json::Int(*i)),
        Value::Str(s) => Ok(Json::Str(str_of(*s).to_string())),
        Value::Model(s) => Ok(Json::Obj(vec![("$model".to_string(), Json::Str(str_of(*s).to_string()))])),
        Value::Tuple(t) => {
            let mut items = Vec::with_capacity(t.len());
            for x in t.iter() {
                items.push(value_to_json(x)?);
            }
            Ok(Json::Arr(items))
        }
        Value::Record(r) => {
            let mut fields: Vec<(String, Json)> = Vec::with_capacity(r.names.len());
            for (n, x) in r.names.iter().zip(r.vals.iter()) {
                fields.push((str_of(*n).to_string(), value_to_json(x)?));
            }
            fields.sort_by(|a, b| a.0.cmp(&b.0));
            if fields.len() == 1 && is_reserved_tag(&fields[0].0) {
                Ok(Json::Obj(vec![("$rec".to_string(), Json::Obj(fields))]))
            } else {
                Ok(Json::Obj(fields))
            }
        }
        Value::Fcn(f) => {
            let mut pairs: Vec<(String, Json, Json)> = Vec::with_capacity(f.dom.len());
            for (k, x) in f.dom.iter().zip(f.vals.iter()) {
                let kj = value_to_json(k)?;
                let vj = value_to_json(x)?;
                let sort_key = kj.text();
                pairs.push((sort_key, kj, vj));
            }
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            let arr = pairs.into_iter().map(|(_, k, v)| Json::Arr(vec![k, v])).collect();
            Ok(Json::Obj(vec![("$fcn".to_string(), Json::Arr(arr))]))
        }
        Value::Set(s) => {
            let elems = s.elems().map_err(|e| format!("cannot serialize set {}: {}", fmt(v), fail_msg(e)))?;
            let mut items: Vec<(String, Json)> = Vec::with_capacity(elems.len());
            for e in elems {
                let ej = value_to_json(e)?;
                let sort_key = ej.text();
                items.push((sort_key, ej));
            }
            items.sort_by(|a, b| a.0.cmp(&b.0));
            Ok(Json::Obj(vec![("$set".to_string(), Json::Arr(items.into_iter().map(|(_, j)| j).collect()))]))
        }
        Value::Undef => Err("cannot serialize undefined variable value".into()),
        _ => Err(format!("cannot serialize opaque TLA+ value: {}", fmt(v))),
    }
}

fn decode_record(fields: &[(String, Json)]) -> Result<Value, String> {
    if fields.is_empty() {
        return Ok(empty_tuple());
    }
    let mut names = Vec::with_capacity(fields.len());
    let mut vals = Vec::with_capacity(fields.len());
    for (k, v) in fields {
        names.push(str_id(k));
        vals.push(json_to_value(v)?);
    }
    Ok(make_record(&names, vals))
}

/// Decodes canonical JSON back into a TLA+ `Value`, interning strings and model values
/// into the current process's `GLOBAL_STRS` table and restoring canonical Value invariants.
pub fn json_to_value(j: &Json) -> Result<Value, String> {
    match j {
        Json::Bool(b) => Ok(Value::Bool(*b)),
        Json::Int(i) => Ok(Value::Int(*i)),
        Json::Str(s) => Ok(Value::Str(str_id(s))),
        Json::Arr(a) => {
            let mut items = Vec::with_capacity(a.len());
            for x in a {
                items.push(json_to_value(x)?);
            }
            Ok(Value::Tuple(TupleV::rc(items)))
        }
        Json::Obj(o) => {
            if o.len() == 1 {
                match o[0].0.as_str() {
                    "$model" => {
                        return match &o[0].1 {
                            Json::Str(name) => Ok(Value::Model(model_value(name))),
                            _ => Err("invalid $model tag: expected string".into()),
                        };
                    }
                    "$set" => {
                        return match &o[0].1 {
                            Json::Arr(items) => {
                                let mut vals = Vec::with_capacity(items.len());
                                for x in items {
                                    vals.push(json_to_value(x)?);
                                }
                                mk_set(vals).map_err(fail_msg)
                            }
                            _ => Err("invalid $set tag: expected array".into()),
                        };
                    }
                    "$fcn" => {
                        return match &o[0].1 {
                            Json::Arr(entries) => {
                                let mut pairs = Vec::with_capacity(entries.len());
                                for ent in entries {
                                    match ent {
                                        Json::Arr(pair) if pair.len() == 2 => {
                                            pairs.push((json_to_value(&pair[0])?, json_to_value(&pair[1])?));
                                        }
                                        _ => return Err("invalid $fcn entry: expected [key, value] array".into()),
                                    }
                                }
                                make_fcn_from_pairs(pairs).map_err(fail_msg)
                            }
                            _ => Err("invalid $fcn tag: expected array".into()),
                        };
                    }
                    "$rec" => {
                        return match &o[0].1 {
                            Json::Obj(inner) => decode_record(inner),
                            _ => Err("invalid $rec tag: expected object".into()),
                        };
                    }
                    _ => {}
                }
            }
            decode_record(o)
        }
        Json::Null => Err("null is not a valid TLA+ value".into()),
        Json::Num(n) => Err(format!("non-integer JSON number {} is not a valid TLA+ value", n)),
    }
}

/// Serializes a complete state into a canonical JSON object keyed by variable name.
pub fn state_to_json(model: &Model, s: &StateRef) -> Result<Json, String> {
    let mut fields = Vec::with_capacity(model.vars.len());
    for (i, v) in model.vars.iter().enumerate() {
        fields.push((v.name.to_string(), value_to_json(&s.get(i))?));
    }
    Ok(Json::Obj(fields))
}

/// Decodes a canonical state JSON object into an `eval::StateRef` ordered by `var_names`.
pub fn json_to_state(j: &Json, var_names: &[String]) -> Result<StateRef, String> {
    let obj = match j {
        Json::Obj(o) => o,
        _ => return Err("state_json must be a JSON object".into()),
    };
    let mut vals = Vec::with_capacity(var_names.len());
    for name in var_names {
        let jv = obj
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v)
            .ok_or_else(|| format!("state_json is missing variable '{}'", name))?;
        vals.push(json_to_value(jv)?);
    }
    Ok(StateData::new(vals))
}

fn state_to_report_json(model: &Model, s: &StateRef) -> Json {
    let fields = model
        .vars
        .iter()
        .enumerate()
        .map(|(i, v)| (v.name.to_string(), conform_to_json(&s.get(i))))
        .collect();
    Json::Obj(fields)
}

// ---------------------------------------------------------------------------------------------
// Canonical State Graph model (pure Rust, compiles on all targets including wasm32)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct GraphMeta {
    pub schema_version: String,
    pub spec_name: String,
    pub spec_digest: String,
    pub complete: bool,
    pub state_count: usize,
    pub edge_count: usize,
    pub init_count: usize,
    pub created_at: String,
}

#[derive(Clone, Debug)]
pub struct StoredStateRow {
    pub id: u32,
    pub is_init: bool,
    pub expanded: bool,
    pub parent: Option<u32>,
    pub act: Option<u32>,
    pub depth: u32,
    pub state_json: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredEdge {
    pub src: u32,
    pub dst: u32,
    pub act: u32,
}

#[derive(Clone, Debug)]
pub struct StateGraph {
    pub meta: GraphMeta,
    pub vars: Vec<String>,
    pub actions: Vec<String>,
    pub states: Vec<StoredStateRow>,
    pub edges: Vec<StoredEdge>,
}

/// Extracts a self-contained `StateGraph` from a `Checker` that recorded its state graph.
pub fn build_state_graph(
    model: &Model,
    ck: &Checker<'_>,
    completed_cleanly: bool,
    created_at: String,
    spec_digest: String,
) -> Result<StateGraph, String> {
    let n = ck.states.len();
    let recorded_head = ck.head.min(n);
    // When exploration stopped early (not cleanly), the last dequeued state (`head - 1`)
    // may have been interrupted mid-expansion before all of its outgoing transitions were
    // recorded. Mark it conservatively as unexpanded so `-stats` does not count it as
    // terminal and `-inductive` re-expands its successors via `Next`.
    let expanded_limit = if completed_cleanly {
        recorded_head
    } else {
        recorded_head.saturating_sub(1)
    };
    let vars: Vec<String> = model.vars.iter().map(|v| v.name.to_string()).collect();
    let actions: Vec<String> = model
        .actions
        .iter()
        .map(|a| format!("{}{}", a.part_name(), a.part_params()))
        .collect();

    let mut states = Vec::with_capacity(n);
    let mut init_count = 0usize;
    for id in 0..n {
        let p = ck.parent[id];
        let is_init = p == NO_PARENT;
        if is_init {
            init_count += 1;
        }
        let expanded = id < expanded_limit;
        let parent = if is_init { None } else { Some(p) };
        let a = ck.act[id];
        let act = if a >= 0 { Some(a as u32) } else { None };
        let depth = ck.level_of(id).saturating_sub(1);
        let state_json = state_to_json(model, &ck.state_at(id))?.text();
        states.push(StoredStateRow { id: id as u32, is_init, expanded, parent, act, depth, state_json });
    }

    let mut edges: Vec<StoredEdge> = Vec::new();
    for u in 0..recorded_head {
        let tos = ck.steps.to(u);
        let acts = ck.steps.act(u);
        let mut seen: HashSet<(u32, u32)> = HashSet::with_capacity(tos.len());
        for (&v, &ai) in tos.iter().zip(acts.iter()) {
            if seen.insert((v, ai)) {
                edges.push(StoredEdge { src: u as u32, dst: v, act: ai });
            }
        }
    }

    let complete = completed_cleanly && !ck.truncated();
    let meta = GraphMeta {
        schema_version: SCHEMA_VERSION.to_string(),
        spec_name: model.root_name.clone(),
        spec_digest,
        complete,
        state_count: states.len(),
        edge_count: edges.len(),
        init_count,
        created_at,
    };

    Ok(StateGraph { meta, vars, actions, states, edges })
}

// ---------------------------------------------------------------------------------------------
// SQLite persistence (gated under feature = "sqlite")
// ---------------------------------------------------------------------------------------------

#[cfg(feature = "sqlite")]
pub fn save_graph_sqlite(path: &str, graph: &StateGraph) -> Result<(), String> {
    let at = |e: rusqlite::Error| format!("{}: {}", path, e);
    let mut conn = rusqlite::Connection::open(path).map_err(at)?;
    let tx = conn.transaction().map_err(at)?;

    // Ownership guard: refuse to clobber any non-empty SQLite database that lacks
    // Everystate's meta marker (`everystate_schema_version`) or contains foreign tables.
    let existing_tables: Vec<String> = {
        let mut st = tx
            .prepare("SELECT name FROM sqlite_master WHERE type = 'table' AND name NOT LIKE 'sqlite_%'")
            .map_err(at)?;
        let rows = st.query_map([], |r| r.get::<_, String>(0)).map_err(at)?;
        let mut out = Vec::new();
        for r in rows {
            out.push(r.map_err(at)?);
        }
        out
    };
    if !existing_tables.is_empty() {
        const KNOWN_TABLES: [&str; 5] = ["meta", "vars", "actions", "states", "edges"];
        let all_known = existing_tables.iter().all(|t| KNOWN_TABLES.contains(&t.as_str()));
        let has_meta = existing_tables.iter().any(|t| t == "meta");
        let has_marker = if all_known && has_meta {
            tx.query_row(
                "SELECT value FROM meta WHERE key = 'everystate_schema_version'",
                [],
                |r| r.get::<_, String>(0),
            )
            .is_ok()
        } else {
            false
        };
        if !has_marker {
            return Err(format!(
                "{}: refusing to overwrite existing SQLite database that is not an everystate state graph (missing meta.everystate_schema_version)",
                path
            ));
        }
    }

    tx.execute_batch(
        "DROP TABLE IF EXISTS edges;
         DROP TABLE IF EXISTS states;
         DROP TABLE IF EXISTS actions;
         DROP TABLE IF EXISTS vars;
         DROP TABLE IF EXISTS meta;

         CREATE TABLE meta (
             key TEXT PRIMARY KEY,
             value TEXT NOT NULL
         );
         CREATE TABLE vars (
             idx INTEGER PRIMARY KEY,
             name TEXT NOT NULL
         );
         CREATE TABLE actions (
             idx INTEGER PRIMARY KEY,
             name TEXT NOT NULL
         );
         CREATE TABLE states (
             id INTEGER PRIMARY KEY,
             is_init INTEGER NOT NULL,
             expanded INTEGER NOT NULL,
             parent INTEGER,
             act INTEGER,
             depth INTEGER NOT NULL,
             state_json TEXT NOT NULL
         );
         CREATE TABLE edges (
             src INTEGER NOT NULL,
             dst INTEGER NOT NULL,
             act INTEGER NOT NULL
         );",
    )
    .map_err(at)?;

    {
        let mut st = tx.prepare("INSERT INTO meta (key, value) VALUES (?1, ?2)").map_err(at)?;
        let entries: [(&str, String); 9] = [
            ("everystate_schema_version", graph.meta.schema_version.clone()),
            ("schema_version", graph.meta.schema_version.clone()),
            ("spec_name", graph.meta.spec_name.clone()),
            ("spec_digest", graph.meta.spec_digest.clone()),
            ("complete", if graph.meta.complete { "1".into() } else { "0".into() }),
            ("state_count", graph.meta.state_count.to_string()),
            ("edge_count", graph.meta.edge_count.to_string()),
            ("init_count", graph.meta.init_count.to_string()),
            ("created_at", graph.meta.created_at.clone()),
        ];
        for (k, v) in &entries {
            st.execute(rusqlite::params![k, v]).map_err(at)?;
        }
    }

    {
        let mut st = tx.prepare("INSERT INTO vars (idx, name) VALUES (?1, ?2)").map_err(at)?;
        for (idx, name) in graph.vars.iter().enumerate() {
            st.execute(rusqlite::params![idx as i64, name]).map_err(at)?;
        }
    }

    {
        let mut st = tx.prepare("INSERT INTO actions (idx, name) VALUES (?1, ?2)").map_err(at)?;
        for (idx, name) in graph.actions.iter().enumerate() {
            st.execute(rusqlite::params![idx as i64, name]).map_err(at)?;
        }
    }

    {
        let mut st = tx
            .prepare("INSERT INTO states (id, is_init, expanded, parent, act, depth, state_json) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)")
            .map_err(at)?;
        for row in &graph.states {
            st.execute(rusqlite::params![
                row.id as i64,
                if row.is_init { 1i64 } else { 0i64 },
                if row.expanded { 1i64 } else { 0i64 },
                row.parent.map(|x| x as i64),
                row.act.map(|x| x as i64),
                row.depth as i64,
                &row.state_json,
            ])
            .map_err(at)?;
        }
    }

    {
        let mut st = tx.prepare("INSERT INTO edges (src, dst, act) VALUES (?1, ?2, ?3)").map_err(at)?;
        for e in &graph.edges {
            st.execute(rusqlite::params![e.src as i64, e.dst as i64, e.act as i64]).map_err(at)?;
        }
    }

    tx.execute_batch(
        "CREATE INDEX idx_edges_src ON edges(src);
         CREATE INDEX idx_edges_dst ON edges(dst);",
    )
    .map_err(at)?;

    tx.commit().map_err(at)?;
    Ok(())
}

#[cfg(not(feature = "sqlite"))]
pub fn save_graph_sqlite(_path: &str, _graph: &StateGraph) -> Result<(), String> {
    Err("SQLite support is not enabled in this build (rebuild with: cargo build --release --features sqlite)".into())
}

#[cfg(feature = "sqlite")]
pub fn load_graph_sqlite(path: &str) -> Result<StateGraph, String> {
    let at = |e: rusqlite::Error| format!("{}: {}", path, e);
    let conn = rusqlite::Connection::open_with_flags(path, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY).map_err(at)?;

    let mut meta_map: HashMap<String, String> = HashMap::new();
    {
        let mut st = conn.prepare("SELECT key, value FROM meta").map_err(at)?;
        let rows = st
            .query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)))
            .map_err(at)?;
        for r in rows {
            let (k, v) = r.map_err(at)?;
            meta_map.insert(k, v);
        }
    }

    let schema_version = meta_map
        .get("everystate_schema_version")
        .or_else(|| meta_map.get("schema_version"))
        .cloned()
        .ok_or_else(|| format!("{}: missing meta.everystate_schema_version (not a canonical state graph database)", path))?;
    if schema_version != SCHEMA_VERSION {
        return Err(format!("{}: unsupported schema_version '{}' (expected '{}')", path, schema_version, SCHEMA_VERSION));
    }

    let mut vars: Vec<String> = Vec::new();
    {
        let mut st = conn.prepare("SELECT idx, name FROM vars ORDER BY idx ASC").map_err(at)?;
        let rows = st.query_map([], |r| r.get::<_, String>(1)).map_err(at)?;
        for r in rows {
            vars.push(r.map_err(at)?);
        }
    }

    let mut actions: Vec<String> = Vec::new();
    {
        let mut st = conn.prepare("SELECT idx, name FROM actions ORDER BY idx ASC").map_err(at)?;
        let rows = st.query_map([], |r| r.get::<_, String>(1)).map_err(at)?;
        for r in rows {
            actions.push(r.map_err(at)?);
        }
    }

    let has_expanded_col = {
        let mut st = conn.prepare("PRAGMA table_info(states)").map_err(at)?;
        let rows = st.query_map([], |r| r.get::<_, String>(1)).map_err(at)?;
        let mut found = false;
        for r in rows {
            if r.map_err(at)? == "expanded" {
                found = true;
            }
        }
        found
    };

    let mut states: Vec<StoredStateRow> = Vec::new();
    {
        let sql = if has_expanded_col {
            "SELECT id, is_init, expanded, parent, act, depth, state_json FROM states ORDER BY id ASC"
        } else {
            "SELECT id, is_init, 1, parent, act, depth, state_json FROM states ORDER BY id ASC"
        };
        let mut st = conn.prepare(sql).map_err(at)?;
        let rows = st
            .query_map([], |r| {
                let id: i64 = r.get(0)?;
                let is_init: i64 = r.get(1)?;
                let expanded: i64 = r.get(2)?;
                let parent: Option<i64> = r.get(3)?;
                let act: Option<i64> = r.get(4)?;
                let depth: i64 = r.get(5)?;
                let state_json: String = r.get(6)?;
                Ok(StoredStateRow {
                    id: id as u32,
                    is_init: is_init != 0,
                    expanded: expanded != 0,
                    parent: parent.map(|x| x as u32),
                    act: act.map(|x| x as u32),
                    depth: depth as u32,
                    state_json,
                })
            })
            .map_err(at)?;
        for r in rows {
            states.push(r.map_err(at)?);
        }
    }

    let mut edges: Vec<StoredEdge> = Vec::new();
    {
        let mut st = conn.prepare("SELECT src, dst, act FROM edges").map_err(at)?;
        let rows = st
            .query_map([], |r| {
                Ok(StoredEdge {
                    src: r.get::<_, i64>(0)? as u32,
                    dst: r.get::<_, i64>(1)? as u32,
                    act: r.get::<_, i64>(2)? as u32,
                })
            })
            .map_err(at)?;
        for r in rows {
            edges.push(r.map_err(at)?);
        }
    }

    let init_count = meta_map
        .get("init_count")
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or_else(|| states.iter().filter(|s| s.is_init).count());
    let state_count = meta_map
        .get("state_count")
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(states.len());
    let edge_count = meta_map
        .get("edge_count")
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(edges.len());

    let meta = GraphMeta {
        schema_version,
        spec_name: meta_map.get("spec_name").cloned().unwrap_or_default(),
        spec_digest: meta_map.get("spec_digest").cloned().unwrap_or_default(),
        complete: meta_map.get("complete").map(|v| v == "1").unwrap_or(false),
        state_count,
        edge_count,
        init_count,
        created_at: meta_map.get("created_at").cloned().unwrap_or_default(),
    };

    Ok(StateGraph { meta, vars, actions, states, edges })
}

#[cfg(not(feature = "sqlite"))]
pub fn load_graph_sqlite(_path: &str) -> Result<StateGraph, String> {
    Err("SQLite support is not enabled in this build (rebuild with: cargo build --release --features sqlite)".into())
}

/// Saves the graph recorded by a `Checker` to `path` (used by `everystate -save-graph FILE.db`).
pub fn save_checker_graph(
    model: &Model,
    ck: &Checker<'_>,
    completed_cleanly: bool,
    spec_digest: String,
    path: &str,
    host: &HostRef,
) -> Result<GraphMeta, String> {
    if !cfg!(feature = "sqlite") {
        return Err("SQLite support is not enabled in this build (rebuild with: cargo build --release --features sqlite)".into());
    }
    let graph = build_state_graph(model, ck, completed_cleanly, timestamp(host.now_ms()), spec_digest)?;
    host.make_parent(path);
    save_graph_sqlite(path, &graph)?;
    Ok(graph.meta)
}

// ---------------------------------------------------------------------------------------------
// Graph statistics (`-stats`)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct VarStats {
    pub name: String,
    pub distinct_values: usize,
    pub int_min: Option<i64>,
    pub int_max: Option<i64>,
    pub max_set_cardinality: Option<usize>,
    pub max_seq_cardinality: Option<usize>,
    pub max_fcn_cardinality: Option<usize>,
    pub value_kinds: Vec<&'static str>,
}

#[derive(Clone, Debug)]
pub struct ActionStats {
    pub idx: usize,
    pub name: String,
    pub transitions: usize,
    pub dead: bool,
}

#[derive(Clone, Debug)]
pub struct GraphStats {
    pub meta: GraphMeta,
    pub max_depth: u32,
    pub expanded_state_count: usize,
    pub frontier_state_count: usize,
    pub terminal_state_count: usize,
    pub actions: Vec<ActionStats>,
    pub dead_actions: Vec<String>,
    pub variables: Vec<VarStats>,
}

fn classify_and_update(v: &Json, int_min: &mut Option<i64>, int_max: &mut Option<i64>, max_set: &mut Option<usize>, max_seq: &mut Option<usize>, max_fcn: &mut Option<usize>, kinds: &mut BTreeSet<&'static str>) {
    match v {
        Json::Bool(_) => {
            kinds.insert("bool");
        }
        Json::Int(i) => {
            kinds.insert("int");
            *int_min = Some(int_min.map_or(*i, |m| m.min(*i)));
            *int_max = Some(int_max.map_or(*i, |m| m.max(*i)));
        }
        Json::Str(_) => {
            kinds.insert("str");
        }
        Json::Arr(a) => {
            kinds.insert("seq");
            *max_seq = Some(max_seq.map_or(a.len(), |m| m.max(a.len())));
        }
        Json::Obj(o) => {
            if o.len() == 1 {
                match o[0].0.as_str() {
                    "$model" => {
                        kinds.insert("model");
                        return;
                    }
                    "$set" => {
                        kinds.insert("set");
                        if let Json::Arr(items) = &o[0].1 {
                            *max_set = Some(max_set.map_or(items.len(), |m| m.max(items.len())));
                        }
                        return;
                    }
                    "$fcn" => {
                        kinds.insert("fcn");
                        if let Json::Arr(entries) = &o[0].1 {
                            *max_fcn = Some(max_fcn.map_or(entries.len(), |m| m.max(entries.len())));
                        }
                        return;
                    }
                    "$rec" => {
                        kinds.insert("record");
                        if let Json::Obj(inner) = &o[0].1 {
                            *max_fcn = Some(max_fcn.map_or(inner.len(), |m| m.max(inner.len())));
                        }
                        return;
                    }
                    _ => {}
                }
            }
            kinds.insert("record");
            *max_fcn = Some(max_fcn.map_or(o.len(), |m| m.max(o.len())));
        }
        Json::Null => {
            kinds.insert("null");
        }
        Json::Num(_) => {
            kinds.insert("num");
        }
    }
}

pub fn compute_stats(graph: &StateGraph) -> Result<GraphStats, String> {
    let max_depth = graph.states.iter().map(|s| s.depth).max().unwrap_or(0);

    let mut out_deg: HashMap<u32, usize> = HashMap::with_capacity(graph.states.len());
    let mut act_counts = vec![0usize; graph.actions.len()];
    for e in &graph.edges {
        *out_deg.entry(e.src).or_insert(0) += 1;
        if (e.act as usize) < act_counts.len() {
            act_counts[e.act as usize] += 1;
        }
    }
    let expanded_state_count = graph.states.iter().filter(|s| s.expanded).count();
    let frontier_state_count = graph.states.len().saturating_sub(expanded_state_count);
    let terminal_state_count = graph
        .states
        .iter()
        .filter(|s| s.expanded && out_deg.get(&s.id).copied().unwrap_or(0) == 0)
        .count();

    let mut actions = Vec::with_capacity(graph.actions.len());
    let mut dead_actions = Vec::new();
    for (idx, name) in graph.actions.iter().enumerate() {
        let transitions = act_counts[idx];
        let dead = transitions == 0;
        if dead {
            dead_actions.push(name.clone());
        }
        actions.push(ActionStats { idx, name: name.clone(), transitions, dead });
    }

    let nvars = graph.vars.len();
    let var_index: HashMap<&str, usize> = graph.vars.iter().enumerate().map(|(i, n)| (n.as_str(), i)).collect();
    let mut distinct: Vec<HashSet<String>> = vec![HashSet::new(); nvars];
    let mut int_min: Vec<Option<i64>> = vec![None; nvars];
    let mut int_max: Vec<Option<i64>> = vec![None; nvars];
    let mut max_set: Vec<Option<usize>> = vec![None; nvars];
    let mut max_seq: Vec<Option<usize>> = vec![None; nvars];
    let mut max_fcn: Vec<Option<usize>> = vec![None; nvars];
    let mut kinds: Vec<BTreeSet<&'static str>> = vec![BTreeSet::new(); nvars];

    for row in &graph.states {
        let j = parse_json(&row.state_json).map_err(|e| format!("state {}: invalid state_json: {}", row.id, e.message))?;
        let obj = match j {
            Json::Obj(o) => o,
            _ => return Err(format!("state {}: state_json must be a JSON object", row.id)),
        };
        for (k, v) in &obj {
            if let Some(&vi) = var_index.get(k.as_str()) {
                distinct[vi].insert(v.text());
                classify_and_update(v, &mut int_min[vi], &mut int_max[vi], &mut max_set[vi], &mut max_seq[vi], &mut max_fcn[vi], &mut kinds[vi]);
            }
        }
    }

    let mut variables = Vec::with_capacity(nvars);
    for (i, name) in graph.vars.iter().enumerate() {
        variables.push(VarStats {
            name: name.clone(),
            distinct_values: distinct[i].len(),
            int_min: int_min[i],
            int_max: int_max[i],
            max_set_cardinality: max_set[i],
            max_seq_cardinality: max_seq[i],
            max_fcn_cardinality: max_fcn[i],
            value_kinds: kinds[i].iter().copied().collect(),
        });
    }

    Ok(GraphStats {
        meta: graph.meta.clone(),
        max_depth,
        expanded_state_count,
        frontier_state_count,
        terminal_state_count,
        actions,
        dead_actions,
        variables,
    })
}

// ---------------------------------------------------------------------------------------------
// Expression parsing & evaluation helpers
// ---------------------------------------------------------------------------------------------

fn parse_and_resolve_pred(model: &mut Model, expr: &str) -> Result<N, Box<Fail>> {
    let parsed = parse_expr_str(expr, &model.root_name)?;
    let node: N = leak(parsed);
    model.loader.resolve_expr(node, &model.root)?;
    let lvl = level_of(node);
    if lvl >= 2 {
        return err("semantic", format!("Expression '{}' has level {} (action/temporal); expected a state predicate (level <= 1).", expr, lvl));
    }
    Ok(node)
}

fn eval_bool_on(ev: &Evaluator, e: N, s: &StateRef) -> R<bool> {
    ev.set_state(s, None);
    ev.init_mode.set(false);
    ev.prime_depth.set(0);
    ev.call_depth.set(0);
    ev.n_assigned.set(0);
    ev.eval_bool(e, &None)
}

/// Unwraps a chain of zero-argument, non-instantiated definitions to inspect top-level structure
/// (e.g., `MyInv == P => Q`) for vacuity analysis.
fn unwrap_zero_arg_def(mut n: N) -> N {
    let mut seen: Vec<*const crate::ast::Node> = Vec::new();
    loop {
        if seen.contains(&(n as *const _)) {
            return n;
        }
        seen.push(n as *const _);
        if let E::App { args, r, .. } = &n.e {
            if args.is_empty() {
                if let Res::Def(d) = r.get() {
                    let d = d.resolved();
                    if d.params.is_empty() && d.inst.is_none() && d.builtin.get().is_none() {
                        if let Some(body) = d.body.get() {
                            n = body;
                            continue;
                        }
                    }
                }
            }
        }
        return n;
    }
}

/// Decodes all states in `graph` into `StateRef`s aligned with `model.vars`.
pub fn decode_graph_states(model: &Model, graph: &StateGraph) -> Result<Vec<StateRef>, String> {
    let model_vars: Vec<String> = model.vars.iter().map(|v| v.name.to_string()).collect();
    let db_set: BTreeSet<&str> = graph.vars.iter().map(|s| s.as_str()).collect();
    let spec_set: BTreeSet<&str> = model_vars.iter().map(|s| s.as_str()).collect();
    if db_set != spec_set {
        return Err(format!(
            "state graph variables {:?} do not match spec {} variables {:?}",
            graph.vars, model.root_name, model_vars
        ));
    }
    let mut out = Vec::with_capacity(graph.states.len());
    for row in &graph.states {
        let j = parse_json(&row.state_json).map_err(|e| format!("state {}: invalid state_json: {}", row.id, e.message))?;
        out.push(json_to_state(&j, &model_vars).map_err(|e| format!("state {}: {}", row.id, e))?);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// Shortest BFS counterexample reconstruction from `states.parent` / `states.act`
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct TraceStepOut {
    pub state_id: u32,
    pub depth: u32,
    pub action: Option<String>,
    pub state_json: Json,
}

pub fn reconstruct_trace(
    model: &Model,
    graph: &StateGraph,
    states: &[StateRef],
    id_to_idx: &HashMap<u32, usize>,
    target_idx: usize,
) -> Result<Vec<TraceStepOut>, String> {
    let mut trace = Vec::new();
    let mut cur_idx = target_idx;
    let mut visited = HashSet::new();
    loop {
        if !visited.insert(cur_idx) {
            return Err("cycle detected in states.parent chain".into());
        }
        let row = &graph.states[cur_idx];
        let action = row.act.map(|ai| {
            graph
                .actions
                .get(ai as usize)
                .cloned()
                .unwrap_or_else(|| format!("action#{}", ai))
        });
        trace.push(TraceStepOut {
            state_id: row.id,
            depth: row.depth,
            action,
            state_json: state_to_report_json(model, &states[cur_idx]),
        });
        match row.parent {
            None => break,
            Some(pid) => {
                cur_idx = *id_to_idx
                    .get(&pid)
                    .ok_or_else(|| format!("state {} references missing parent {}", row.id, pid))?;
            }
        }
    }
    trace.reverse();
    Ok(trace)
}

// ---------------------------------------------------------------------------------------------
// Batch candidate invariant screening (`-inv`)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct InvResult {
    pub expr: String,
    pub holds: bool,
    pub states_checked: usize,
    pub violation_count: usize,
    pub vacuous: bool,
    pub vacuity_reason: Option<String>,
    pub counterexample: Option<Vec<TraceStepOut>>,
}

pub fn screen_invariants(
    model: &mut Model,
    graph: &StateGraph,
    states: &[StateRef],
    exprs: &[String],
) -> Result<Vec<InvResult>, Box<Fail>> {
    let mut parsed_nodes: Vec<N> = Vec::with_capacity(exprs.len());
    for expr in exprs {
        parsed_nodes.push(parse_and_resolve_pred(model, expr)?);
    }

    let id_to_idx: HashMap<u32, usize> = graph.states.iter().enumerate().map(|(i, s)| (s.id, i)).collect();
    let ev = model.ev;
    let mut results = Vec::with_capacity(exprs.len());

    for (expr, &node) in exprs.iter().zip(parsed_nodes.iter()) {
        let lvl = level_of(node);
        let unwrapped = unwrap_zero_arg_def(node);
        let imp_parts = match &unwrapped.e {
            E::Op(K::Imp, args) if args.len() == 2 => Some((&args[0], &args[1])),
            _ => None,
        };
        let forall_dom = match &unwrapped.e {
            E::Quant { forall: true, bounds, .. } if bounds.len() == 1 => bounds[0].set.as_deref(),
            _ => None,
        };

        let mut violation_count = 0usize;
        let mut best_violation: Option<(u32, u32, usize)> = None; // (depth, state_id, idx)
        let mut ant_true_count = 0usize;
        let mut nonempty_dom_count = 0usize;

        for (idx, st) in states.iter().enumerate() {
            if let Some(dom) = forall_dom {
                ev.set_state(st, None);
                ev.init_mode.set(false);
                ev.prime_depth.set(0);
                ev.call_depth.set(0);
                ev.n_assigned.set(0);
                if let Ok(s) = ev.eval_set(dom, &None) {
                    if s.size().map_or(true, |sz| sz > 0) {
                        nonempty_dom_count += 1;
                    }
                }
            }

            let ok = if let Some((ant, cons)) = imp_parts {
                if eval_bool_on(ev, ant, st)? {
                    ant_true_count += 1;
                    eval_bool_on(ev, cons, st)?
                } else {
                    true
                }
            } else {
                eval_bool_on(ev, node, st)?
            };

            if !ok {
                violation_count += 1;
                let row = &graph.states[idx];
                let cand = (row.depth, row.id, idx);
                if best_violation.is_none() || cand < best_violation.unwrap() {
                    best_violation = Some(cand);
                }
            }
        }

        let states_checked = states.len();
        let holds = violation_count == 0;
        let (vacuous, vacuity_reason) = if states_checked == 0 {
            (true, Some("state graph has 0 states".to_string()))
        } else if lvl == 0 {
            (true, Some("expression is constant (reads no state variables)".to_string()))
        } else if imp_parts.is_some() && ant_true_count == 0 {
            (true, Some("implication antecedent was never true".to_string()))
        } else if forall_dom.is_some() && nonempty_dom_count == 0 {
            (true, Some("universal quantifier domain was always empty".to_string()))
        } else {
            (false, None)
        };

        let counterexample = match best_violation {
            Some((_, _, idx)) => Some(
                reconstruct_trace(model, graph, states, &id_to_idx, idx)
                    .map_err(|m| Box::new(Fail::Check { status: "error", message: m }))?,
            ),
            None => None,
        };

        results.push(InvResult {
            expr: expr.clone(),
            holds,
            states_checked,
            violation_count,
            vacuous,
            vacuity_reason,
            counterexample,
        });
    }

    Ok(results)
}

// ---------------------------------------------------------------------------------------------
// 1-step inductiveness checking (`-inductive`)
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct FailingInit {
    pub state_id: u32,
    pub state: Json,
}

#[derive(Clone, Debug)]
pub struct Cti {
    pub pre_state_id: u32,
    pub post_state_id: Option<u32>,
    pub action: String,
    pub pre_state: Json,
    pub post_state: Json,
}

#[derive(Clone, Debug)]
pub struct InductiveResult {
    pub expr: String,
    pub holds_on_init: bool,
    pub holds_on_reachable: bool,
    pub consecution_on_graph: bool,
    pub inductive_on_graph: bool,
    pub graph_complete: bool,
    pub states_checked: usize,
    pub edges_checked: usize,
    pub reachable_violations: usize,
    pub consecution_violations: usize,
    pub failing_init: Option<FailingInit>,
    pub cti: Option<Cti>,
}

pub fn check_inductive(
    model: &mut Model,
    graph: &StateGraph,
    states: &[StateRef],
    exprs: &[String],
) -> Result<Vec<InductiveResult>, Box<Fail>> {
    let mut parsed_nodes: Vec<N> = Vec::with_capacity(exprs.len());
    for expr in exprs {
        parsed_nodes.push(parse_and_resolve_pred(model, expr)?);
    }

    let id_to_idx: HashMap<u32, usize> = graph.states.iter().enumerate().map(|(i, s)| (s.id, i)).collect();

    // Create a lightweight Checker (no BFS) only when we need to evaluate `Next` on unexpanded states.
    let need_next_eval =
        !graph.meta.complete || graph.states.iter().any(|s| !s.expanded) || model.view.is_some() || model.symmetry.is_some();
    let next_checker = if need_next_eval {
        Some(Checker::new(
            model,
            CheckOptions {
                check_deadlock: model.ev.stats.check_deadlock.get(),
                record_graph: false,
                lncheck: LnCheck::Off,
                par: None,
                store: None,
                coverage: false,
                analyze: false,
            },
        ))
    } else {
        None
    };

    let ev = model.ev;
    let mut results = Vec::with_capacity(exprs.len());

    for (expr, &node) in exprs.iter().zip(parsed_nodes.iter()) {
        let mut holds_at = Vec::with_capacity(states.len());
        let mut holds_on_init = true;
        let mut failing_init: Option<FailingInit> = None;
        let mut reachable_violations = 0usize;

        for (idx, st) in states.iter().enumerate() {
            let h = eval_bool_on(ev, node, st)?;
            holds_at.push(h);
            if !h {
                reachable_violations += 1;
                if graph.states[idx].is_init && holds_on_init {
                    holds_on_init = false;
                    failing_init = Some(FailingInit {
                        state_id: graph.states[idx].id,
                        state: state_to_report_json(model, st),
                    });
                }
            }
        }

        let mut edges_checked = 0usize;
        let mut consecution_violations = 0usize;
        let mut cti: Option<Cti> = None;

        // 1. Check all saved transitions (src -act-> dst) where Inv(src) holds.
        for e in &graph.edges {
            let (Some(&si), Some(&di)) = (id_to_idx.get(&e.src), id_to_idx.get(&e.dst)) else {
                continue;
            };
            if !holds_at[si] {
                continue;
            }
            edges_checked += 1;
            if !holds_at[di] {
                consecution_violations += 1;
                if cti.is_none() {
                    let action = graph
                        .actions
                        .get(e.act as usize)
                        .cloned()
                        .unwrap_or_else(|| format!("action#{}", e.act));
                    cti = Some(Cti {
                        pre_state_id: e.src,
                        post_state_id: Some(e.dst),
                        action,
                        pre_state: state_to_report_json(model, &states[si]),
                        post_state: state_to_report_json(model, &states[di]),
                    });
                }
            }
        }

        // 2. If the graph is truncated (or uses VIEW/SYMMETRY), also evaluate `Next` on states
        // satisfying Inv that lack recorded outgoing edges so frontier violations are caught.
        if let Some(ck) = &next_checker {
            let mut succs: Vec<StateRef> = Vec::new();
            let mut acts: Vec<u32> = Vec::new();
            for (si, st) in states.iter().enumerate() {
                if !holds_at[si] {
                    continue;
                }
                if graph.states[si].expanded && model.view.is_none() && model.symmetry.is_none() {
                    continue;
                }
                succs.clear();
                acts.clear();
                ck.successors_for_actions(st, &model.actions, &mut succs, &mut acts)?;
                for (nxt, &ai) in succs.iter().zip(acts.iter()) {
                    let mut allowed = true;
                    for ac in &model.action_constraints {
                        if !ck.eval_pred(ac, st, Some(nxt))? {
                            allowed = false;
                            break;
                        }
                    }
                    if allowed {
                        for c in &model.constraints {
                            if !ck.eval_pred(c, nxt, None)? {
                                allowed = false;
                                break;
                            }
                        }
                    }
                    if !allowed {
                        continue;
                    }
                    edges_checked += 1;
                    if !eval_bool_on(ev, node, nxt)? {
                        consecution_violations += 1;
                        if cti.is_none() {
                            let a = &model.actions[ai as usize];
                            let action = format!("{}{}", a.part_name(), a.part_params());
                            cti = Some(Cti {
                                pre_state_id: graph.states[si].id,
                                post_state_id: None,
                                action,
                                pre_state: state_to_report_json(model, st),
                                post_state: state_to_report_json(model, nxt),
                            });
                        }
                    }
                }
            }
        }

        let holds_on_reachable = reachable_violations == 0;
        let consecution_on_graph = consecution_violations == 0;
        let inductive_on_graph = holds_on_init && consecution_on_graph;

        results.push(InductiveResult {
            expr: expr.clone(),
            holds_on_init,
            holds_on_reachable,
            consecution_on_graph,
            inductive_on_graph,
            graph_complete: graph.meta.complete,
            states_checked: states.len(),
            edges_checked,
            reachable_violations,
            consecution_violations,
            failing_init,
            cti,
        });
    }

    Ok(results)
}

// ---------------------------------------------------------------------------------------------
// Report formatting (JSON and human-readable text)
// ---------------------------------------------------------------------------------------------

fn opt_i64_json(v: Option<i64>) -> Json {
    match v {
        Some(x) => Json::Int(x),
        None => Json::Null,
    }
}

fn opt_usize_json(v: Option<usize>) -> Json {
    match v {
        Some(x) => Json::Int(x as i64),
        None => Json::Null,
    }
}

fn stats_to_json(stats: &GraphStats) -> Json {
    let actions = stats
        .actions
        .iter()
        .map(|a| {
            Json::Obj(vec![
                ("idx".into(), Json::Int(a.idx as i64)),
                ("name".into(), Json::Str(a.name.clone())),
                ("transitions".into(), Json::Int(a.transitions as i64)),
                ("dead".into(), Json::Bool(a.dead)),
            ])
        })
        .collect();
    let dead_actions = stats.dead_actions.iter().map(|s| Json::Str(s.clone())).collect();
    let variables = stats
        .variables
        .iter()
        .map(|v| {
            Json::Obj(vec![
                ("name".into(), Json::Str(v.name.clone())),
                ("distinctValues".into(), Json::Int(v.distinct_values as i64)),
                ("intMin".into(), opt_i64_json(v.int_min)),
                ("intMax".into(), opt_i64_json(v.int_max)),
                ("maxSetCardinality".into(), opt_usize_json(v.max_set_cardinality)),
                ("maxSeqCardinality".into(), opt_usize_json(v.max_seq_cardinality)),
                ("maxFcnCardinality".into(), opt_usize_json(v.max_fcn_cardinality)),
                ("valueKinds".into(), Json::Arr(v.value_kinds.iter().map(|k| Json::Str((*k).into())).collect())),
            ])
        })
        .collect();
    Json::Obj(vec![
        ("schemaVersion".into(), Json::Str(stats.meta.schema_version.clone())),
        ("specName".into(), Json::Str(stats.meta.spec_name.clone())),
        ("specDigest".into(), Json::Str(stats.meta.spec_digest.clone())),
        ("complete".into(), Json::Bool(stats.meta.complete)),
        ("createdAt".into(), Json::Str(stats.meta.created_at.clone())),
        ("stateCount".into(), Json::Int(stats.meta.state_count as i64)),
        ("expandedStateCount".into(), Json::Int(stats.expanded_state_count as i64)),
        ("frontierStateCount".into(), Json::Int(stats.frontier_state_count as i64)),
        ("initCount".into(), Json::Int(stats.meta.init_count as i64)),
        ("edgeCount".into(), Json::Int(stats.meta.edge_count as i64)),
        ("maxDepth".into(), Json::Int(stats.max_depth as i64)),
        ("terminalStateCount".into(), Json::Int(stats.terminal_state_count as i64)),
        ("actionCount".into(), Json::Int(stats.actions.len() as i64)),
        ("actions".into(), Json::Arr(actions)),
        ("deadActions".into(), Json::Arr(dead_actions)),
        ("variables".into(), Json::Arr(variables)),
    ])
}

fn inv_to_json(r: &InvResult) -> Json {
    let mut fields = vec![
        ("expr".into(), Json::Str(r.expr.clone())),
        ("holds".into(), Json::Bool(r.holds)),
        ("statesChecked".into(), Json::Int(r.states_checked as i64)),
        ("violationCount".into(), Json::Int(r.violation_count as i64)),
        ("vacuous".into(), Json::Bool(r.vacuous)),
    ];
    if let Some(reason) = &r.vacuity_reason {
        fields.push(("vacuityReason".into(), Json::Str(reason.clone())));
    }
    if let Some(tr) = &r.counterexample {
        let steps = tr
            .iter()
            .map(|s| {
                Json::Obj(vec![
                    ("stateId".into(), Json::Int(s.state_id as i64)),
                    ("depth".into(), Json::Int(s.depth as i64)),
                    (
                        "action".into(),
                        match &s.action {
                            Some(a) => Json::Str(a.clone()),
                            None => Json::Null,
                        },
                    ),
                    ("state".into(), s.state_json.clone()),
                ])
            })
            .collect();
        fields.push(("counterexample".into(), Json::Arr(steps)));
    }
    Json::Obj(fields)
}

fn ind_to_json(r: &InductiveResult) -> Json {
    let mut fields = vec![
        ("expr".into(), Json::Str(r.expr.clone())),
        ("holdsOnInit".into(), Json::Bool(r.holds_on_init)),
        ("holdsOnReachable".into(), Json::Bool(r.holds_on_reachable)),
        ("consecutionOnGraph".into(), Json::Bool(r.consecution_on_graph)),
        ("inductiveOnGraph".into(), Json::Bool(r.inductive_on_graph)),
        ("graphComplete".into(), Json::Bool(r.graph_complete)),
        ("statesChecked".into(), Json::Int(r.states_checked as i64)),
        ("edgesChecked".into(), Json::Int(r.edges_checked as i64)),
        ("reachableViolations".into(), Json::Int(r.reachable_violations as i64)),
        ("consecutionViolations".into(), Json::Int(r.consecution_violations as i64)),
    ];
    if let Some(fi) = &r.failing_init {
        fields.push((
            "failingInit".into(),
            Json::Obj(vec![
                ("stateId".into(), Json::Int(fi.state_id as i64)),
                ("state".into(), fi.state.clone()),
            ]),
        ));
    }
    if let Some(cti) = &r.cti {
        fields.push((
            "cti".into(),
            Json::Obj(vec![
                ("preStateId".into(), Json::Int(cti.pre_state_id as i64)),
                (
                    "postStateId".into(),
                    match cti.post_state_id {
                        Some(id) => Json::Int(id as i64),
                        None => Json::Null,
                    },
                ),
                ("action".into(), Json::Str(cti.action.clone())),
                ("preState".into(), cti.pre_state.clone()),
                ("postState".into(), cti.post_state.clone()),
            ]),
        ));
    }
    Json::Obj(fields)
}

fn format_text_report(
    db_path: &str,
    built: bool,
    meta: &GraphMeta,
    stats: Option<&GraphStats>,
    invs: &[InvResult],
    inds: &[InductiveResult],
) -> String {
    let mut out = String::new();
    if built {
        out += &format!(
            "Saved state graph to {} (spec={}, states={}, init={}, edges={}, complete={}).\n",
            db_path, meta.spec_name, meta.state_count, meta.init_count, meta.edge_count, meta.complete
        );
    }
    if let Some(s) = stats {
        out += &format!(
            "Graph: {} (spec={}, schema={}, complete={})\n",
            db_path, s.meta.spec_name, s.meta.schema_version, s.meta.complete
        );
        out += &format!(
            "  States: {} (init: {}, expanded: {}, frontier: {}, terminal: {}, max depth: {})\n",
            s.meta.state_count,
            s.meta.init_count,
            s.expanded_state_count,
            s.frontier_state_count,
            s.terminal_state_count,
            s.max_depth
        );
        out += &format!("  Edges: {}\n", s.meta.edge_count);
        out += &format!("  Actions ({}):\n", s.actions.len());
        for a in &s.actions {
            let tag = if a.dead { " [DEAD]" } else { "" };
            out += &format!("    {}: {} transitions{}\n", a.name, a.transitions, tag);
        }
        out += &format!("  Variables ({}):\n", s.variables.len());
        for v in &s.variables {
            let mut details = vec![format!("distinct={}", v.distinct_values)];
            if let (Some(lo), Some(hi)) = (v.int_min, v.int_max) {
                details.push(format!("int=[{}..{}]", lo, hi));
            }
            if let Some(ms) = v.max_set_cardinality {
                details.push(format!("maxSet={}", ms));
            }
            if let Some(ms) = v.max_seq_cardinality {
                details.push(format!("maxSeq={}", ms));
            }
            if let Some(mf) = v.max_fcn_cardinality {
                details.push(format!("maxFcn={}", mf));
            }
            out += &format!("    {}: {}\n", v.name, details.join(", "));
        }
    }
    for r in invs {
        let verdict = if r.holds { "HOLDS" } else { "VIOLATED" };
        let vac = if r.vacuous {
            format!(" [VACUOUS: {}]", r.vacuity_reason.as_deref().unwrap_or("vacuous"))
        } else {
            String::new()
        };
        out += &format!(
            "Invariant [{}]: {} (checked={}, violations={}){}\n",
            verdict, r.expr, r.states_checked, r.violation_count, vac
        );
        if let Some(tr) = &r.counterexample {
            out += &format!("  Shortest counterexample ({} states):\n", tr.len());
            for (i, step) in tr.iter().enumerate() {
                let act = step.action.as_deref().unwrap_or("<Init>");
                out += &format!("    {}. [id={} depth={}] {} -> {}\n", i + 1, step.state_id, step.depth, act, step.state_json.text());
            }
        }
    }
    for r in inds {
        let verdict = if r.inductive_on_graph { "INDUCTIVE" } else { "NOT INDUCTIVE" };
        out += &format!(
            "Inductive [{}]: {} (init={}, reachable={}, consecution={}, edgesChecked={})\n",
            verdict, r.expr, r.holds_on_init, r.holds_on_reachable, r.consecution_on_graph, r.edges_checked
        );
        if let Some(fi) = &r.failing_init {
            out += &format!("  Failing initial state (id={}): {}\n", fi.state_id, fi.state.text());
        }
        if let Some(cti) = &r.cti {
            out += &format!(
                "  CTI: {} --[{}]--> {}\n",
                cti.pre_state.text(),
                cti.action,
                cti.post_state.text()
            );
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------
// CLI driver (`everystate probe ...`)
// ---------------------------------------------------------------------------------------------

fn load_model(
    spec: &str,
    config: Option<&str>,
    host: &HostRef,
    library_paths: &[String],
    deadlock: bool,
    workers: usize,
    fp: usize,
) -> R<(Model, String, bool)> {
    let spec_path = if spec.ends_with(".tla") { spec.to_string() } else { format!("{}.tla", spec) };
    let dir = dirname(&path_resolve(&host.cwd(), &spec_path));
    let root_name = basename(&spec_path, ".tla").to_string();
    let mut cfg_path = config.map(|s| s.to_string()).unwrap_or_else(|| format!("{}.cfg", root_name));
    if !cfg_path.ends_with(".cfg") && !host.exists(&cfg_path) && !host.exists(&path_join(&dir, &cfg_path)) {
        cfg_path.push_str(".cfg");
    }
    if !host.exists(&cfg_path) || config.is_none() {
        let in_dir = path_join(&dir, &cfg_path);
        if host.exists(&in_dir) {
            cfg_path = in_dir;
        }
    }
    if !host.exists(&cfg_path) {
        return err("config", format!("TLC encountered the following error reading the configuration file {}:\nFile not found.", cfg_path));
    }
    let mut libs = vec![dir];
    libs.extend(library_paths.iter().cloned());
    let base_resolve = file_resolver(host.clone(), libs, Rc::new(RefCell::new(vec![])));
    let sources: Rc<RefCell<Vec<(String, String)>>> = Rc::new(RefCell::new(vec![]));
    let sources_cap = sources.clone();
    let resolve: SourceResolver = Box::new(move |name: &str| {
        let text = base_resolve(name);
        if let Some(t) = &text {
            sources_cap.borrow_mut().push((name.to_string(), t.clone()));
        }
        text
    });
    let text = String::from_utf8_lossy(&host.read_file(&cfg_path).unwrap_or_default()).into_owned();
    let cfg = parse_config(&text)?;
    let model = build_model(&root_name, resolve, &cfg, host.clone())?;
    let effective_deadlock = deadlock && model.check_deadlock;
    model.ev.stats.check_deadlock.set(effective_deadlock);
    let digest = compute_semantic_digest(&model, &text, &sources.borrow(), effective_deadlock, workers, fp);
    Ok((model, digest, effective_deadlock))
}

fn emit_error(host: &HostRef, json: bool, msg: &str, code: i32) -> i32 {
    if json {
        let o = Json::Obj(vec![("status".into(), Json::Str("error".into())), ("message".into(), Json::Str(msg.into()))]);
        host.print(&format!("{}\n", o.text()));
    } else {
        host.print(&format!("Error: {}\n", msg));
    }
    code
}

pub fn run_cli(argv: &[String], host: HostRef, library_paths: &[String]) -> i32 {
    let mut build_db: Option<String> = None;
    let mut config: Option<String> = None;
    let mut max_states: Option<usize> = None;
    let mut max_depth: Option<u32> = None;
    let mut invs: Vec<String> = Vec::new();
    let mut inds: Vec<String> = Vec::new();
    let mut want_stats = false;
    let mut ignore_digest = false;
    let mut deadlock = true;
    let mut workers: usize = 1;
    let mut fp: usize = 0;
    let mut json = false;
    let mut positionals: Vec<String> = Vec::new();
    crate::eval::CDOT.store(false, std::sync::atomic::Ordering::Relaxed);
    crate::eval::WORKERS.store(1, std::sync::atomic::Ordering::Relaxed);
    crate::community::FP_INDEX.store(0, std::sync::atomic::Ordering::Relaxed);

    let mut i = 0;
    while i < argv.len() {
        let a = argv[i].as_str();
        match a {
            "-h" | "-help" | "--help" => {
                host.print(USAGE);
                return 0;
            }
            "--build" | "-build" => {
                i += 1;
                match argv.get(i) {
                    Some(v) if !v.is_empty() => build_db = Some(v.clone()),
                    _ => return emit_error(&host, json, "expect FILE.db for --build option", 1),
                }
            }
            "-config" | "--config" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => config = Some(v.clone()),
                    None => return emit_error(&host, json, "expect FILE for -config option", 1),
                }
            }
            "-max-states" | "--max-states" => {
                i += 1;
                match argv.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(0) => max_states = None,
                    Some(n) => max_states = Some(n),
                    None => return emit_error(&host, json, "expect nonnegative integer for -max-states", 1),
                }
            }
            "-max-depth" | "--max-depth" => {
                i += 1;
                match argv.get(i).and_then(|s| s.parse::<u32>().ok()) {
                    Some(n) => max_depth = Some(n),
                    None => return emit_error(&host, json, "expect nonnegative integer for -max-depth", 1),
                }
            }
            "-inv" | "--inv" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => invs.push(v.clone()),
                    None => return emit_error(&host, json, "expect TLA+ expression for -inv option", 1),
                }
            }
            "-inductive" | "--inductive" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => inds.push(v.clone()),
                    None => return emit_error(&host, json, "expect TLA+ expression for -inductive option", 1),
                }
            }
            "-stats" | "--stats" => want_stats = true,
            "-deadlock" | "--deadlock" => deadlock = false,
            "-cdot" | "--cdot" => crate::eval::CDOT.store(true, std::sync::atomic::Ordering::Relaxed),
            "-workers" | "--workers" => {
                i += 1;
                match argv.get(i).and_then(|s| s.parse::<usize>().ok()).filter(|&n| n >= 1) {
                    Some(n) => workers = n,
                    None => return emit_error(&host, json, "expect positive integer for -workers option", 1),
                }
            }
            "-fp" | "--fp" => {
                i += 1;
                match argv.get(i).and_then(|s| s.parse::<usize>().ok()).filter(|&n| n <= 130) {
                    Some(n) => fp = n,
                    None => return emit_error(&host, json, "expect integer 0..130 for -fp option", 1),
                }
            }
            "--force" | "-force" | "--ignore-digest" | "-ignore-digest" => ignore_digest = true,
            "-json" | "--json" => json = true,
            _ if a.starts_with('-') => {
                return emit_error(&host, json, &format!("unrecognized option: {}", a), 1);
            }
            _ => positionals.push(a.to_string()),
        }
        i += 1;
    }

    if !cfg!(feature = "sqlite") {
        return emit_error(
            &host,
            json,
            "everystate probe requires a build with the sqlite feature (rebuild with: cargo build --release --features sqlite)",
            1,
        );
    }

    let (db_path, spec_opt, built_mode) = if let Some(db) = build_db {
        if positionals.len() != 1 {
            return emit_error(&host, json, "usage: everystate probe --build FILE.db [options] SPEC[.tla]", 1);
        }
        (db, Some(positionals[0].clone()), true)
    } else {
        match positionals.len() {
            1 => (positionals[0].clone(), None, false),
            2 => (positionals[0].clone(), Some(positionals[1].clone()), false),
            _ => return emit_error(&host, json, "usage: everystate probe [options] GRAPH.db [SPEC[.tla]]", 1),
        }
    };

    let has_queries = want_stats || !invs.is_empty() || !inds.is_empty();
    let want_stats = if !built_mode && !has_queries { true } else { want_stats };
    let need_spec = built_mode || !invs.is_empty() || !inds.is_empty() || spec_opt.is_some();

    crate::eval::WORKERS.store(workers, std::sync::atomic::Ordering::Relaxed);
    crate::community::FP_INDEX.store(fp, std::sync::atomic::Ordering::Relaxed);

    let mut model_opt: Option<Model> = None;
    let mut expected_digest: Option<String> = None;
    let mut effective_deadlock = deadlock;
    if need_spec {
        let spec = match &spec_opt {
            Some(s) => s,
            None => return emit_error(&host, json, "SPEC[.tla] is required for --build, -inv, and -inductive", 1),
        };
        match load_model(spec, config.as_deref(), &host, library_paths, deadlock, workers, fp) {
            Ok((m, digest, eff_deadlock)) => {
                model_opt = Some(m);
                expected_digest = Some(digest);
                effective_deadlock = eff_deadlock;
            }
            Err(e) => {
                if json {
                    let (o, code) = setup_error_json(&e);
                    host.print(&format!("{}\n", o));
                    return code;
                }
                let code = setup_error_json(&e).1;
                host.print(&format!("Error: {}\n", fail_msg(e)));
                return code;
            }
        }
    }

    // Build mode: run bounded BFS with keep_real_steps and persist atomically to SQLite.
    let graph = if built_mode {
        let model = model_opt.as_ref().unwrap();
        let digest = expected_digest.clone().unwrap_or_default();
        let mut ck = Checker::new(
            model,
            CheckOptions {
                check_deadlock: effective_deadlock,
                record_graph: true,
                lncheck: LnCheck::Off,
                par: None,
                store: None,
                coverage: false,
                analyze: false,
            },
        );
        ck.set_limits(max_states, max_depth);
        ck.skip_invariants();
        ck.collect_violations();
        ck.keep_real_steps();
        let mut ev = NoEvents;
        let check_res = ck.run(&mut ev);
        if check_res.status != "ok" {
            let msg = check_res
                .message
                .unwrap_or_else(|| format!("graph build stopped with status {}", check_res.status));
            return emit_error(&host, json, &msg, 75);
        }
        let g = match build_state_graph(model, &ck, true, timestamp(host.now_ms()), digest) {
            Ok(g) => g,
            Err(e) => return emit_error(&host, json, &e, 151),
        };
        host.make_parent(&db_path);
        if let Err(e) = save_graph_sqlite(&db_path, &g) {
            return emit_error(&host, json, &e, 151);
        }
        g
    } else {
        let g = match load_graph_sqlite(&db_path) {
            Ok(g) => g,
            Err(e) => return emit_error(&host, json, &e, 151),
        };
        if !ignore_digest {
            if let Some(exp) = &expected_digest {
                if g.meta.spec_digest.is_empty() {
                    return emit_error(
                        &host,
                        json,
                        &format!(
                            "{}: graph metadata is missing spec_digest; rebuild the graph or pass --ignore-digest / --force",
                            db_path
                        ),
                        151,
                    );
                }
                if &g.meta.spec_digest != exp {
                    return emit_error(
                        &host,
                        json,
                        &format!(
                            "{}: stale or mismatched state graph: semantic digest mismatch (graph={}, spec={}); rebuild the graph or pass --ignore-digest / --force",
                            db_path, g.meta.spec_digest, exp
                        ),
                        151,
                    );
                }
            }
        }
        g
    };

    let stats_res = if want_stats {
        match compute_stats(&graph) {
            Ok(s) => Some(s),
            Err(e) => return emit_error(&host, json, &e, 151),
        }
    } else {
        None
    };

    let mut inv_results: Vec<InvResult> = Vec::new();
    let mut ind_results: Vec<InductiveResult> = Vec::new();

    if !invs.is_empty() || !inds.is_empty() {
        let model = model_opt.as_mut().unwrap();
        let decoded_states = match decode_graph_states(model, &graph) {
            Ok(s) => s,
            Err(e) => return emit_error(&host, json, &e, 151),
        };
        if !invs.is_empty() {
            match screen_invariants(model, &graph, &decoded_states, &invs) {
                Ok(r) => inv_results = r,
                Err(e) => {
                    let code = match &*e {
                        Fail::Tla(t) if t.kind == "parse" || t.kind == "semantic" => 150,
                        _ => 75,
                    };
                    return emit_error(&host, json, &fail_msg(e), code);
                }
            }
        }
        if !inds.is_empty() {
            match check_inductive(model, &graph, &decoded_states, &inds) {
                Ok(r) => ind_results = r,
                Err(e) => {
                    let code = match &*e {
                        Fail::Tla(t) if t.kind == "parse" || t.kind == "semantic" => 150,
                        _ => 75,
                    };
                    return emit_error(&host, json, &fail_msg(e), code);
                }
            }
        }
    }

    let any_failed = inv_results.iter().any(|r| !r.holds) || ind_results.iter().any(|r| !r.inductive_on_graph);
    let exit_code = if any_failed { 12 } else { 0 };

    if json {
        let mut root_fields = vec![
            ("status".into(), Json::Str(if any_failed { "violated" } else { "ok" }.into())),
            ("db".into(), Json::Str(db_path.clone())),
            ("specName".into(), Json::Str(graph.meta.spec_name.clone())),
            ("specDigest".into(), Json::Str(graph.meta.spec_digest.clone())),
            ("schemaVersion".into(), Json::Str(graph.meta.schema_version.clone())),
            ("complete".into(), Json::Bool(graph.meta.complete)),
            ("stateCount".into(), Json::Int(graph.meta.state_count as i64)),
            ("initCount".into(), Json::Int(graph.meta.init_count as i64)),
            ("edgeCount".into(), Json::Int(graph.meta.edge_count as i64)),
        ];
        if built_mode {
            root_fields.push(("built".into(), Json::Bool(true)));
        }
        if let Some(s) = &stats_res {
            root_fields.push(("stats".into(), stats_to_json(s)));
        }
        if !inv_results.is_empty() {
            root_fields.push(("invariants".into(), Json::Arr(inv_results.iter().map(inv_to_json).collect())));
        }
        if !ind_results.is_empty() {
            root_fields.push(("inductive".into(), Json::Arr(ind_results.iter().map(ind_to_json).collect())));
        }
        let report = Json::Obj(root_fields);
        host.print(&format!("{}\n", report.text()));
    } else {
        let text = format_text_report(&db_path, built_mode, &graph.meta, stats_res.as_ref(), &inv_results, &ind_results);
        host.print(&text);
    }

    exit_code
}

// ---------------------------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::val_eq;

    #[test]
    fn canonical_json_roundtrip_all_value_types() {
        let m1 = Value::Model(model_value("m1"));
        let m2 = Value::Model(model_value("m2"));
        let s_str = Value::Str(str_id("m1")); // same spelling as model value m1, must remain distinct
        let rec = make_record(
            &[str_id("b"), str_id("a")],
            vec![Value::Int(2), Value::Bool(true)],
        );
        let rec_reserved = make_record(&[str_id("$set")], vec![Value::Int(99)]);
        let tuple = Value::Tuple(TupleV::rc(vec![Value::Int(1), Value::Str(str_id("hi")), m1.clone()]));
        let empty_seq = empty_tuple();
        let set = mk_set(vec![Value::Int(3), Value::Int(1), Value::Int(2)]).unwrap();
        let empty_set = mk_set(vec![]).unwrap();
        let fcn_int = make_fcn_from_pairs(vec![(Value::Int(0), Value::Str(str_id("zero"))), (Value::Int(2), Value::Str(str_id("two")))]).unwrap();
        let fcn_model = make_fcn_from_pairs(vec![(m1.clone(), set.clone()), (m2.clone(), empty_set.clone())]).unwrap();
        let fcn_tuple = make_fcn_from_pairs(vec![(tuple.clone(), rec.clone())]).unwrap();

        let samples = vec![
            Value::Bool(true),
            Value::Bool(false),
            Value::Int(-42),
            Value::Int(0),
            s_str.clone(),
            m1.clone(),
            rec,
            rec_reserved,
            tuple,
            empty_seq.clone(),
            set,
            empty_set.clone(),
            fcn_int,
            fcn_model,
            fcn_tuple,
        ];

        for v in &samples {
            let j = value_to_json(v).expect("encode");
            let txt = j.text();
            let parsed = parse_json(&txt).expect("parse");
            let back = json_to_value(&parsed).expect("decode");
            assert!(val_eq(v, &back).unwrap(), "roundtrip mismatch for {}: json={}", fmt(v), txt);
        }

        // Verify Model("m1") and Str("m1") do not collide after roundtrip
        let j_str = value_to_json(&s_str).unwrap().text();
        let j_mod = value_to_json(&m1).unwrap().text();
        assert_ne!(j_str, j_mod);
        let back_str = json_to_value(&parse_json(&j_str).unwrap()).unwrap();
        let back_mod = json_to_value(&parse_json(&j_mod).unwrap()).unwrap();
        assert!(!val_eq(&back_str, &back_mod).unwrap());

        // Verify empty sequence <<>> and empty set {} do not collide after roundtrip
        let j_seq = value_to_json(&empty_seq).unwrap().text();
        let j_set = value_to_json(&empty_set).unwrap().text();
        assert_ne!(j_seq, j_set);
        let back_seq = json_to_value(&parse_json(&j_seq).unwrap()).unwrap();
        let back_set = json_to_value(&parse_json(&j_set).unwrap()).unwrap();
        assert!(matches!(back_seq, Value::Tuple(_)));
        assert!(matches!(back_set, Value::Set(_)));
    }

    #[test]
    fn compute_stats_on_in_memory_graph() {
        let graph = StateGraph {
            meta: GraphMeta {
                schema_version: SCHEMA_VERSION.into(),
                spec_name: "Demo".into(),
                spec_digest: "sha256:test".into(),
                complete: true,
                state_count: 3,
                edge_count: 2,
                init_count: 1,
                created_at: "2026-01-01 00:00:00".into(),
            },
            vars: vec!["x".into(), "s".into(), "q".into()],
            actions: vec!["Inc".into(), "Dead".into()],
            states: vec![
                StoredStateRow { id: 0, is_init: true, expanded: true, parent: None, act: None, depth: 0, state_json: r#"{"x":0,"s":{"$set":[]},"q":[]}"#.into() },
                StoredStateRow { id: 1, is_init: false, expanded: true, parent: Some(0), act: Some(0), depth: 1, state_json: r#"{"x":1,"s":{"$set":[1]},"q":["a"]}"#.into() },
                StoredStateRow { id: 2, is_init: false, expanded: true, parent: Some(1), act: Some(0), depth: 2, state_json: r#"{"x":5,"s":{"$set":[1,2,3]},"q":["a","b"]}"#.into() },
            ],
            edges: vec![
                StoredEdge { src: 0, dst: 1, act: 0 },
                StoredEdge { src: 1, dst: 2, act: 0 },
            ],
        };
        let st = compute_stats(&graph).unwrap();
        assert_eq!(st.max_depth, 2);
        assert_eq!(st.terminal_state_count, 1);
        assert_eq!(st.dead_actions, vec!["Dead".to_string()]);
        assert_eq!(st.variables[0].int_min, Some(0));
        assert_eq!(st.variables[0].int_max, Some(5));
        assert_eq!(st.variables[0].distinct_values, 3);
        assert_eq!(st.variables[1].max_set_cardinality, Some(3));
        assert_eq!(st.variables[2].max_seq_cardinality, Some(2));
    }

    #[cfg(feature = "sqlite")]
    #[test]
    fn sqlite_graph_save_and_load_roundtrip() {
        let tmp = std::env::temp_dir().join(format!("everystate-probe-unit-{}.db", std::process::id()));
        let path = tmp.to_string_lossy().into_owned();
        let graph = StateGraph {
            meta: GraphMeta {
                schema_version: SCHEMA_VERSION.into(),
                spec_name: "RoundTrip".into(),
                spec_digest: "sha256:roundtrip".into(),
                complete: true,
                state_count: 2,
                edge_count: 1,
                init_count: 1,
                created_at: "2026-01-01 00:00:00".into(),
            },
            vars: vec!["x".into()],
            actions: vec!["Step".into()],
            states: vec![
                StoredStateRow { id: 0, is_init: true, expanded: true, parent: None, act: None, depth: 0, state_json: r#"{"x":0}"#.into() },
                StoredStateRow { id: 1, is_init: false, expanded: false, parent: Some(0), act: Some(0), depth: 1, state_json: r#"{"x":1}"#.into() },
            ],
            edges: vec![StoredEdge { src: 0, dst: 1, act: 0 }],
        };
        save_graph_sqlite(&path, &graph).expect("save");
        // Overwriting an existing DB works atomically.
        save_graph_sqlite(&path, &graph).expect("overwrite");
        let loaded = load_graph_sqlite(&path).expect("load");
        assert_eq!(loaded.meta.spec_name, "RoundTrip");
        assert_eq!(loaded.meta.complete, true);
        assert_eq!(loaded.meta.state_count, 2);
        assert_eq!(loaded.meta.edge_count, 1);
        assert_eq!(loaded.meta.init_count, 1);
        assert_eq!(loaded.vars, vec!["x"]);
        assert_eq!(loaded.actions, vec!["Step"]);
        assert_eq!(loaded.states.len(), 2);
        assert_eq!(loaded.states[0].is_init, true);
        assert_eq!(loaded.states[0].parent, None);
        assert_eq!(loaded.states[1].parent, Some(0));
        assert_eq!(loaded.states[1].act, Some(0));
        assert_eq!(loaded.edges, vec![StoredEdge { src: 0, dst: 1, act: 0 }]);
        let _ = std::fs::remove_file(&tmp);
    }
}
