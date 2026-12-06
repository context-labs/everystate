//! everystate: a TLA+ model checker (TLC-compatible). The core is free of direct file-system, clock
//! and process access (see `host`), so it also builds for WebAssembly.
//!
//! One check per process: a check frees neither what it parsed nor the string table, whose order the
//! next check in the same process would inherit (ARCHITECTURE.md, "One check per process").
pub mod analyze;
pub mod ast;
pub mod audit;
pub mod bridge;
pub mod bundled;
pub mod cfg;
pub mod checker;
pub mod codec;
pub mod cli;
pub mod community;
pub mod compile;
pub mod conform;
pub mod diff;
pub mod eval;
pub mod explain;
pub mod hashcons;
pub mod host;
pub mod intern;
pub mod lexer;
pub mod liveness;
pub mod model;
pub mod modules;
#[cfg(not(target_arch = "wasm32"))]
pub mod par;
pub mod parser;
pub mod pcal;
pub mod pprint;
pub mod probe;
pub mod schedule;
pub mod simulate;
pub mod stdlib;
pub mod stepcache;
mod stepmemo;
pub mod stepper;
pub mod store;
pub mod tlcstrings;
pub mod tshash;
pub mod value;
pub mod witness;
#[cfg(target_arch = "wasm32")]
pub mod wasm;
