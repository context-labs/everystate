# Architecture

everystate is a model checker for TLA+ that behaves like TLC: the same command line, the same output,
the same state counts. This document is for someone who has to change it. It says what each part does,
which parts must agree with each other, and which rules are easy to break. Everything here describes the
code as it is; when you change the code, change this file in the same commit.

The reference for behaviour is Java TLC. `docs/TLC_NOTES.md` records what TLC does, read from its source,
with file and line; the source comments cite it as "TLC_NOTES".

## The pipeline

```
Spec.tla, Spec.cfg
   │  lexer.rs            characters -> tokens
   │  parser.rs           tokens -> ast.rs trees (leaked: every node is &'static)
   │  modules.rs          EXTENDS / INSTANCE, symbol tables, name resolution, levels
   │  cfg.rs              the .cfg file
   ▼  model.rs            root module + configuration -> Model
Model: variables, initial predicates, actions (Next split up), invariants, constraints,
       properties, symmetry, view, alias
   │
   ├─ checker.rs          exhaustive breadth-first search (one thread)
   │    └ par.rs          the same search on several threads (-workers N)
   ├─ liveness.rs         temporal properties, on the state graph the search recorded
   ├─ simulate.rs         -simulate, -generate: random behaviours
<<<<<<< HEAD
   ├─ analyze.rs          -analyze / analyze-sweep: sub-branch probes, vacuity, variable liveness, static checks
   ├─ conform.rs          `everystate conform`: is a recorded trace a behaviour of the spec? (+ -coverage-out)
   ├─ bridge.rs           `everystate bridge`: 3-way join of spec analysis, @code/-map anchors, trace-cov, and LCOV
||||||| d506c50
   ├─ conform.rs          `everystate conform`: is a recorded trace a behaviour of the spec?
=======
   ├─ conform.rs          `everystate conform`: is a recorded trace a behaviour of the spec?
   ├─ audit.rs            `everystate audit`: multi-trace test suite auditing, coverage, witnesses, mutation
<<<<<<< HEAD
   └─ probe.rs            `everystate probe` / `-save-graph`: canonical SQLite state graph, offline probing, stats
||||||| d506c50
>>>>>>> origin/main
   └─ audit.rs            `everystate audit`: multi-trace test suite auditing, coverage, witnesses, mutation
=======
<<<<<<< HEAD
   └─ explain.rs          `everystate explain` + `-difftrace`: structural diffs, COI slicing, causal pivot, shrinking
||||||| d506c50
   └─ audit.rs            `everystate audit`: multi-trace test suite auditing, coverage, witnesses, mutation
=======
<<<<<<< HEAD
   └─ diff.rs             `everystate diff`: semantic spec diff across isolated checks
||||||| d506c50
   └─ audit.rs            `everystate audit`: multi-trace test suite auditing, coverage, witnesses, mutation
=======
<<<<<<< HEAD
   ├─ schedule.rs         `everystate schedule`: deterministic DST interleaving and fault schedule export
   └─ stepper.rs          `everystate stepper` + WASM stepper: live stateful JSON-RPC oracle
||||||| d506c50
   └─ audit.rs            `everystate audit`: multi-trace test suite auditing, coverage, witnesses, mutation
=======
   └─ witness.rs          `everystate witness`: targeted reachability, fault-minimizing 0-1 BFS, covering suites
>>>>>>> origin/main
>>>>>>> origin/main
>>>>>>> origin/main
>>>>>>> origin/main

eval.rs (tree-walker), compile.rs (compiled plans), stepcache.rs: how successors and predicates are computed
value.rs, intern.rs: values and strings          stdlib.rs, community.rs: operators implemented in Rust
hashcons.rs: one node and a small id per distinct value, which the step cache and the search work on
codec.rs: states as bytes          store.rs: the state store (states in SQLite instead of memory)
pcal/: the PlusCal translator (independent of all of the above)
cli.rs, main.rs: the command; wasm.rs, wasm/: the WebAssembly build; bin/everystate.mjs: the npm launcher
```

`liveness::model_check` is the entry point for a normal run: it builds a `Checker`, normalises the
temporal formulas first (so errors in them are reported before the search), runs the search, checks
liveness on the recorded graph if there are temporal properties (during the search too, see "Liveness
checking"), then, after a run without a violation, the POSTCONDITIONs. After a violation they are
evaluated by whoever reports it (see "Trace, CounterExample and the postconditions").

The core never touches files, the clock or processes directly. It asks a `Host` (`host.rs`), so the same
code runs natively (`NativeHost`) and as WebAssembly.

Almost everything is single-threaded by construction: values are `Rc`, the syntax tree carries `Cell` and
`RefCell` caches, and there is one `Evaluator` per thread (`eval::ev()`, a leaked thread-local). The main
thread runs the checker on a 1 GB stack (`main.rs`) because deeply recursive TLA+ definitions recurse in
the evaluator; `eval::check_stack` turns exhaustion into TLC's stack overflow message.

## One check per process

The engine is written for a process that runs one check and ends. Three things rest on that:

- **What is parsed is never freed.** Modules, definitions, the operators of the standard modules and the
  evaluator are leaked (`modules::leak`, `Box::leak`), so that everything can hold `&'static` references
  to them. Values hold them too (a lazy function, an operator passed as an argument and a filtered set
  keep their expression and context), and so do `Model`, `Checker` and the traces of a `CheckResult`,
  which the public functions return. There is therefore no point at which the engine could free them by
  itself: it would need the caller's promise that nothing of an earlier check is used again. A worker
  thread leaves its model and checker behind as well (`par.rs`, `forget`). A check of
  `skills/formal-verification/example/Charge.tla` leaves 60 kB, a check of 340,000 states with four
  workers 33 MB.
- **The string table belongs to the process** (`intern.rs`, `GLOBAL_STRS`) and is never emptied. A second
  check in the same process inherits the order of the first one's strings (see "String order"), so
  `CHOOSE` can pick another element and the verdict can differ from that of a process of its own;
  `test/wasm.test.ts` has two specifications where it would.
- **Some settings are process-wide**: `eval::CDOT`, `cli::TLC_2_19_NAMES` and `intern::ANY_TYPED` stay
  set once they are set, `eval::WORKERS` and `community::FP_INDEX` are those of the last run, and the
  names of the model values made (`intern::MODEL_VALUES`, which `FromCBOR` looks a name up in) only grow.

The command is one process per check. From JavaScript, every call gets a new WebAssembly instance
(`wasm/everystate.mjs`, `instantiate`): its own memory and tables, all gone when the instance is
collected. `test/wasm.test.ts` checks that no instance is used twice and that memory does not grow over
a few hundred checks. Using an instance again would save its cost (about 10 ms per call in Node, 2 ms
in Bun) and bring back the first two points. A native program that runs several checks in one process
has all three; each check should get a process of its own. To change that, a check needs an owner for
the string table and the settings as well as for the memory.

## Source files

| file | owns |
|---|---|
| `src/main.rs` | The binary: picks the Java stand-in when called as `everystate java ...`, starts the big-stack thread, installs mimalloc (`Alloc`: a block whose alignment mimalloc gives anyway is asked for with `mi_malloc`, about half the instructions of the entry point the crate uses for every block). |
| `src/lib.rs` | Module list. `par` is native only, `wasm` is wasm32 only. |
| `src/cli.rs` | TLC's command line and output: flags, banner, progress, traces (`-difftrace` structural deltas), `-tool` framing, `-dump`, `-save-graph`, `-json`, `-analyze` flags, the `java ... tlc2.TLC` / `tla2sany.xml.XMLExporter` / `pcal.trans` stand-ins. Dispatches the `conform`, `audit`, `witness`, `analyze-sweep`, `bridge`, `explain`, `diff`, `probe`, `schedule`, `stepper`, and `pcal` subcommands. |
| `src/host.rs` | The `Host` trait (files, environment, processes, printing, clock), `NullHost` and `NativeHost`. |
| `src/lexer.rs` | Tokens for one source file. |
| `src/parser.rs` | Recursive descent with precedence climbing and column-sensitive junction lists. Reports SANY's precedence conflicts. Proofs are parsed and dropped. A label is not a node: it is recorded on the node it labels (`Node::wraps`). Nor are parentheses: an expression keeps its own position inside them and where the outermost one opens (`Node::paren`), and an expression whose first operand is in parentheses begins at that parenthesis, as in SANY (TLC locates the action `(A) /\ B` there). |
| `src/ast.rs` | `Node` / `E`: the expression tree. Nodes carry caches filled later (resolution, level, interned string id). |
| `src/modules.rs` | `Loader`: reads the modules in SANY's order (`parse_ahead`), loads them (files, bundled modules, built-in modules), builds symbol tables, resolves every name to a `Decl` or `Def`, computes levels (`level_of`: 0 constant, 1 state, 2 action, 3 temporal). Subexpression selectors are resolved here (`sub_def`). |
| `src/bundled.rs` | Generated by `scripts/export-lib.mjs`: the TLA+ sources of `lib/*.tla` (CommunityModules, TLAPS) compiled into the binary. |
| `src/cfg.rs` | Parser for TLC configuration files. |
| `src/model.rs` | `build_model`: applies the configuration to the root module (constants, overrides, SPECIFICATION / INIT / NEXT, properties), splits `Next` into actions as TLC does, orders the variables as TLC does. |
| `src/value.rs` | `Value`, sets (explicit and symbolic), comparison, equality, hashing (`value_word`, `Hasher`), TLC's print format. |
| `src/hashcons.rs` | Hash-consing: one node per distinct value in a per-thread table, and a dense id for it (Booleans and small integers are immediate ids); the word and shape of a value by id; letting go of a node whose id stays (`release`). See "Value ids". |
| `src/intern.rs` | Interned names and strings (see "String order"), the error types (`Fail`, `R<T>`), the worker-thread "impure" flag. |
| `src/eval.rs` | The tree-walking evaluator and enumerator: `eval`, `enumerate`, ENABLED, lazy values. The reference semantics. |
| `src/compile.rs` | Actions, invariants and state constraints compiled to closures; the step cache's recording and its on/off policy. |
| `src/stepcache.rs` | The step cache: its set-associative table of templates and leaves keyed on value ids, the entry format (successors as ids, or as changes with their words), and the memos of changes applied (`Applied`, `Words`, `Located`). |
| `src/stepmemo.rs` | Action properties and invariants in a search on ids: which variables a predicate reads (`Reads`), the conjuncts of an invariant, and the memo of the value combinations a predicate was found to hold for (`StepMemo`). See "The flat path". |
| `src/stdlib.rs` | The standard modules (Naturals, Sequences, FiniteSets, Bags, TLC, TLCExt, ...) and the hot community operators, in Rust. |
| `src/community.rs` | The remaining CommunityModules operators (Json, CSV, IOUtils, CBOR, SVG, GraphViz, graphs, ...), in Rust, with TLC's FP64 fingerprint of a value for `DotDiGraph` (`Fp64`; the polynomial is that of `-fp`, `FP_INDEX`). Host access goes through `ev.host`. |
| `src/checker.rs` | `Checker`: fingerprint set, initial states, the sequential search loop (on rows of ids in the flat case: `IdStore`, `successors_ids`), invariants, constraints, symmetry, traces, the recorded state graph (`Steps`). |
| `src/codec.rs` | States and values as bytes (`ser_var`, `ser_state`, `De`): how states cross threads and how the state store keeps them. A string is written as a code, its number among the strings written so far in the process (`put_str`): its id is a place among all the tokens TLC interns and would take two or three bytes. |
| `src/store.rs` | The state store: the provider interface (`StateStore`), the search's side of it (`Stored`: records, chunks), and the SQL providers (`sql`: the schema, the statements, the SQLite file of `-store sqlite:FILE`). See "The state store". |
| `src/par.rs` | `-workers N`: value numbers (`Dict`), worker threads and which values a worker keeps (`Nums::end_level`), the level-by-level merge, in the flat case the claim of new states by segment of the fingerprint set (`level_ids`), and for a recorded graph the states as rows of ids (`to_rows`). |
| `src/liveness.rs` | Temporal formula normalisation, tableau, strongly connected components over state graph x tableau; `model_check`; periodic checks on the partial graph (`-lncheck`); the predicates evaluated during the search so that the states need not be kept (`LivePlan`, `LiveBits`); the POSTCONDITIONs, and the `CounterExample` they see after a violation. |
| `src/simulate.rs` | `-simulate` and `-generate`: random behaviours with a seeded generator. |
| `src/conform.rs` | Trace conformance, with its own JSON reader: the spec states consistent with each observation, the invariants on them, and the action properties and initial predicates of PROPERTY on the behaviours that lead to them (a state remembers a violation only if every way to it has one). Supports `-coverage-out FILE` to emit probe hits along the matched witness behaviour, and exposes multi-parent accepting DAG analysis (`analyze_trace_with_checker`) and custom-action checks (`check_obs_with_actions`) for `audit`. |
| `src/analyze.rs` | `everystate -analyze` and `everystate analyze-sweep`: deterministic pre-order AST `ProbeTable` (actions, `\/` branches, `IF/THEN/ELSE`, `CASE` arms with `shadowed_case_arm` detection, action guards, `=>` antecedents, quantifier domains), `fruitless_branch` tracking via top-level successor emission, static read/write variable liveness and unused-definition analysis, dynamic variable constancy/mutation tracking, contrarian caveat stamping (bounded, symmetry, view, constraint, PlusCal, partial-run downgrade), and multi-config bound sweeps (`sweep_confirmed`). Zero overhead when disabled; routes through `eval.rs` tree-walker with `plans = None` and `flat = false` when enabled. |
| `src/bridge.rs` | `everystate bridge`: 3-way join of spec analysis JSON, inline `\* @code` TLA+ comments and/or external `-map` JSON anchors, `conform -coverage-out` trace probe hits, and optional LCOV line coverage. Emits `dead_code_candidate`, `bounded_dead_candidate`, `defensive_unmodeled`, `untested_live_branch`, and `spec_code_divergence` verdicts (exit 23 on divergence, exit 24 on dead candidates). |
| `src/audit.rs` | `everystate audit`: single-pass bounded state-graph builder (`CoverageGraph`) and multi-trace test suite auditor. Classifies dead/impossible/vacuous tests and dead spec actions, computes exact `may`/`must` coverage attribution and minimal set-cover redundancy rankings, synthesizes `conform`-ready BFS witnesses for uncovered gaps, and runs AST-level spec mutation testing (`-mutate`). |
| `src/witness.rs` | `everystate witness`: targeted reachability (`-pred`, `-avoid`) via in-memory root-module predicate injection, exact O(V + E) layered 0-1 BFS minimizing `(fault_count, hop_count)` (`-faults`), multi-target `-k N` witness extraction, minimal covering suites (`-cover-actions`, `-cover-edges`), and `VIEW`/`SYMMETRY`-safe `conform`-ready JSONL export (`-out`). |
| `src/explain.rs` | `everystate explain` and `-difftrace`: recursive structural diffs (`ValueDiff`) for records, functions, sets, sequences, and scalars; backward cone-of-influence (COI) slicing via `stepmemo::coi_reads`; O(V + E) backward-attractor causal pivot ("point of no return") with safe alternative actions; and greedy `CONSTANTS` bound shrinking (`-shrink`) via isolated child subprocesses (`Host::exec` / `Host::install`). |
| `src/diff.rs` | `everystate diff Old.tla New.tla`: semantic spec diffing across two isolated `--dump-canonical` subprocesses (`Host::exec` / `Host::install`) to preserve one-check-per-process string interning. Serializes `GLOBAL_STRS`-independent canonical state/edge snapshots and runs pure wasm32-compatible diff analysis (`diff_snapshots`) for variable schema deltas, projected reachable/lost states with shortest BFS witnesses, refinement modulo stuttering, action liveness deltas, and safety/deadlock regressions. |
| `src/probe.rs` | `everystate probe` and `-save-graph`: canonical cross-run SQLite state graph (`meta`, `vars`, `actions`, `states`, `edges`, gated under feature `sqlite`) using lossless `GLOBAL_STRS`-independent JSON (`value_to_json` / `json_to_value`), plus offline `-stats` summaries, batch `-inv` candidate invariant screening with vacuity checks and shortest BFS counterexamples, and 1-step `-inductive` checks (`Init => Inv`, `Inv /\ Next => Inv'`) with concrete CTIs. |
| `src/schedule.rs` | `everystate schedule`: deterministic interleaving and fault schedule exporter for DST harnesses. Runs bounded BFS with recorded real steps, computes fault-minimizing shortest paths (lexicographic Dijkstra), and applies greedy set cover for `actions`, `pairs`, and `boundaries` targets. |
| `src/stepper.rs` | `everystate stepper` and WASM stateful oracle: owns a single `Model` and `Checker` per session (keeping `hashcons` intact) and serves `init`, `enabled`, `step`, `checkInvariants`, `state`, `reset`, `trace`, and `quit` over newline-delimited JSON-RPC. |
| `src/pprint.rs` | Port of TLC's value pretty-printer (line breaking at 80 columns): states, what Print and PrintT print, and the values in the messages that are worded as TLC's (`pfmt`). |
| `src/tlcstrings.rs` | The strings TLC has in its table besides a specification's own, in its order: its built-in tables and the tokens of its standard modules (see "String order"). |
| `src/tshash.rs` | The node identifiers of `-dump dot`, kept bit-identical to the earlier TypeScript engine. |
| `src/pcal/` | Port of the Java PlusCal translator, class by class (`tokenize`, `parse`, `symtab`, `explode`, `gen`, `trans`); output is byte-identical, including layout and checksums. |
| `src/wasm.rs` | The exported WebAssembly functions (`es_check`, `es_check_stored`, `es_simulate`, `es_conform`, `es_pcal`, `es_stepper_new`, `es_stepper_call`, `es_stepper_free`, `es_result_ptr`), and the state store's SQL run by JavaScript (`JsSql`). |
| `wasm/everystate.mjs`, `.d.ts` | The JavaScript API over the module (`check`, `checkAsync`, `conform`, `translatePlusCal`, `createStepper` / `Stepper`); every call or stepper runs in a fresh instance (see "One check per process"), and `checkAsync` in a worker thread that is handed the compiled module. `wasm/cli.mjs` is the command built on it (JSON output only). `wasm/everystate.wasm` is a tracked build output of `wasm/build.sh`. |
| `bin/everystate.mjs` | What npm installs as `everystate`: runs `native/<platform>-<arch>/everystate` (put there by the release workflow), or `EVERYSTATE_BINARY`, or falls back to `wasm/cli.mjs`. |

## Labels and subexpression selectors

`Op(a)!lab(x)!2` names a part of the definition of `Op` (TLA+ version 2; the rules are those of SANY's
`Generator.selectorToNode`, summarised in TLC_NOTES section 12). None of it reaches the evaluators:

- The parser keeps the parts of a name with `!` in `E::App::sel` and all their arguments, in order, in `args`.
  A label, and the bullet of a junction list with one item, are entries of `Node::wraps` on the expression they
  stand in front of, so the tree is the same with or without them.
- Name resolution (`modules.rs`, the `E::App` case of `resolve`) takes the shortest prefix `A!B` that is a symbol
  as the operator. If parts remain, `sub_def` walks the definition's body and makes a new `Def`: its parameters are
  the operator's, then the identifiers bound on the way (label parameters, `!(args)`, `!@`), then those of a LET
  definition named last; its body is the selected node, wrapped in the LETs it was inside so that their
  definitions are in scope. For an instantiated operator the selection is made in the original definition and
  wrapped in the same substitution. The reference then is an ordinary application of that `Def`.
- After resolution `sel` is never read again. Do not test it in an evaluator: every reference through an
  instance (`I!Op`) has one.

## Values

`Value` (`value.rs`) is an enum: `Bool`, `Int` (i64; arithmetic checks TLC's 32-bit range, and a numeral outside it or a decimal anywhere in
the modules stops the run as in TLC: `ModuleNode.refused`, `Model.refused`), `Str` and
`Model` (an interned id), `Tuple`, `Record`, `Fcn`, `Set`, plus four things that are not TLA+ values but
occur during evaluation: `Closure` and `DefRef` (operators passed as arguments), `LazyFcn` (a function
constructor not yet enumerated) and `Thunk` (a delayed argument, `eval::Lazy`).

- Functions are kept in one canonical form: domain `1..n` is a `Tuple`, a non-empty domain of strings is
  a `Record` (field names sorted by string id), anything else is an `Fcn` with a sorted domain. Equality
  can therefore compare like with like. Use `make_fcn`, `make_fcn_from_pairs`, `make_record`; do not build
  the variants by hand unless the form is known. Because every domain is sorted, `f @@ g` over keys that
  are all integers or all strings is one merging pass (`make_fcn_merged`); any other keys are sorted, and
  the sort words the error for keys that cannot be compared.
- A set (`SetV`) is either `SetK::Enum` (a sorted, duplicate-free vector) or symbolic: an interval,
  `SUBSET S`, `[S -> T]`, a record set, a product, `Seq(S)`, `Nat` / `Int` / `STRING`, and TLC's lazy
  union, intersection, difference and filter. `elems()` enumerates a symbolic set once and caches the
  result; `contains()` answers membership without enumerating where it can.
- `walk()` gives the elements for one pass, in the order of `elems()`. `SUBSET S` with more than 20
  elements in S (2^20 subsets take 0.3 GB built) and a `kSubset(k, S)` kept symbolic are not built for
  it: the subsets are made one at a time, by size and then by position in S, by the generator that
  `elems()` fills its vector from (`Subsets`; TLC_NOTES 2.2). A caller keeps its own loop over the
  vector of a set that is kept and hands only the subsets that are made to `Elems::until`: a call per
  element cost a model of nested quantifiers over small sets 4% (VoteProof). What only passes over a set
  walks it: `\E` and `\A`, CHOOSE, `x \in S` and `x \subseteq S` as assignments, the base of a lazy
  filter, and the compiled forms of these (a compiled quantifier with several bounds does not: it fails
  on such a set and the tree-walker takes over). What keeps something per element (`{e : x \in S}`, a
  function constructor, `\A` over an action, the split of `Next`) calls `elems()`, which builds
  `SUBSET S` up to 26 elements in S and no symbolic `kSubset`. A set that TLC refuses is refused in
  TLC's words: a `kSubset` of more than 2^31 - 1 subsets, and more than a million elements kept by a
  filter of a set that cannot be built (TLC's bound on any set it constructs). So is a set that TLC
  cannot count, whose `size()` is an int (`SetV::counted`, which is that method with its errors: an
  interval, a product, a set of functions or of records of 2^31 elements or more, `SUBSET S` with 31
  or more elements in S): `compute`, `walked`, a function constructor and the generator ask it before
  they build or walk such a set, so that the run ends with TLC's overflow error where the memory used
  to run out. A set of functions, records or tuples too large to build here (`enum_size`, 50 million
  elements) fails with TLC's "too many elements" text, which TLC gives from a million. Only an assignment goes
  through such a filter without keeping it, as in TLC (`unbuilt_filter`). What can answer without the
  elements of such a filter does not ask for them (`long_pass`): a function over it stays lazy, as over
  a set that cannot be enumerated, a LET does not measure it, and an intersection enumerates its other
  side. `RandomElement` makes the element at the position it draws (`walked_at`), which is the one it
  took from the set built.
- Composite values cache their hash (`h`, 0 = not computed). Values are immutable once built, and states
  share unchanged values with their parents (`Rc`), so most of a state is never hashed twice.
- Comparison (`compare`) follows TLC's rules, including its errors for incomparable values. The search
  for a key in a domain or an element in a set (`bsearch`) has a loop of its own for a number among
  numbers, a model value among model values and a string among strings, which is most searches; at an
  element of another kind it starts again as the general search, so the comparisons made, and an error
  one of them gives, are the same.

A state (`eval::StateData`) is a vector of values, one per variable, with a process-unique `id` (a
`Cell`: the search on ids refills one buffer for state after state, with a new id each time, `refill`).
`Undef` marks a variable not assigned yet.

### Value ids

`hashcons.rs` interns every distinct value that a state or a step-cache entry keeps, in a table per
thread, and gives it an `Id` (a `u32`). A value has one canonical form (functions by their domain,
sets sorted and duplicate-free) and the table one node per form, so two interned values of one table
are equal exactly when their ids are; that is what the step cache compares. Interning a value whose
parts are interned costs one hash of their words (the fingerprint's, computed once) and one probe.

- Booleans and integers within +-2^28 are *immediate* ids: the value is in the id, with no entry.
- Not interned: operators, lazy functions, every set that is not an explicit sorted vector (intervals,
  symbolic and lazy sets), and any value that contains one. Code on ids keeps such a value beside the
  ids (`NOT_INTERNED + i`, `IdStore::opaque`) and takes the value path for it. An interval is not
  interned although it is a plain value: `1..3` and `{1, 2, 3}` are equal but print differently.
- The table is emptied, with a new epoch, at the start of each check (`hashcons::reset`), and only
  grows during one: a run that would intern more than 2^30 distinct values in one thread stops with
  that message. States are interned only while some unit uses the step cache.
- Ids are per thread. Workers have their own tables; states cross threads as one number per variable
  (`par::Dict`, see "Parallel search").
- A node lives as long as the check, so one that interning builds (around the canonical forms of its
  parts) is allocated at its length, with no room to grow.
- The exception is a worker of the parallel search on ids, which keeps no states: it lets go of the
  node of a value of a variable that it has not met for a level, when nothing but the table holds it
  (`hashcons::release`, `par::Nums::end_level`; see "Parallel search"). The id stays what it was, with
  its word and shape, so everything that was computed from the id still holds (step cache, memos,
  numbers). `hashcons::value` and the interning of an equal value build the node again, under the
  same id, from the value that `par::Dict` has (`set_source`, `revive`). Code that reads the table's
  nodes itself must go through one of the two: `with_ids` first builds every such node again (it is
  for the thread that keeps the rows), `with_words` gives the words only.

### String order

TLC orders strings and model values by the order in which its JVM first interned them, not
alphabetically, and that order is visible: it decides the order of set elements, hence CHOOSE, the order
in which successors are generated, and what is printed. `intern.rs` reproduces it: `StrId` is the position
in first-seen order. TLC interns far more than the strings of the specification, and a string that is
spelled like something older has that thing's place: `{"b", "a"}` is `{"a", "b"}` because `a` and `b` are
parameter names in TLC's module `TLC`, read before the root module's strings are. The order, as TLC's own
table shows it after a run (TLC_NOTES 1.1):

1. The strings and model values of the configuration.
2. TLC's built-in operators and their spellings (`tlcstrings::before_parsing`).
3. The image of every token of every module, module by module in the order SANY reads them: the root
   module, then one module at a time, the first unread one named after EXTENDS looking from the root
   down, and when there is none the first one named after INSTANCE (`Loader::parse_ahead`, `unread`).
   TLC makes every root module extend `_TLCTrace`, so the tokens of `TLC`, `TLCExt`, `Naturals`,
   `Sequences`, `FiniteSets` and `Integers` are always there. `lexer::lex` interns the images; of the
   standard modules that are implemented in Rust only the images are kept (`tlcstrings::Std`).
4. The strings of each module, in the order of SANY's semantic analysis: what a module extends, what it
   instantiates, then the module (`Loader::intern_strings`).
5. The Java names of the standard modules' operators (`tlcstrings::before_evaluation`).
6. The strings that the constant definitions make: TLC evaluates every one of them now. Here a constant
   definition is evaluated when it is first used, so this holds for those used before any other
   evaluation makes a string.
7. The field names of `TLCGet("config")`, `TLCGet("stats")` and an action's record (`tlcstrings::LATE`):
   interned just before the first string that is made outside a constant definition (`intern::arm_late`).
8. Strings first made during evaluation.

Left out, because nobody writes them as strings: the names SANY makes for an infix operator in use
(`\in.`), for the operators of an instance (`I!Op`), the name of the trace file and the seeds. TLC
itself does not make the Java names of step 5 in the same order in every run, and it adds those of a
community module's overrides (`deserialize`), which are not reproduced.

Consequences:

- Never intern a string speculatively or in a different order than the tree-walker would. Commit 3cf6732
  fixed the compiled evaluator doing exactly that for string arguments.
- A string first created during the search (`ToString`, concatenation) gets its id at that moment, so
  its place in the order depends on the order of exploration. The parallel workers must not decide it:
  the string table is process-wide, a worker that meets a new string uses a private id and hands the
  state back to the sequential search (`worker_impure`). The compiler does not compile an action that
  can create a string.
- Fingerprints must not depend on ids: strings are hashed by content (`str_hash`).

## Fingerprints

Defined in `checker.rs` ("state fingerprints") and `value.rs` (`value_word`):

```
word(v)   = a tagged scalar (integer, boolean, content hash of a string or model value), or, cached in a
            composite value, a sum mod 2^64 of one term per part:
              a function (tuple, record or function)  fn_tag(n)  + sum over k in DOMAIN f of entry_term(word(k), word(f[k]))
              an explicit set                          set_tag(n) + sum over e in S of elem_term(word(e))
term(i,v) = mix64(word(v) xor (i+1) * 0x9E3779B97F4A7C15)          i = index of the variable
fp(state) = mix64((sum over variables of term(i, value_i), mod 2^64) xor 0x243F6A8885A308D3)
```

`mix64` is the splitmix64 finaliser; `entry_term` and `elem_term` are one 128-bit multiplication each,
folded (`value.rs`, `mum`). Because the fingerprint is a sum, a successor's fingerprint is its parent's
with the terms of the changed variables replaced (`row_fingerprint`); an unchanged variable costs one
comparison. Because a composite's word is a sum too, the word of a value changed in a few places is the
old word with those terms replaced: a step-cache hit computes a successor's fingerprint from its
parent's and the stored changes before the successor is built (`delta_fingerprint`, `delta_word`), and
`EVERYSTATE_VERIFY_DELTAS=1` checks every such fingerprint against the one of the built successor. With
SYMMETRY or VIEW the input is the canonical state or the view's value (`fingerprint_input`) and the
incremental forms are not used.

The fingerprint is 64 bits and states are identified by it alone (`FpSet`), as in TLC; the collision
estimate printed at the end is TLC's formula. It depends only on the content of the state, so it is the
same in every worker thread.

## How successors are computed

There is one definition of the semantics and several faster ways to get the same answer.

**1. The tree-walker (`eval.rs`).** `Evaluator::enumerate(e, ctx, k)` walks an action and calls `k` once
for every way of satisfying it, with the primed variables assigned in the next-state buffer (`ev.nxt`);
in init mode it assigns unprimed variables in `ev.cur`. `eval` computes values. Operator arguments and
LET definitions are delayed (`Lazy`, `Bind::LetLazy`) and evaluated on first use, as in TLC. This path
is the reference: it words every error, and everything else falls back to it.

**2. Compiled plans (`compile.rs`, the default).** Before the search `compile` turns each action, each
invariant and each state constraint (CONSTRAINT; the search and its workers evaluate one through
`Checker::eval_constraint`) into a tree of closures over a frame of slots: names are resolved to a
variable index, a slot or a constant; definitions with value parameters are inlined; which conjunct
assigns which variable is decided once. Three rules keep it equal to the tree-walker:

- What the compiler does not handle becomes a *fallback*: that expression is evaluated by the tree-walker
  in a context rebuilt from the frame (`fb`, `fb_act`). Coverage affects speed only.
- Compiled code only has to be right when it succeeds. If it fails in any way, `Checker::successors_with`
  discards what the action produced and runs the tree-walker on the action from the start, so errors and
  their wording are the tree-walker's.
- For that to be sound, an action that may reach an operator with an effect (printing, `TLCSet`, random
  choice, I/O, a new string) is not compiled at all (`impure`). Only the modules listed in `pure_module`
  are taken as free of effects.

A plan that falls back more than four times per evaluation over its first 512 evaluations is switched off
(`Usage`). `EVERYSTATE_EVAL=tree` turns compilation off.

A definition that can reach itself cannot be inlined. Its body is compiled once, as a function with a
frame of its own (`RecFn`, `rec_call`): a call takes a frame from a pool and leaves its arguments
unevaluated, and a use of a parameter evaluates the argument in the caller's frame the first time and keeps
the value in a slot, which is what the tree-walker's thunks do. The depth is counted in the tree-walker's
counter (`enter_def`, and `counted` around the inlined definitions on the way to such a call), and a
compiled call gives up a hundred levels before the limit, so that the tree-walker decides and words what
happens at the limit. A function-valued operand of `f[x]` that is a parameter, or a definition whose
body is a function constructor, is not built: it stays a `LazyFcn`, as in the tree-walker, and is applied
point by point by a compiled copy of the constructor's body where it has no context (`FnPt`, `apply_lazy`).
Such a function is the value of `f` in `f[x]` only: any other use of the parameter evaluates the argument
in full (`by_name` with `whole`), and a definition that reads the next state is left to the tree-walker.
A recursive definition that takes the elements of a set one at a time,
`Op(.., S, ..) == IF S = {} THEN base ELSE LET x == CHOOSE x \in S : TRUE IN item + Op(.., S \ {x}, ..)`
with the call on either side and for `+` any operator of two values that a standard module implements
(`-`, `*`, `\o`, `Append`; not the language's own, such as `\cup`), is also compiled as the loop it is
(`Fold`, `fold_shape`): `item` for each element in the set's order, which is the order `CHOOSE` takes
them in, then `base`, then the operator from the last element back, so that the values, the order of
evaluation and the depth each part is evaluated at are those of the calls. No smaller set is built and no
frame is taken per element. The loop is used when `S` is a set with its elements at hand and neither part
needs the tree-walker; otherwise the call runs the compiled body as before.
The value of a closed constant `LET` definition is asked of the tree-walker once and kept on the definition
(`cval`), as the tree-walker keeps it.

A compiled field read `r.f` remembers where `f` was in the record it read last and looks there first; the
names are scanned only when a record with other fields comes by. (A binary search over the sorted names
measured slower than the scan for records of up to 32 fields.)

The search evaluates the invariants of a new state, an initial state too, with
`Checker::broken_invariant` only: in the order of the configuration, up to the first that does not hold
(the search on ids leaves out an invariant it knows to hold in the state, `Checker::invariants_known`).
The plan of an invariant counts on it: where it names an invariant listed before it, as
`Inv == TypeOK /\ IInv` does after `TypeOK`, the plan has TRUE there and does not evaluate that
definition again (`Comp::held`; only for an invariant that is the name of a definition and stands in no
context, because under the substitution of an instance the same definition means something else). The
tree-walker evaluates everything, so an invariant without a plan, or whose plan failed or is switched
off, is not affected, nor are simulation and conformance, which evaluate invariants with the tree-walker.

**3. The step cache (`stepcache.rs`, recorded and consulted in `compile.rs`; on by default, native only).**
A *unit* is what is left of a compiled action below its top-level disjunctions, existential quantifiers
and inlined definitions. While a unit runs, the compiled code records what it reads of the current state
(a whole variable, one element `f[k]`, or whether a value is in a set or bag variable) and what it
produces, as changes to the parent's values. An entry is (unit, bound values, reads with their values,
successors). In a later state where every read has the same value, the successors are produced by applying
the changes. Nothing is stored for an evaluation that failed, used a fallback, made a change the entry
format cannot express, or involves a value that cannot be interned.

Everything an entry holds is a value id: a *template* per (unit, bound ids) lists the locations its
evaluations read and has a version, and a *leaf* per (template version, ids found at those locations)
holds the successors, each as the ids of the variables it changes or as changes to the parent's value
with their words precomputed (`Put::Delta`, `IdOp`). A hit compares ids. Applying a change to a
parent's value is remembered per (parent id, list of changes) (`Applied`), as are the word of the result
(`Words`) and what a location holds in a value (`Located`). `B (+) C` with `C` a bag of at most 64
copies is recorded as one change per copy, so the bag variable is not read whole.

The table is 4-way set-associative (64-byte buckets with the hashes inline; a full bucket gives up its
oldest leaf, never a template, whose leaves depend on it) with a fixed budget (`EVERYSTATE_STEP_CACHE_MB`,
default 32, per worker). Each entry is charged what it holds; one over 4 KB or over the budget is not
stored, nor is an evaluation that read a value of more than 512 bytes (`vsize`: such a key rarely recurs). The
memos are arrays of cells from zeroed memory, so pages no state touches cost nothing.

Policy (`unit_run`, `UnitStat`, `Meas` in `compile.rs`): whether the cache pays is measured per unit, on
the whole time per expanded state. A unit warms up for 256 evaluations (dropped if nothing could be stored
in the first 32 or fewer than half were hits), then goes on trial: each expanded state is taken with or
without the cache by a hash of its number, and the time to the next expansion is added to one of two
means. The unit keeps the cache when the mean with it is lower by 2.5 standard errors, or by one after
4096 states per side; otherwise it runs without for a while and is tried again later. No clock is read
while no unit is on trial. Which units have the cache can therefore differ between runs; the results
cannot, because a hit yields exactly what the evaluation would.

A trial also costs memory, which the times do not show: a state taken with the cache is interned, with
the values of its successors, and the table of `hashcons` keeps them for the rest of the check. Where
the search runs on ids or keeps its states that is the memory the states take anyway. Where it runs on
values and lets them go (`Plans::spare`: a worker that expands on values, and one thread under a VIEW,
SYMMETRY or a constraint when the states are released), it is memory nothing else would hold, so there
a warm-up and trial that have added more than the cache's budget to the table (`hashcons::kept`) end
without the cache. With large states that share little (600 numbers each in `test/liveness/Padded.tla`)
this comes before the times can decide; without it the memory of such a run followed the length of
the trial in each worker (340 to 450 MB from run to run with four workers, and 510 to 980 MB once
interning got cheaper and the trials longer; 300 MB now).

`EVERYSTATE_STEP_CACHE=off` turns the cache off, `=always` gives it to every unit regardless of the
measurement (for testing). The WebAssembly build has no clock, so the cache is off there.

**4. The flat path (`checker.rs`, `flat`).** How the search loop consumes successors. When nothing but
the fingerprint set looks at a generated state (no CONSTRAINT, ACTION_CONSTRAINT, VIEW, SYMMETRY,
recorded graph), `successors_flat` writes the variables of all successors of a state into one
reusable buffer, the loop computes each fingerprint incrementally from the parent's, probes the set, and
allocates a state only if it is new. Otherwise `successors` allocates a state per successor first, because
the constraints, the view or the graph need it. Both go through `successors_with`, which is the single
place that chooses between compiled plan and tree-walker.

With one worker the flat case runs on ids (`idmode`): states are rows of ids (`IdStore`) and successors
rows of ids (`successors_ids`, `stepcache::Rows`). The top of an action (disjunctions, `\E x \in S`,
inlined definitions) runs on ids when it can (`compile.rs`, `Skel`, `Plans::run_skel`): `S` is taken from
ids (`DOMAIN f` from the id of `f`, a constant set once), the units are looked up with the bound ids, and
the state's values are built only when a unit misses or does not use the cache. A successor from a hit
is fingerprinted from its changes and probed in the set first; only a new state, about one in seven on
the actor-style models, has its row built (`Recipe`, `Plans::build_recipe`). A state is rebuilt as
values only to be expanded on values or to have its invariants checked.

An action property `[][A]_v` looks at every step, also one to a state seen before, so with one the
search drops no successor early and builds every row. Evaluating the property on each step would
cost more than finding the step did; most properties read few variables, though, and see the same
values again and again. `stepmemo.rs` tells from the text which variables `A` reads in each state of
a step and which `v` reads (`Reads`: it follows definitions, also one that reads a parameter under
a prime as `Monotonic(x) == x' >= x` does, the substitutions of an instance and what the names of
the property's context stand for; it gives up on ENABLED, on the parameter of a LAMBDA or of a LET
operator under a prime, and on an operator that does not give the same every time), and `StepMemo`
keeps, by the ids of those values, the combinations for which `A` was found true, and those for
which it was found false while `v` had a value. A step with a known combination is not evaluated (`Checker::step_holds_ids`);
any other is, in the two parts of `[A]_v` and in TLC's order (`A` first, so an error in `A` is
reported also on a step that leaves `v` alone). A step that does not satisfy the property is
evaluated once more by the code that reports it. A memo that knows fewer than one step in eight is
dropped and tried again later, at doubling intervals. The combinations of a memo all have the same
number of ids, so they are kept side by side in arrays with a table of their numbers over them
(`Keys`: four bytes per id and eight to sixteen for the table; at most 2^18 per set, shared out among
the properties). Every worker has its own memos. A property without a memo is evaluated on
every step, as on rows of values (`step_holds`). With debug assertions every known step is evaluated
too, and must hold.

What that costs in memory: such a model is searched on ids like one without the property, where
before #83 it was searched on values and kept its states as encodings. So it takes what the search on
ids takes (every distinct value of a variable in the table of each thread that met it, and with
workers its encoding in `par::Dict`), plus the memos (the 2^18 above: at most 15 to 19 MB per thread
for a property that reads two variables in each state and two in its subscript), plus, in a worker,
the values of the successors that are not new, which it interns to ask by their ids. MCPaxosSmall
(185,369 states, a refinement property that reads the set of messages): 120 MB with one worker and
283 to 302 MB with four, against 106 MB and 232 to 266 MB without the property, and 66 to 122 MB
and 136 to 158 MB in 0.4.6, which took 53 s of processor time with one worker where this takes
32 to 36 s (17 s and 12 s on the clock with four). Without the memo (the property evaluated on
every step, still on ids) it is 106 MB and 51 s. (The figures for four workers are from before the
workers let go of values they no longer meet, "Parallel search": 230 to 234 MB with the property,
196 to 201 MB without; one worker is as it was.)

An invariant is looked at on every new state, and is treated the same way. It is taken conjunct by
conjunct (`stepmemo::conjuncts`: a conjunction is taken apart, also behind the name of a definition
without parameters, so `TypeOK` is one conjunct per variable). The state a step comes from satisfies
every invariant, so a conjunct that reads nothing the step changed still holds; one that does is
looked up in its own `StepMemo` by the ids of the values it reads (`Checker::invariants_known`).
A new state that was computed on values (a miss of the step cache, a unit without it) is asked
about by ids too: its strings and the values built for it are interned first (`Rows::interned`),
as they would be when its row is kept, and the invariants, if evaluated, see the values as they were.
A worker of the parallel search keeps no rows, so there the interning is extra work: it stops for a
while when it saves too few evaluations (`Keying` in `par.rs`).
When every conjunct of every invariant is known, the new state takes the path of a state nothing
looks at: no values are built for it. Otherwise the invariants with a conjunct that is not known
are evaluated whole, as before, by the code that reports a violation (`Checker::broken_invariant`),
and the conjuncts are noted when they hold. A conjunct whose reads cannot be told, or that may not give the same every time,
keeps its invariant evaluated on every new state. Initial states are evaluated.

**5. Parallel search (`par.rs`).** Each worker thread builds its own model and evaluator. A level of the
search is cut into chunks; workers expand states exactly as the sequential loop does (`expand` mirrors the
loop body of `Checker::search`, flat and not; `expand_ids` the search on ids, each worker with its own
`StepMemo`), against a fingerprint set
they only read, and report candidates. Anything that is not the plain path (a violation, an error, a
deadlock, an operator whose effect depends on exploration order) is not handled by workers: the state is
handed back and the sequential loop re-expands it. (A model that reads `Trace` gets no parallel level
at all: see "Trace, CounterExample and the postconditions".) Workers start when the search does, load the
specification while the first levels run on one thread, and take the main thread's measurements of which
units pay (`Plans::verdicts`, `adopt`). A level goes to them when it has at least 512 states, or 64
(`EVERYSTATE_PAR_MIN`) once the search has run for 50 ms.

Which candidates are new states is decided as a one-worker run decides it, so ids, counts, depth and
traces are the same with any number of workers. There are two ways:

- In general (`Par::level`), candidates come as bytes and the main thread merges them in state order,
  each chunk as soon as it and every chunk before it are whole, while the workers still run (the set has
  one writer and many readers), the rest at the end of the level. With a recorded graph whose states
  are kept, the main thread first turns the states of the levels before into rows of ids (`to_rows`,
  "Which states are kept"), so that only the level being expanded is held as bytes. With temporal
  properties whose predicates the search evaluates (`Checker::bits`), the workers evaluate them in
  each state they expand and send the values with the chunk (`ChunkOut::live`, `aux`).
- In the flat case with the step cache on (`Par::level_ids`), states cross threads as one number per
  variable (`Dict`: a value gets a number the first time a thread sends it, and each worker keeps ids
  by number, `Nums`), and workers expand on ids. A worker does not keep every value it has met to
  the end: see below. `Firsts`, a table of the level's new fingerprints with
  the earliest position each was found at, lets a worker drop most occurrences that are not the first.
  At the end of the level the set grows to room for every candidate (by segment, in parallel: `Grow`),
  then each worker inserts the candidates of its groups of segments, chosen by the fingerprint's top
  bits, in level order (`Claim`): the first to insert a fingerprint is the state the one-worker search
  finds first. The main thread then only numbers the new states and appends their parents.

What a worker on ids keeps (`Nums::end_level`). Every worker interns the values of the states it
expands and of the successors it finds in its own table, and `Dict` has the encoding of each for the
threads to exchange. Most of the large values are those of a variable that changes with every level
(a set of messages that only grows): a state two levels on does not have them. So at the end of a
numbered level a worker lets go of the nodes (`hashcons::release`) of the values that came or went
by number in the level before and not in this one, and of the values interned in the level before
that never had a number here and that nothing holds (the successors that were not new, which an
action property or the invariants' memos made it intern; such a value is found in `Dict` by its
encoding, and one that is not there, a part of a value or a key of the step cache, stays). The table
builds a node again from `Dict` when it is asked for. That costs a decoding, so a worker whose
values come back (a quarter of what one level let go is built again in the next: a variable that
goes back and forth between few values) lets nothing go for a while, twice as long each time. The
encodings of `Dict` lie in blocks, not in an allocation each: among the allocations of the thread
that sent them they would keep the pages in use that the released nodes leave (measured:
MCPaxosSmall with four workers peaks at 231 to 261 MB with an allocation each, 225 to 236 MB in
blocks). What this gives: with four workers MCPaxosSmall peaks at 230 to 234 MB where it was 297 to
302 MB (196 to 201 MB against 236 to 254 MB without the property), and PaxosCommit (1,321,761
states) at 711 to 735 MB where it was 1,080 to 1,093 MB; SimpleRegular, 140 to 143 MB against 168
MB. In instructions (callgrind, every level parallel, four workers) MCPaxosTiny is 0.4% cheaper and
PaxosCommit with three resource managers and one ballot 1.1% cheaper; with one worker MCPaxosTiny
is the same to 0.002% and a model of small values at most 0.02% dearer (the test for a released
node in `hashcons::value` and in `intern`, which keeps `node` and `mark` inlined: as calls they
cost 0.18% there), and the peak is the same (120 MB). A model whose values recur, or whose levels
are not numbered (not flat, no step cache), is as before in memory: MCbtree 127 MB and SlushSmall
111 MB with four workers before and after; in instructions it is up to 0.5% dearer with four
workers (what the workers note of each level, and the values they build again before they stop
letting go), which is also what two runs differ by.

Simulation and conformance use `Checker::successors` or `Evaluator::enumerate` directly.

`-generate` (TLC's `Tool.PROBABILISTIC`) is `-simulate` with another way of taking a step, and the two
parts of it must stay in step:

- `Evaluator::enumerate` with `gen` set tries the choices of an action in a random order and returns as
  soon as `gen_found` is set: the disjuncts of `\/` (`gen_or`), the bindings of `\E` (`gen_exists`), the
  elements of `x' \in S` and `x' \subseteq S` (`gen_assign`). The orders are built as TLC builds them
  (`GenOrder`: its linear congruential generator over the indices of a set, whose elements `GenElems`
  gives by index, so that a set is evaluated once and is not built to take one element of it: an
  interval, a set of functions, a set of records, a product and a set of subsets give the element at
  an index from their components, `SetV::by_index` in value.rs, which must give the element
  `SetV::compute` puts at that index, since that is the element TLC's index stands for; other sets
  are built, and one of 2^31 elements or more ends the run with the error of TLC, which counts a set
  before it draws from it, `SetV::counted`;
  a random prime stride over disjuncts, and in simulate.rs over the actions), and an infix chain `a \/ b \/ c`, which the parser keeps
  as one node, is taken as `(a \/ b) \/ c`. This is not cosmetic: none of these orders is a uniformly
  random one, and a statistic over generated behaviours moves by a percent or more with another scheme
  (measured on DiningPhilosophers_stats of tlaplus/Examples). Things TLC does that look like accidents are
  kept because they are counted or printed: after a random pass over `S` that gave no successor it goes
  through `S` again in order (in `gen_assign` too, by index again), and a `CASE` reached before every variable is assigned is its
  `UnsupportedOperationException`. `ENABLED` is not affected (`generating()`).
- `Sim::generate_successor` (simulate.rs) passes `enumerate` a callback that checks each successor as it
  is made (`check_successor`: invariants, action properties, constraints, the same function `-simulate`
  calls after the enumeration) and sets `gen_found` for the first one inside the constraints. The checks
  evaluate predicates in other states in the middle of an enumeration, so the callback puts back what
  the enumeration relies on (the two states, `n_assigned`, `prime_depth`, `call_depth`, the level) and
  clears `gen` while they run. Anything new that `enumerate` keeps in the evaluator across a call of its
  continuation has to be put back there too.

## Which states are kept

A safety check reads a state it has already expanded for one thing only: to print a counterexample.
So unless something else will read the states, the search does not keep them (`Checker::lean`):

- **What is released.** The values of a state once it is expanded (`states[i]` becomes the
  placeholder), its row of ids (`IdStore::release`), and in the parallel search the bytes or numbers of
  a level once every state of it is expanded (`Par::release`). What stays per state is its
  fingerprint in the set, the fingerprint again by state id (`fp_of`), its parent and its action. The
  fingerprint set then stores no ids (`set_id` gives 0, which `FpSet` does not write, so the pages of
  its id array are never touched).
- **The counterexample.** `trace_to` gives the placeholder for a released state, and `Checker::run`
  puts the states back at the end (`rebuild_trace`): the first initial state with the first state's
  fingerprint, then at each step the first successor by the step's action, inside the model, with the
  next state's fingerprint. That is the state the search stored, because it stored the first state it
  met with that fingerprint; a state is told apart from another with the same VIEW or under SYMMETRY
  by coming first, and from one outside a CONSTRAINT by being inside it.
- **When states are kept instead.** With the recorded graph of `-dump`, and of temporal properties
  unless the search evaluates their predicates itself (`Checker::bits`, "Liveness checking": then the
  states are released as in a safety check, and the graph is recorded with the values of the
  predicates); with a state store; when the initial predicate, an action, a constraint or the VIEW may
  have an effect (`compile::may_have_effect`: Print, TLCSet, a file, a random choice), since taking a
  step again would repeat it; and in a model that reads `Trace` (below), which may ask for any state's
  ancestors.
- **The states of a recorded graph** are all kept and read again in any order, so they are kept small:
  as rows of value ids in `Checker::store` (`Checker::rows`), four bytes per variable, with every
  distinct value once in the table of `hashcons`; `states` holds the placeholder for them and
  `state_at` builds a state from its row. The search itself runs on values (`successors`), so one
  worker makes the row when it finds a state. The parallel search finds states as bytes; they become
  rows on the main thread in the order of their numbers (`Par::to_rows`): the levels before the
  current one while the workers expand it, the states before a periodic check of the temporal
  properties, all of them when the sequential search takes over and at the end. A composite value
  met before is then known by its encoding, without decoding it (`RowMemo`; of a variable whose
  values rarely recur only some are noted). The rows are those of the first `store.count()` states;
  every state is a row whenever the sequential loop runs.
- **What must agree.** Every place that numbers a new state calls `note_state` with the fingerprint the
  set was given, and `rebuild_trace` applies the tests the search applies before it stores a state
  (constraints, action constraints, then the fingerprint). `test/cli.test.ts` compares rebuilt traces
  with those of a search that keeps every state.

## An expression that cannot be evaluated

TLC has no table of exit statuses for the places an evaluation can fail in: the status and the counts
come out of what it does after the error, and `Checker` does the same (TLC: `Worker.run`,
`ModelChecker.doNext` and `doInit`, `AbstractChecker.setErrState`).

- **Kinds of error** (`TlaError.kind`). `"module"`: raised by an operator of a standard or community
  module (TLC's `EvalException`; `stdlib::fail`, `community::fail`), printed as it is. `"assert"`:
  `Assert`. `"stack"` and `"deep"`: where TLC's stack overflows. `"count"`, `"count-coded"` and
  `"count-bound"`: a set TLC cannot count or will not build (`intern::count_err` and the two beside
  it). They are general errors; the kinds are apart because TLC's simulator prints the one with an
  error code (`SUBSET S`, a set of records) as it is, because the bound is another exception class
  (`intern::exception_of`), and because `Cardinality` and `RandomElement` wrap them in the text of a
  failed Java method. Anything else (`"eval"`) is TLC's
  general error, printed inside "TLC threw an unexpected exception". An arithmetic operator given
  something that is not a number is general, as in TLC, whose typed Java method cannot be called.
  So is every failure of a Java method that is not the module's own error (`TLCGet` of an unknown
  name, `RandomElement({})`, the Json, SVG, Bitwise and IOUtils operators): those sites raise a
  general error, or turn the module's into one with `intern::general`. Which is which was found by
  running TLC on each operator, not read from our text for the error.
- **The successors found before the error count.** TLC's worker handles each successor as the action
  yields it, so `Checker::search` keeps the successors of the actions before the failing one and
  runs the loop body on them (on values: `late`), then reports the error. A successor with an
  undefined variable ends the run the same way, and is itself counted as generated.
- **The first report** (`Checker::failed`) gives the message, the behaviour and a first exit status:
  255, 14 for `Assert`, 76 for an invariant and 13 for an action property that cannot be evaluated.
- **The second pass** (`second_pass`). TLC then expands the state once more to print the call stack
  (`doNext` with a `CallStackTool`): every successor of an action is generated before any is looked
  at, nothing is reported, and a state not seen before is added to the fingerprint set and the queue.
  So the counts grow by what this pass finds (`second_look`: constraints, action constraints,
  fingerprint, invariants, action properties, in that order). If it meets the error again, the exit
  status is that of the error thrown: 14 for `Assert`, 255 for another module error, 75 otherwise.
  If it ends first (at a violation, say), the status of the first report stays. A stack overflow has
  no second pass. `CheckResult.exit` carries the status to `cli::exit_of`.
- **Initial states.** TLC goes through them a second time as well, and there the error always comes
  again: 75, and the state is printed after "While working on the initial state:" (`init_failed`).
- **A predicate of a temporal property** is evaluated by TLC while it searches, when a state has
  been expanded. The check of the recorded graph meets the error later, so
  `Liveness::first_failure` finds the state TLC would have stopped at and `Checker::live_failed`
  gives the counts the search had then (255, or 14 for `Assert`; no second pass). TLC asks whether a
  state is consistent with a particle of the tableau one predicate after the other, up to the first
  that is false, the initial particles for an initial state and all of them for a successor;
  `Part::asked` has the predicates in the order of the formula, which is TLC's as far as it is known.
- **Simulation** has no second pass. An exception while a behaviour is generated (the next-state
  relation, a constraint) is reported inside "TLC threw an unexpected exception": as a
  `tlc2.tool.EvalException` and with the statistics for the kinds `"module"` and `"assert"`, as a
  `java.lang.RuntimeException` and without them otherwise (`Sim::thrown`, `CheckResult.exception`).
  The postconditions are evaluated after it ("Trace, CounterExample and the postconditions").
- **Not modelled**: when TLC's second pass over the initial states fails inside a value's own code
  (a tuple applied outside its domain, a stack overflow) it goes on and counts every initial state.

## Trace, CounterExample and the postconditions

`TLCExt!Trace` is the behaviour from an initial state to the state the evaluator is in, a sequence of
records. The evaluator does not know the search, so whoever evaluates something in a state of a
behaviour says which behaviour that is (`Evaluator::trace_at`, `TraceAt` in `eval.rs`):

- **The search.** `Init` while the initial states are computed and checked: the behaviour is the
  state. `At` state `sid` for everything evaluated while state `sid` is expanded
  (`Checker::trace_here`). There the evaluator is either in that state (an action, an action
  constraint, an action property), and the behaviour is the one the search found to it, by the parent
  links; or in a successor of it (a constraint or an invariant on a state just found, anything under
  a prime), and the behaviour is that one followed by the successor. The two are told apart by the
  identity of the state. That is what TLC gives (`TLCExt.getTrace`), except where its answer depends
  on what it evaluated before (CONFORMANCE.md).
- **Temporal properties** set `At` for each state they evaluate a predicate in (`liveness.rs`,
  `eval_le`, `OnflyGroup::step`). **An ALIAS** is evaluated with the behaviour that is printed, up to
  its state (`liveness::eval_alias`, `TraceAt::Upto`).
- **Elsewhere** (simulation, conformance) nothing is set and `Trace` is an error. In a state with an
  unassigned variable (a postcondition, an assumption, the initial predicate before its last
  assignment) it is TLC's error.
- **What it reads** is `TraceLog`: every numbered state with its parent, appended where the search
  numbers a state (`Checker::log_state`). It exists only for a model that can reach `Trace`
  (`compile::reads_trace`, `Checker::tlog`). Such a model keeps its states, is searched on values
  (not `idmode`) and by one worker (`Par::ready` gives up, with a note): the search on ids and the
  workers number states they never build. The search stops if a state was numbered without
  `log_state`, since every later `Trace` would be another state's.
- `Trace` calls `worker_impure` and counts as a read of the state (rule 2); TLCExt is not a pure
  module, so nothing that reads it is compiled, cached or remembered by `StepMemo`.

A temporal counterexample is reported for the properties it violates (`Liveness::violated`,
`CheckResult::violated`): TLC evaluates every PROPERTY on the states it prints
(`Liveness.findViolatedProperties`) and its message names those that are false there, so
`on_lasso` does the same, except for the only property of a model without VIEW and SYMMETRY whose
formulas do not read the level, which is the one without asking (its predicates may print). Under a
VIEW the states printed need not be a behaviour of the graph and none may be false: the message
then names none, as TLC's (`test/liveness`, Unkept Back). The same with a formula that reads
`TLCGet("level")`: the graph is TLC's and not one of behaviours, and a state has its place in the
counterexample as its level when TLC asks again (`test/liveness`, Levels Spec P10). The Java stand-in never names them (`cli::temporal_violated`).

`TLCExt!CounterExample` is the empty graph except in a POSTCONDITION after a violation. TLC evaluates
the postconditions then too, once it has printed the violation, with the behaviour as
`CounterExample` (`liveness::postconditions_after`, `counterexample_of`: the states with their
positions, the steps with TLC's record of their action, the step that closes a lasso; the states as
the ALIAS shows them where TLC applies it). A postcondition may print, so the call is made where the
violation has been printed: in `cli::report` after the trace (twice for a deadlock that also completes
a temporal counterexample), in simulation after its statistics, and before the result line with
`-json` and in the WebAssembly API. A postcondition that does not hold is reported; the result of the
run stays the violation. After an error in the specification (an evaluation that fails, an assumption)
none is evaluated, as in TLC; but TLC's simulator evaluates them also after an evaluation that fails
while it generates a behaviour, with the behaviour up to there (`SimOutcome::postconditions`,
`liveness::postconditions_with`).

## The coverage report

`-coverage` prints the lines of TLC's report (CostModelCreator.report) about the initial predicates
and the actions: `distinct:generated`. Nothing is counted without it (`Checker::cover` is None), and
the search loop pays for nothing but that test once per state expanded. The parts:

- **What a line is called and which actions share it** is decided where `Next` is split
  (`model::Cover`, `InDef` in `Builder::split`, `process_spec` for the initial predicates): TLC names
  an action after the definition it is in, with the position of the part in parentheses when it is
  not the whole body, and it does not take apart an operator of an instance with substitutions or a
  conjunction with one item. An operator of a LET is a definition like any other: taken apart, and
  the actions named after it with its arguments, when the arguments are constants; one action named
  after it, located where it is applied, when they are not (TLC: `Tool.getActionsAppl`). Actions
  with the same `Cover::key` are one line; those that are also `held` are one action to TLC, which
  matters below. The positions need the left-hand side of a definition (`Def::head`,
  `DefNode::head`, `InstNode::head`) and where a list of one item is, from its bullet to the end of
  the item (`Wrap::Bullet`). Labels are made only when the report is (`Cover::label`).
  The search still has the parts as actions of their own, so what a trace, `-dump dot,actionlabels`,
  `-json`, `TLCGet("spec")` and `TLCExt!CounterExample` call a step is set where the report's line
  is: `Builder::hold` gives every part the name, the parameters and the position of the one action
  they are to TLC (an operator of an instance: its name with the parameters of the instances before
  its own, at the INSTANCE statement; a list of one item: the definition it is in, from the bullet).
  A parameter of an instance and one of its operator may have one name: the step shows both values,
  TLC's record of the action and the edge of the dot file only the first (`Action::context`).
  `Action::part` keeps what a part is by itself, name, parameters and position, which is what
  `conform` matches an observation's action against and shows.
- **Generated**: the action of every successor, as the search has it (`succ_act`). The sequential
  loop only keeps the actions of the last state's successors (`Tally::last`) and counts them when
  the next state is expanded or at the end, as many as the search got to before it stopped
  (`Tally::settle`). A worker sends them with its chunk (`ChunkOut::acts`) and the merge counts
  them state by state (`merge_state`, `level_ids`), so the figures do not depend on the workers.
- **Distinct** is not counted: it is the number of states whose first action is that one
  (`Checker::act`), at the end, and the states that only the second pass over an evaluation error
  came to (`Tally::found_again`).
- **Initial predicates** (`each_init` with a tally): a state counts for the predicate that gave its
  last variable a value, and so does a complete state that a later conjunct rejects
  (`Evaluator::init_unsat`). The figures are those up to the state the run ends with, so with
  `-coverage` the initial states are checked as they are found, also with several workers
  (`compute_init`, `collect`). After an evaluation error there, TLC enumerates them once more up to
  that state (`init_failed`).
- **After a violation** TLC generates states again and counts them: to print the behaviour and for
  the postconditions (`Checker::cover_behaviour`), and in its second pass over the state of an
  evaluation error (`second_pass`, and `run` for the behaviour printed before it). For a step it
  takes its own actions in order, all successors of each, up to the first action that gives the
  state (`cover_replay`, `tlc_actions`). When an action failed before the state had a successor,
  TLC's worker goes on to the deadlock check and generates the behaviour once more (`second_pass`,
  `stuck`). A successor with an undefined variable is counted too, and the step to it
  (`cover_behaviour`, "incomplete"). The behaviour has to be the one TLC prints for the figures to
  be TLC's. The actions are evaluated with a host that does not print (`host::Quiet`): the option
  adds the report to the output and nothing else.
- **Printing** (`Reporter::coverage` in `cli.rs`): once, in front of the final progress line and the
  state counts, wherever `report` prints those; `-json` adds the member `coverage`.

Not modelled: see CONFORMANCE.md (the other lines of TLC's report, simulation, what TLC generates
again for a tableau). `test/coverage.test.ts` has TLC's lines for the models in `test/coverage`.

## The state store

By default every state the search finds stays in memory until the run ends. With a state store
(`-store sqlite:FILE`, or `store` in the JavaScript API) the states are kept in a SQLite database
instead, and the result is the same: verdict, counts, depth, counterexample.

- **Providers.** The search talks to `store::StateStore` (`put_chunk`, `get_chunk`), which knows nothing
  of states. `store::sql::SqlStore` implements it with one table and three statements (`store::sql`),
  restricted to what a Durable Object's SQLite storage accepts, over anything that runs a statement
  (`Sql`): rusqlite on a file (`sql::File`, cargo feature `sqlite`), or the `exec` of an object handed
  in from JavaScript (`wasm.rs`, `JsSql`). Memory is not a provider: with `CheckOptions::store` None
  nothing in `store.rs` is called.
- **Chunks.** `Stored` encodes each new state (`codec.rs`, the encoding the parallel search uses) as a
  record with its parent and action, and hands the provider a chunk once its records hold 64 kB. A
  chunk ends with the offsets of its records and a checksum, so a provider that returns other bytes
  is an error, not a wrong result. The states not yet in a full chunk are in memory.
- **Reads.** The queue reads chunks in order (`Stored::next`). Traces, temporal properties and `-dump`
  read states in any order through `Checker::state_at` (`Stored::get`, which keeps the last 64 chunks).
  With a store `Checker.states` holds a placeholder for every state, as in id mode: every read of a
  state must go through `state_at`.
- **What it costs.** Nothing may keep every state alive, so with a store the search runs on one worker,
  on values, without interning them and without the step cache (whose keys are ids of interned
  values). Where the id search is what makes a model fast, a store is several times slower.
- **What stays in memory.** The fingerprint set, `parent`, `act` and a placeholder per state (40 to 65 bytes
  per state); the recorded graph, with temporal properties or `-dump` (its steps, and under VIEW or
  SYMMETRY the state every step leads to as a row of ids, the one case in which a check with a store
  interns values); a state with a value that has no encoding (an
  operator, a lazy function, a set defined by a predicate), which is kept as it is.
- **Failures.** The provider's first failure ends the search with "The state store failed: ..." and
  no trace, and nothing more is asked of it. A failure while a trace or a temporal property reads a
  state ends the process (`store::fatal`).
- **Scope.** The database is the working storage of one run: records hold codes for ids of this
  process's string table (`codec::put_str`), and a check empties the table when it starts. Continuing
  a run from its database and a fingerprint set outside memory are not implemented.

## Liveness checking

With temporal properties the search records the state graph (`Checker::steps`: for every expanded
state the states its steps lead to and their actions, in flat arrays, eight bytes per step; with VIEW or
SYMMETRY also the state each step really leads to, as a row of value ids). `liveness.rs` turns the negation of "fairness implies the
properties" into a disjunction of branches, each a tableau formula plus possible-error models of `[]<>`
and `<>[]` conditions, as TLC does. A check (`check_group`) builds the product of the state graph and the
tableau, finds its strongly connected components (edges that break a `<>[]` condition are left out) and
looks for one that fulfils every promise and every `[]<>` condition.

Which component, which way into it and which cycle are TLC's choices, and they are made again once a
violation is known (`Liveness::tlc_choice`; a run without a violation does none of this). TLC checks
the models one after the other, each over the whole graph (`LiveWorker.checkSccs`): a depth-first
search from the initial nodes that follows the last edge of a node first and puts off what lies
behind an edge the model rules out, and the first component completed that fulfils the model is the
one (`tlc_search`; models that rule out the same edges meet the same components in the same order,
so one search does for all of them). The counterexample is a shortest path to the node the component was entered by,
then a walk from there that goes for each condition in turn and a shortest way back
(`tlc_trace`, after `printTrace`, `dfsPostFix` and `bfsPostFix`); a walk that goes nowhere is
printed as stuttering. All of this depends on the order of a node's edges. TLC has the successors
of a state in the order of a hash table of fingerprints, which differs with `-fp` and cannot be
followed; only a node first met after its state was expanded gets its edges in an order of TLC's
own, the stuttering step first and then the steps by action (`tlc_order`), and without a tableau
there is one node per state. So the counterexample is TLC's where TLC prints the same one whatever
`-fp` is (measured with six values of `-fp` on two corpora of small models whose predicates can
always be evaluated: all 100 such configurations with and without a VIEW, 9 of 11 under SYMMETRY,
where every step is an edge here and TLC leaves some out), and one built by the same rules otherwise, which need not be one TLC prints
(it is one of the six in 309 of 469 such configurations, 28 of 69 under SYMMETRY). Not followed:
when the way back ends in a state with the fingerprint of the first one, TLC prints that state again
and a stuttering line. If the second search fails (it may ask for a predicate in a state where the
first did not, and that may be an error), the counterexample is the old one: a shortest path into
the component the first search found and a cycle through its witnesses (`counterexample`). The
second search is one more pass over the graph for each group of models up to the one violated. It
costs about what the old search for the lasso did: on models of 20,000 states with trivial steps a
run that finds a violation takes from 19 % fewer to 1.8 % more instructions than before (the most
for a `~>` property, where the graph has a tableau; the behaviour printed is another one and often
shorter, which is most of the difference), and a run that finds none does the same work as before.

Where the values of the predicates come from is one of two things, decided before the search
(`PreparedLiveness::plan`, in `model_check`):

- **The states are kept.** Predicates, actions and `ENABLED` are evaluated by the check on the states
  themselves, when it asks for them, which the checker keeps as rows of ids ("Which states are kept";
  `Liveness::state` builds the one asked for in a state it keeps and uses again,
  `Checker::state_into`), and remembered per state and per edge.
- **The states are not kept** (`Checker::bits`, `LiveBits`), as in TLC, which evaluates every
  predicate when a state or a step is found and writes only fingerprints, truth values and edges
  (LiveCheck.addNextState, OrderOfSolution.checkState / checkAction, GraphNode). When a state has
  been expanded, the thread that expanded it evaluates the state predicates in it, as far as a check
  can ask for them: the predicates of a tableau particle in order up to the first that is false, a
  `[]<>` state condition in full (`LivePlan::eval_state`; the check evaluates the same expressions
  in the same order, so it asks for nothing else). The atoms of `WF_v(A)` and `SF_v(A)` are not
  evaluated at all. TLC evaluates `<<A>>_v` on every step and its `ENABLED` in every state, for every
  fairness condition, while a check on kept states evaluates only what it comes to ask; on a model
  with six conditions that is 13 times as many evaluations and more time than the search takes. But
  when `A` is a disjunction of actions of the next-state relation (`disjuncts` splits it as
  `Model::split` splits `Next`; an action is known again by its expression and the values its context
  binds) and `v` is a tuple of variables, the search has computed both: `<<A>>_v` holds on a step
  from `s` to `t` iff one of those actions gave `t` as a successor of `s` and a variable of `v`
  differs, and its `ENABLED` in `s` iff there is such a step (`LiveBits::state_done`; only a step by
  such an action is asked whether it changes `v`, `LivePlan::step_word`). The graph is
  recorded there too, with these values, in the arrays the check works on, and not in
  `Checker::steps`; the states are released once expanded (`lean`). A value that does not fit in a
  truth value is left open: a predicate whose evaluation failed, a comparison of `v` with `v'` that
  fails. If a check asks for it, the state is found again (`Checker::state_again`: the steps of the
  search to it, as for the counterexample of a safety check) and the predicate is evaluated in it,
  so the failure is reported as on kept states ("An expression that cannot be evaluated":
  `first_failure` asks in states found again, and `Checker::live_failed` counts the steps up to the
  state TLC stops at by taking them again). The states of a counterexample are found again in the
  same way, each by the search's own path to it: that is the state kept for its fingerprint, also
  under a VIEW or SYMMETRY.

  What this costs and what it saves: the search pays for every predicate in every state, and for a
  comparison of `v` on every step by an action of a fairness condition; it no longer makes rows of
  the states, and the check no longer builds states or evaluates `ENABLED`. Where the check on kept
  states would have asked for few predicates, that is a loss, so one such case is left to it: a
  property of the form `P => F` with a state predicate `P` (a tableau particle with predicates that
  only an initial state can be in), which is checked only in the states reached from the initial
  states where `P` holds. One loss remains: a search that ends with a violated invariant or a
  deadlock has evaluated the predicates of the states expanded since the last periodic check for
  nothing (EWD840 with N = 7, which deadlocks at 78,376 states after a check at 65,536: 1.0 % more
  instructions; with N = 8, 349,592 states after a check at 262,144: 1.4 % more; with N = 10, 6.7
  million states after a check at 4.2 million: about 5 % more time). And the states the search has still to
  expand are values then, not rows of ids: where states share most of their values that is more than
  all the rows were (Gossip with 482,756 states: 193 MB at the peak instead of 160 MB with one worker).

  The states are kept for such a property, and when the formulas have an action-level atom that is not of this kind (an
  explicit `<<A>>_v` or `[A]_v` in a property, fairness of an action that is not made of actions of
  `Next`, or under an INSTANCE), fairness together with a CONSTRAINT or ACTION_CONSTRAINT (a
  successor outside the model enables an action and is not a step), a predicate that may have an
  effect or give another value when evaluated again (`compile::same_again_in`: what its LET
  definitions and arguments stand for counts too), a property checked during the search by `Onfly`
  (it walks back through expanded states), `-lncheck off` (no check will ask), `-dump`, a state store, `Trace`, simulation, or when
  taking a step again may have an effect ("Which states are kept"). `test/liveness.test.ts` compares
  the two on the same models.

What a check holds while it runs, beyond the states and the steps: its own copy of the graph without
repeated steps and with the stuttering step (`e_to`, `e_act`: eight bytes per edge, kept with the
predicates' values from one periodic check to the next, `Kept`; without the states this is the only
copy, `LiveBits`), a byte per state or edge for every predicate evaluated, and for one branch at a time the
product graph, which has several times the edges of the state graph: per node its state, particle
and first edge, per edge the node it leads to and which edge of the state it comes from (`Adj`,
`Places`: five bytes where a state has at most 256 edges), and the arrays of the component search.
On a model of 1.27 million states and 6.5 million steps with six branches of three particles that is
about 380 MB of the 580 MB allocated at the peak (670 MB resident); the product's edges are the
largest part of it.

Under a VIEW the graph is the one TLC builds, not the graph of the states (`Liveness::view_product`;
docs/TLC_NOTES.md 7.5 says what TLC does and where it was read). TLC has one node for each value of the
view and particle, and one edge per pair of nodes, but it evaluates the tableau's predicates in the
state a step really leads to, and it expands a pair first met after its class was expanded from that
state, not from the one the search kept. So the product is built by following TLC's order: the classes
in the order of their numbers, the steps of each in the order of its actions, and a state that is not
the kept one of its class (`Liveness::extra`, numbered after the kept ones) gets its own steps from
`Checker::steps_from`. What this gives is TLC's verdict, which is not always the one of the
specification: a behaviour through a state that was not kept may be missing or cut short. Without the
states (`LiveBits`) the search also evaluates the particle predicates in every state a step leads to
(`LivePlan::eval_step`, a row per step in `LiveBits::step_rows`), and a state that is asked for
anything else is found again by taking the step again. `Onfly` follows the same pairs
(`OnflyGroup::step_view`; a node of a state the search has not met yet waits by its fingerprint,
`unmet`). The printed state of a node is the first successor of the state printed
before it that has the node's fingerprint (`view_shown`), as TLC recovers it. When there is none (the
graph has the step of another state with that view) TLC fails, and so does the run here: a liveness
check ends with TLC's exception and exit status 1 (`not_recovered`); during the search TLC drops the
counterexample and goes on with graphs that lack something (`Checker::onfly_lost`, which
`view_product` takes into account). Which counterexample is printed is TLC's choice only where TLC's
does not depend on `-fp` (see above), so the run may fail this way where TLC prints another one, or
the reverse. SYMMETRY is not treated
this way: every step is an edge there, as before. Cost on `test/liveness/Padded` (N = 6, K = 5,
P = 600, `Fair`, `Finishes`, `VIEW View`, 46,656 states, one worker): 10.90 instead of 10.31 billion
instructions, 104 instead of 102 MB; with the states kept (P = 100 and a CONSTRAINT) 5.49 instead of
4.85 billion, 139 instead of 135 MB. Without a VIEW nothing changes (the same model, 233,281 states:
14.76 and 14.80 billion).

A formula that reads `TLCGet("level")` is checked on TLC's graph in the same way
(`Checker::live_levels`, set by `model_check` when a predicate or an action of the formulas reaches
the operator, `compile::reads_level`; docs/TLC_NOTES.md 7.6 says which level TLC has where). The level
is not a property of a state: TLC evaluates in the state object it holds, which is the state of the
search when a state is expanded and a state one level on for each of its steps, so a state reached
again at another level is to the graph what a state with the same view is under a VIEW. The states
and the states the steps lead to are kept (no `LiveBits`), `Liveness::view` is set, and
`view_product` and `step_view` do what they do under a VIEW with a level for each state
(`Liveness::level`, `extra_lvl`): every evaluation of a predicate, an action, a tableau predicate
(`step_cons`, `consistent_at`) or the steps of a state that is not the kept one (`add_extra`) runs
under a `LevelAt`, which sets `Stats::level` and `Stats::next_level` (the level of the primed state
where it is not one more: the stuttering step) and puts back what the search had. Two things are
TLC's and not the VIEW's: where a step of a kept state leads to that state, the graph has no
stuttering step for it (`Liveness::twin`), and a predicate with `TLCGet("level")` and no variable is
an atom, not a constant (`to_live`). In a counterexample the level is the place of the state
(`on_lasso`, `view_shown`). Which counterexample is printed is TLC's choice on this graph as on any
other: `tlc_choice` asks every predicate of the state of a node, which has its level (`eval_le`),
and follows the edges in the order `view_product` gave them. On `test/liveness/Levels` (131 violated
configurations, 23 values of `-fp`) TLC prints one counterexample whatever `-fp` is in 46 and one
that depends on it in 85: the one printed here is TLC's in all of the 46 (in 39 with the lasso
through the witnesses) and one of TLC's 23 in 74 of the 85 (in 34). Not under SYMMETRY, where the graph is not TLC's either, and not in
simulation, which checks each behaviour as a graph of its own: there the formulas are read as before
(`Liveness::tlc_level`). A model
whose formulas do not read the level takes none of this: `reads_level` walks the formulas once
before the search, and `at_level` is a test of a flag (`test/liveness/Padded`, 133,931 states
generated: 1,736.81 instead of 1,736.22 million instructions without the states, 2,343.7 instead
of 2,341.9 million with them, the means of four runs that differ by up to 2.4 million;
`test/liveness/Gossip` with one check at the end and no step cache 4,860.8 instead of 4,854.5
million, all of it in `check_group`, whose loops the compiler lays out with a few more moves
between registers and the stack).

When the check runs is TLC's `-lncheck` (`CheckOptions::lncheck`):

- `final`: once, on the complete graph.
- default: also during the search, on the graph of the states expanded so far (`liveness::periodic`). A
  state that is not expanded yet is not a node, as in TLC, so the partial graph is a subgraph of the
  complete one and a lasso found in it is a counterexample. The run stops there with exit status 13.
- `off`: never (TLC reports success).

One kind of violation does not wait for any of these checks, in TLC and here (`Onfly`, `liveness::expanded`):
when the specification puts no `[]<>` or `<>[]` condition on a counterexample (no fairness) and the
property is safety-shaped, as `[](P => []Q)` is, a counterexample is a finite behaviour followed by
stuttering. The branch's tableau then has the empty particle, and the graph of (state, particle) pairs is
followed during the search, as far as the expanded states go; when a state has just been expanded and a
pair at it has the empty particle as a tableau successor, the path to that pair is reported: no stuttering
line, exit status 12, and after a deadlock at the same state if there is one. The predicates of such a
branch are therefore evaluated once more than in the checks of the graph; other models pay one test per
expanded state. `Checker::search` and the merge of `Par::level` call it at the same point, after the
successors of the state are recorded (in parallel, in `Par::merge_checked`, below).

TLC decides by the clock when a periodic check happens: 3 s after the search starts, then once a minute,
if the graph grew by more than 10 % and liveness checking has taken under 20 % of the run time
(`ModelChecker.doPeriodicWork`, `LiveCheck.doLiveCheck`). So with the default TLC's output, its
counterexample and, when it stops early, its state counts differ from run to run. everystate counts
states instead: the first check runs when `LNCHECK_FIRST` = 65536 states have been expanded (TLC has
between 700 and 320,000 after its 3 s, depending on the model), the following ones at every growth by
`LNCHECK_GROWTH` = 4. The check runs between
two expansions, at exactly that count, so the result is the same on every machine and with any number of
workers, and a model with fewer than 65536 states behaves as with `-lncheck final`. The factor bounds the
cost: a check keeps the graph arrays and every evaluated predicate for the next one (`Kept`), so what is
repeated is the product graph and the component search, and the periodic checks together walk at most a
third of what the final check walks, or four thirds when the search ends right after one. On
`test/liveness/LnShallow` with 2,000,000 states and a property that holds this is 0.9 s of a 10 s run.

`Checker::search` asks `sid == live_next` before it expands state `sid`; `Par::level` asks the same in
the merge (`merge_checked`), after bringing the checker to the state the one-thread search has at that
point (`head`, depth, the states below `sid` rebuilt from their serialised form). The two must stay in
step. While temporal properties are checked during the search (`Checker::checks_during_search`), a
level is merged at its end only, one state at a time, and never by `level_ids` (which records no graph).
`EVERYSTATE_LNCHECK_FIRST` moves the first check, which is how the tests exercise it on small models.

### What must change together

- **Semantics of an expression or an action** (`eval.rs`): check whether `compile.rs` compiles that
  construct itself. If it does, change both, or make the compiler fall back for it. The list of what falls
  back is the set of `fb(...)` / `fb_act(...)` call sites.
- **What an action reads or how it assigns** in compiled code: the step cache's recording (`Rec`, `Loc`,
  `DOp` in `compile.rs` and `stepcache.rs`) must describe it, or the unit must mark the evaluation as not
  storable (`rec.bad`).
- **A new operator with an effect or an order-dependent result**: it must call `worker_impure` (and
  return `impure_err` on a worker), and its module must stay out of `pure_module` in `compile.rs`.
- **The loop body of `Checker::search`** (constraints, fingerprint, invariants, action properties, the
  order of `TLCGet("level")` updates) and `par::expand` / `par::expand_init`: they are two copies of the
  same steps and must stay in step.
- **What the search does with a successor** and `Checker::second_look`, which does the same without
  reporting or storing anything, for the counts TLC has after an evaluation error.
- **The invariants of a state**: a compiled invariant is right only where those before it hold, so
  nothing runs one by itself: the search and the workers call `Checker::broken_invariant` (see "Compiled
  plans").
- **Where a periodic liveness check may run**: `Checker::search` and `Par::merge_checked` test
  `sid == live_next` at the same point, before state `sid` is expanded; both call `liveness::expanded`
  after state `sid` is expanded when `onfly` is set.
- **The search on ids and the search on values**: `successors_ids` must give the successors, in the
  order, that `successors_flat` gives; `par::expand_ids` mirrors the id loop of `Checker::search`.
- **The fingerprint** (`value_word`, `Hasher`, `var_term`, `fp_finish`): `fingerprint`, `row_fingerprint`
  and `parent_terms` must agree; `par.rs` uses the same functions. The words of composite values
  (`fn_tag`, `set_tag`, `entry_term`, `elem_term`) and what the step cache derives from them (`IdOp`,
  `key_shift`, `stepcache::delta_word`, `compile::delta_fingerprint`) must give the same word as the
  value computed whole; `EVERYSTATE_VERIFY_DELTAS=1` checks it during a run.
- **The value representation**: `codec.rs` serialises every variant (`T_*` tags); `stepcache::vsize` sizes
  them; `checker::permute` maps model values through them.
- **The order of a set's elements**: `SetV::walk` must give what `SetV::elems` gives, in the same
  order, whether or not it builds the set (CHOOSE and the order of successors depend on it), and
  `SetV::walked_at` the element at a position in that order. A caller of `walk` that keeps a value
  per element belongs on `elems` (`Evaluator::for_bindings`).
- **Where a new state is kept**: `compute_init` and the loop of `Checker::search` push it as a row of
  ids (`idmode`, and `rows` for a recorded graph), to the state store (`ext`) or to `states`;
  `state_at` reads all three (and the parallel search's bytes), and gives the placeholder for a state
  that was released ("Which states are kept"). With `rows` the parallel search must have made every
  state a row (`Par::to_rows`) before the sequential loop expands or stores one: `Par::materialize`
  does, wherever it hands a level back. A place that numbers a state in a model that reads `Trace`
  also calls `log_state`.
- **Temporal properties without the states** (`Checker::bits`): the loop of `Checker::search` and
  `par::expand` evaluate the row of a state at the same point, when it is expanded
  (`LivePlan::eval_state`), and give every step in the model its word (`LivePlan::step_word`, and
  under VIEW or SYMMETRY its class); `Checker::search` and `par::merge_state` hand them to
  `LiveBits::state_done` once per expanded state, in the order of the state numbers. `state_done`
  must make the edges that `Liveness::build_graph` makes of recorded steps (one per state reached,
  or one per step when the states the steps lead to are told apart; then the stuttering step), since
  the counterexample depends on their order. A worker makes its own `LivePlan` from its own copy of
  the model, so `PreparedLiveness::new` and `plan` must number atoms and places the same way on every
  thread. With debug assertions the sequential loop evaluates every derived fairness atom as well and
  compares (`LivePlan::verify`).
- **The graph under a VIEW**: `Liveness::view_product` (the checks of the graph) and
  `OnflyGroup::step_view` (during the search) follow one order of TLC's and must give the same pairs
  and edges, and stop at the same node (`hit`); the search without the states evaluates in the state of every step what `step_cons`
  reads (`LivePlan::eval_step` in `Checker::search` and `par::expand`, handed over in `ChunkOut::slive`
  and `par::merge_state`). `test/liveness.test.ts` (Turns, Flips, Unkept) compares all of them.
  With `Checker::live_levels` both also give every state they evaluate in the level TLC has for it
  (`LevelAt`), and leave out the same stuttering steps (`Liveness::twin`); `Levels` compares them.
- **The recorded graph** (`Steps`): `begin` is called once for every expanded state, in the order of the
  state numbers, by the loop of `Checker::search` and by `par::merge_state`, and `push_real` once per
  step when the real successor states are kept. `liveness::build_graph` and `eval_le` rely on it: with
  real successor states the edges of a state are its recorded steps in their order, then stuttering.
- **Where something is evaluated in a state of a behaviour**: outside the expansion of a state by
  `Checker::search`, say which behaviour leads there (`trace_here`), or `Trace` is that of the last
  place that did.
- **The statements of the state store** (`store::sql`) are listed in `test/store.test.ts`, which fails
  on any other statement.

## Soundness rules that are easy to break

Where a rule was learned from a bug, the bug is named.

1. **A lazy filtered set must count its state reads when it is made, and be enumerated when it is
   assigned to a variable.** `{x \in S : P(x)}` over a base that is not explicit (`S` a product, a
   function set, `SUBSET`, ...) is kept as `SetK::Filter` with the context and the states it was made in;
   `P` is evaluated later. Two bugs came from that (issues #3, #10, #15, #18; fixed in 0.4.2, commit
   93212bf; cases in `test/regress/cases.mjs`). First, making the set did not count as reading the state,
   so a definition or LET cell holding it was cached as a constant and reused in later states: missed and
   false invariant violations, wrong counts. Now `eval.rs` (`E::SetFilter`) bumps `st_touch` / `pr_touch`
   by the level of the predicate at creation, and that level includes what the local names in the
   predicate stand for when that is delayed (an operator argument, a LET definition, the substitution
   of an instance: `delayed_level`; issue #45, where such a name read the state and the set was still
   taken for a constant). A zero-argument definition is also cached only when its level is constant, as
   TLC does. Second, assigned to a variable, the set kept a reference to
   the next-state buffer, which is blank again by the time the state is fingerprinted. Now every
   assignment to a variable goes through `Evaluator::settle`, which enumerates such sets; the compiled
   assignment paths call it too. If you add a way to assign a variable, call `settle`.

2. **A cached value is valid for one state, identified by state id.** Thunks and LET cells
   (`force_cell`) record, with the value, whether computing it read the state (`st_touch`, `pr_touch`
   counters compared before and after): no read means constant (`ANY`), otherwise the value is tied to
   `cur.id` and is not reused in init mode or under a prime. Anything that reads the state without going
   through the variable lookup must bump the counter (rule 1 is the case that was missed; `TLCGet`,
   `Trace` and `CounterExample` do it in `stdlib.rs`). `LazyFcn` memoises recursive functions under the same test.
   State buffers are reused during enumeration, so never key a cache on a buffer's address.

3. **String order is TLC's interning order** (see "String order"). Breaking it does not crash; it changes
   which element CHOOSE picks and the order of successors, so traces and sometimes counts differ from TLC.

4. **A cache compares full keys; a hash only finds the entry.** A step-cache hit compares the unit, the
   bound ids, the template version and the id found at every location; ids of one table are equal
   exactly when the values are (see "Value ids"). The symmetry memo (`permute_memo`)
   confirms with `val_eq`. The exception is the fingerprint set itself, which is 64-bit hashes only, as
   in TLC, with the collision probability printed. TLC's own `Unicode*Fingerprint` tests show what a
   weak hash does there: TLC fingerprints strings by their low bytes and drops reachable states;
   everystate deliberately does not copy that (CONFORMANCE.md).

5. **Compiled code must not have effects** before it is known to succeed, because a failed attempt is
   redone by the tree-walker (see "Compiled plans"). The same holds for worker threads, whose work may be
   thrown away and redone sequentially.

6. **Operator parameters are evaluated lazily and only where used**, as in TLC: `Op(f, 1) == f[1]`
   applied to a function constructor computes one point (`test/regress/port/LazyParam.tla` divides by zero
   otherwise). The compiler binds parameters by name for the same reason.

## Environment variables

Read by the binary:

| variable | effect |
|---|---|
| `EVERYSTATE_EVAL=tree` | Tree-walker only: no compiled plans, no step cache. |
| `EVERYSTATE_STEP_CACHE` | `off`: no step cache. `always`: every unit uses it whether or not it pays (testing). `on`: as the default, and also with `EVERYSTATE_EVAL=tree` (which then still compiles). |
| `EVERYSTATE_STEP_CACHE_MB` | Budget of the step cache per worker in MB (default 32); also what a trial may add to the table of values on a thread that keeps no states. |
| `EVERYSTATE_EVAL_STATS` | Print on standard error, at the end, how many evaluations were compiled, redone or fell back, and the step cache's counters. |
| `EVERYSTATE_EVAL_DEBUG` | Print why an action is not compiled, each fallback site the first time it runs, and with `EVERYSTATE_EVAL_STATS` the verdict per unit. |
| `EVERYSTATE_PAR_MIN` | Smallest level searched in parallel (default 64); setting it also starts the workers at once. Test hook. |
| `EVERYSTATE_PAR_CHUNK` | States per unit of work handed to a worker (default: chosen per level). Test hook. |
| `EVERYSTATE_PAR_DEBUG` | Print what the workers did, on standard error (every line starts with `par`). |
| `EVERYSTATE_VERIFY_DELTAS` | Check every fingerprint the step cache computes from changes against the one of the successor built (testing; slow). |
| `EVERYSTATE_LNCHECK_FIRST` | Number of expanded states at the first periodic liveness check (default 65536). Test hook. |
| `EVERYSTATE_STORE_CHUNK` | Bytes per chunk of `-store sqlite:FILE` (default 65536). Test hook: with small chunks a small model reads its states back from the database. |
| `EVERYSTATE_SIM_REPLAY=1` | Simulation replays every trace it reports against the exhaustive successor function (self-check used by `scripts/gates/simulate-check.mjs`). |
| `EVERYSTATE_DEBUG_ASSUMES` | Report every failing ASSUME instead of stopping at the first; `=2` also lists each one checked. |

Read by the launcher and the scripts:

| variable | effect |
|---|---|
| `EVERYSTATE_BINARY` | `bin/everystate.mjs`: the native binary to run instead of `native/<platform>-<arch>/`. |
| `EVERYSTATE_REFS` | Where the reference material is (default `refs/`); see `scripts/refs.mjs`, `scripts/fetch-refs.sh`. |
| `EVERYSTATE_CMD` | The binary the gate scripts test (default `target/release/everystate`). |
| `EVERYSTATE_JAVA_CMD` | `statechart-corpus.mjs`: the command that stands in for `java` (default `<binary> java`). |
| `EVERYSTATE_TLA2TOOLS_URL` | `fetch-refs.sh`: an address to download the pinned `tla2tools.jar` from; accepted only with the pinned SHA-256. |

## Tests and gates

`npm test` needs only the built binary and `wasm/everystate.wasm`: unit tests of the CLI, pretty-printer,
PlusCal translator, simulation, conformance, liveness (`liveness.test.ts`, `lncheck.test.ts`), the coverage report (`coverage.test.ts`) and the WebAssembly API (`test/*.test.ts`), the
regression suite (`test/regress.test.ts`), the community-module fixtures (`test/community.mjs`) and the
worker tests (`test/workers.mjs`). `test/store.test.ts` compares the state store with memory; its
native half runs only when the binary was built with `--features sqlite` (CI builds that after the
default build and runs the file again), its WebAssembly half needs `node:sqlite` (Node 22.13 or later).

`npm run gates` (`scripts/gates.mjs`) runs that and the conformance gates against reference material
fetched by `scripts/fetch-refs.sh`: the tlaplus/Examples manifests, the statechart corpus, workers against
one worker, the PlusCal corpus, and TLC's own test models (`--skip tlc` leaves the last one out). All of
it takes about twelve minutes on four cores. CONFORMANCE.md says what each compares. `.github/workflows/gates.yml` runs the gates
except `tlc` on every pull request.

The regression suite runs every case under five settings (default, tree-walker, no step cache, step cache
forced, two workers) and requires the exit status and state counts that Java TLC gave
(`test/regress/expected.json`). To add a case, add it to `test/regress/cases.mjs` (inline, or as files
under `test/regress/`), run TLC on it (`scripts/tlc.sh`), and record TLC's exit status and counts in
`expected.json`. If everystate disagrees with TLC, the case does not go in until it agrees.

## Debugging a wrong state count or verdict

The paths above must agree, so the first question is which of them is wrong.

1. Run the model with `EVERYSTATE_EVAL=tree`, with `EVERYSTATE_STEP_CACHE=off`, with
   `EVERYSTATE_STEP_CACHE=always`, and with `-workers 2`. If the tree-walker agrees with TLC and another
   setting does not, the bug is in that layer (compiler, step cache, parallel merge) and the tree-walker
   is your oracle. If the tree-walker disagrees with TLC, the bug is in `eval.rs`, `value.rs`, `model.rs`
   or the standard modules.
2. Compare with TLC: `scripts/tlc.sh /abs/path/Spec.tla Spec.cfg` runs the reference jar. `-dump dot
   file.dot` on both sides gives the two state graphs. Shrink the spec until the difference is one state.
3. `EVERYSTATE_EVAL_DEBUG=1 EVERYSTATE_EVAL_STATS=1` shows what was compiled, what fell back and what the
   step cache did.
4. Across a corpus: `node scripts/gates/engine-diff.mjs --a SIDE --b SIDE --corpus examples,bench,tlc`
   runs two builds or two settings on every model and requires identical output (JSON result with the full
   trace, and the text). A side is a binary path, `env:EVERYSTATE_EVAL=tree` or `flags:-workers 4`; for
   the state store, `--b "flags:-store sqlite:/tmp/diff.db" --jobs 1 --env EVERYSTATE_STORE_CHUNK=2000`
   against the same binary.
5. `node scripts/gates/fuzz-specs.mjs --a SIDE --b SIDE --n 2000` does the same on random small
   specifications; `--keep DIR` keeps them. `scripts/gates/pcal-fuzz.mjs` fuzzes the PlusCal translator.
6. When it is fixed, add the shrunken spec to the regression suite with TLC's numbers.

A wrong count with a right verdict is most often rule 1 or 2 above (a value cached across states), or
string order (rule 3) when the difference is in a trace or a CHOOSE.

## Adding an operator or a module

A module TLC implements in Java (or that should be fast) is implemented in Rust:

- **A standard module** is built in `stdlib::build_stdlib` with the `MB` builder: `m.op(name, arity,
  |ev, args| ...)`, `op_ops` when some arguments are operators (bit mask), `op_lazy` when the operator must
  receive unevaluated thunks, `val` for a constant. Arguments arrive evaluated unless `lazy`.
- **An operator of a bundled TLA+ module** (CommunityModules) keeps its TLA+ definition in `lib/*.tla`
  and gets a native override: add a tuple `(module, operator, operator-argument mask, lazy, function)` to
  `overrides()` in `stdlib.rs` (hot operators) or `community.rs`. `apply_overrides` replaces the
  definition when the module is loaded. Without an override the TLA+ definition is evaluated.
- **A new bundled module**: put `Name.tla` in `lib/` and run `node scripts/export-lib.mjs` (no argument)
  to regenerate `src/bundled.rs`.

Rules for the implementation: report errors with TLC's wording (the tests compare text); reach files,
environment and processes only through `ev.host`; if the operator has an effect or its result depends on
the order of exploration, start with `if worker_impure("...") { return impure_err(); }` and bump
`ev.st_touch` if its result may differ between states (see rule 2); do not add its module to
`pure_module`. Then add a fixture under `test/community/` or a case to the regression suite, with TLC's
result.

## Releases

1. A pull request that changes what users get adds a changeset: `npx changeset`, pick patch / minor /
   major, one line for the changelog (`.changeset/README.md`).
2. On every push to `main`, `.github/workflows/version.yml` opens or updates the "Version Packages" pull
   request. It runs `npm run version`: `changeset version` bumps `package.json` and `CHANGELOG.md`, and
   `scripts/release/sync-version.mjs` copies the version to `Cargo.toml` and `Cargo.lock`.
3. Merging that pull request changes `package.json` on `main`, which starts
   `.github/workflows/release.yml`. It builds the native binary for five targets, rebuilds the
   WebAssembly module, runs `npm test`, and publishes to npm only if that version is not there yet
   (trusted publishing, no stored token). Then it attaches the binaries to a GitHub release `vX.Y.Z`,
   updates the Homebrew formula in `mattzcarey/homebrew-tap` (`scripts/release/brew-formula.mjs`; needs
   the secret `HOMEBREW_TAP_TOKEN`, skipped without it) and publishes the crate to crates.io (trusted
   publishing).
4. Before merging the Version pull request, run `npm run gates` locally including `tlc`; CI does not run
   that gate.

Every GitHub Action in every workflow is pinned to a full commit SHA with the version in a comment. A tag
or branch can be moved by whoever controls the action, and the publish jobs can mint the tokens npm and
crates.io trust. Update a pin by hand, after reading what changed, and resolve the tag to its commit
yourself (`git ls-remote --tags https://github.com/<owner>/<action>`).

If you change Rust code that the WebAssembly build includes, rebuild `wasm/everystate.wasm`
(`sh wasm/build.sh`) and commit it, so that `npm test` and a git install use the current code. The
published package always contains a freshly built module.
