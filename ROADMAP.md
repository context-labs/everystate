# Everystate Roadmap (context-labs fork)

High-leverage verification, test-auditing, and dead-code/dead-test capabilities built on top of `everystate`'s zero-dependency Rust + WASM TLA+ engine. Every addition preserves TLC CLI compatibility and keeps new logic isolated in dedicated modules so upstream syncs stay clean.

## Wave 1: Model <-> Test <-> Code Loop

1. **`everystate audit` (implemented in `src/audit.rs`)**
   - Single-pass reachable state graph + multi-trace test suite auditing.
   - Detects dead tests (`dead-init` distinguishing `impossible-state` vs `reachable-midstate-not-init`, `dead-transition`, `dead-constraint-cut`, `vacuous-stutter` vs explicit self-loops, `dead-negative`) and unreachable spec actions.
   - Computes sound `may`/`must` attribution on multi-parent accepting DAGs, pairwise/group behavioral subsumption, and exact kernelized branch-and-bound / greedy minimal set cover for redundant test ranking.
   - Synthesizes shortest BFS `conform`-compatible JSONL witnesses for every uncovered reachable action, terminal state, and transition (with `-witness-dir` and `-consolidate`).
   - Runs spec-level AST mutation testing (`-mutate`) with equivalent-mutant filtering and separated positive (strengthen/effect) vs negative (weaken) kill scores.

2. **`everystate witness` (implemented in `src/witness.rs`)**
   - Targeted reachability without editing `.tla`/`.cfg`: `everystate witness -pred "expr" [-avoid "expr"] [-faults A,B] [-k N] [-out DIR] SPEC[.tla]`.
   - Exact O(V + E) layered 0-1 BFS minimizing fault actions first, then hop count, plus `-cover-actions` and `-cover-edges` minimal covering trace suites with `conform`-ready JSONL export.

3. **`everystate -analyze` + `everystate analyze-sweep` + `everystate bridge` (implemented in `src/analyze.rs`, `src/bridge.rs`, `src/conform.rs`)**
   - Sub-branch `ProbeTable` instrumentation across `Next` disjuncts, `IF/THEN/ELSE`, `CASE` (including `shadowed_case_arm`), `Guard` conjuncts (`always_true_guard`, `fruitless_branch`), invariant vacuity (`P => Q` antecedent never true, `\A` over empty domains), and static/dynamic variable read-write liveness + unused definitions.
   - Explicit caveat tagging for bounded constants, `SYMMETRY`, `VIEW`, `CONSTRAINT` truncation, partial runs (downgraded to `unexercised_in_partial_run`), and PlusCal boilerplate (`-analyze-ignore-pcal`), plus multi-config `everystate analyze-sweep` (`sweep_confirmed`).
   - Language-agnostic 3-way `everystate bridge` joining spec analysis, `everystate conform -coverage-out` trace coverage, inline `\* @code` annotations / `-map` JSON, and LCOV coverage (with `defensive` role suppression and `spec_code_divergence` exit 23 / `dead_code_candidate` exit 24).

## Wave 2: Counterexample Debugging & Semantic PR Diffs

4. **`everystate explain` (implemented in `src/explain.rs`)**
   - Structural nested state deltas (`-difftrace` + JSON `delta`), cone-of-influence slicing via `stepmemo::coi_reads`, backward-attractor causal pivot ("point of no return") with safe alternative actions, and automatic `CONSTANTS` bound shrinking (`-shrink` / `--shrink`) via isolated subprocesses.

5. **`everystate diff Old.tla New.tla` (implemented in `src/diff.rs`)**
   - Semantic spec diffing across isolated `--dump-canonical` subprocess checks with `GLOBAL_STRS`-independent canonical state/edge snapshots: variable schema diff, auto/explicit variable projection, newly reachable/lost states with shortest BFS witnesses, refinement modulo stuttering (`initViolations`, `refinementViolations`), action liveness deltas (`newlyDeadActions`, `newlyLiveActions`), and safety/deadlock regressions with `-fail-on-regression`.

## Wave 3: Persistent Graph Platform & Deterministic Simulation Testing

6. **Canonical SQLite State Graph & `everystate probe` (implemented in `src/probe.rs`)**
   - Self-contained cross-run SQLite graph (`meta`, `vars`, `actions`, `states`, `edges`) with lossless `GLOBAL_STRS`-independent canonical JSON (`value_to_json` / `json_to_value`), built via `everystate -save-graph FILE.db` or `everystate probe --build FILE.db`.
   - Offline graph probing without re-exploring the state space: graph/variable/action `-stats` (scalar bounds, distinct counts, set/sequence/function cardinalities, dead actions), batch `-inv` candidate invariant screening with vacuity detection and shortest BFS counterexample reconstruction from `states.parent`, and 1-step `-inductive` checks (`Init => Inv`, `Inv /\ Next => Inv'`) emitting concrete CTIs `(preState, action, postState)`.

7. **`everystate schedule` & Live Stepper Oracle (implemented in `src/schedule.rs`, `src/stepper.rs`, `src/wasm.rs`)**
   - Deterministic interleaving/fault schedule export (`-target actions|pairs|boundaries`, `-faults`, `-max-schedules`, `-max-states`, `-max-depth`, `-json`) for DST harnesses (`turmoil`, `madsim`, Go/TS simulators) with fault-minimizing shortest paths and greedy set cover.
   - Live stateful oracle over CLI stdin/stdout JSON-RPC (`everystate stepper`) and WASM exports (`es_stepper_new`, `es_stepper_call`, `es_stepper_free`, `createStepper` / `Stepper`) exposing `init`, `enabled`, `step`, `checkInvariants`, `state`, `reset`, `trace`, and `quit`.
