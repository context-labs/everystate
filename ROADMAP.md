# Everystate Roadmap (context-labs fork)

High-leverage verification, test-auditing, and dead-code/dead-test capabilities built on top of `everystate`'s zero-dependency Rust + WASM TLA+ engine. Every addition preserves TLC CLI compatibility and keeps new logic isolated in dedicated modules so upstream syncs stay clean.

## Wave 1: Model <-> Test <-> Code Loop

1. **`everystate audit` (implemented in `src/audit.rs`)**
   - Single-pass reachable state graph + multi-trace test suite auditing.
   - Detects dead tests (`dead-init` distinguishing `impossible-state` vs `reachable-midstate-not-init`, `dead-transition`, `dead-constraint-cut`, `vacuous-stutter` vs explicit self-loops, `dead-negative`) and unreachable spec actions.
   - Computes sound `may`/`must` attribution on multi-parent accepting DAGs, pairwise/group behavioral subsumption, and exact kernelized branch-and-bound / greedy minimal set cover for redundant test ranking.
   - Synthesizes shortest BFS `conform`-compatible JSONL witnesses for every uncovered reachable action, terminal state, and transition (with `-witness-dir` and `-consolidate`).
   - Runs spec-level AST mutation testing (`-mutate`) with equivalent-mutant filtering and separated positive (strengthen/effect) vs negative (weaken) kill scores.

2. **`everystate witness` (planned: `src/witness.rs`)**
   - Targeted reachability without editing `.tla`/`.cfg`: `everystate witness -pred "expr" [-avoid "expr"] [-faults A,B] [-k N] SPEC[.tla]`.
   - 0-1 BFS / lexicographic Dijkstra minimizing fault actions first, then hop count.

3. **`everystate -analyze` + `everystate analyze-sweep` + `everystate bridge` (implemented in `src/analyze.rs`, `src/bridge.rs`, `src/conform.rs`)**
   - Sub-branch `ProbeTable` instrumentation across `Next` disjuncts, `IF/THEN/ELSE`, `CASE` (including `shadowed_case_arm`), `Guard` conjuncts (`always_true_guard`, `fruitless_branch`), invariant vacuity (`P => Q` antecedent never true, `\A` over empty domains), and static/dynamic variable read-write liveness + unused definitions.
   - Explicit caveat tagging for bounded constants, `SYMMETRY`, `VIEW`, `CONSTRAINT` truncation, partial runs (downgraded to `unexercised_in_partial_run`), and PlusCal boilerplate (`-analyze-ignore-pcal`), plus multi-config `everystate analyze-sweep` (`sweep_confirmed`).
   - Language-agnostic 3-way `everystate bridge` joining spec analysis, `everystate conform -coverage-out` trace coverage, inline `\* @code` annotations / `-map` JSON, and LCOV coverage (with `defensive` role suppression and `spec_code_divergence` exit 23 / `dead_code_candidate` exit 24).

## Wave 2: Counterexample Debugging & Semantic PR Diffs

4. **`everystate explain` (`src/explain.rs`)**
   - Structural nested state deltas (`-difftrace` + JSON `delta`), cone-of-influence slicing via `stepmemo::Reads`, backward-attractor causal pivot ("point of no return"), and automatic `CONSTANTS` bound shrinking (`--shrink`).

5. **`everystate diff Old.tla New.tla` (`src/diff.rs`)**
   - Semantic spec diffing across isolated checks with canonical `GLOBAL_STRS`-independent state/edge digests: newly reachable/lost states with shortest witnesses, refinement violations, newly dead/live actions, and invariant regressions.

## Wave 3: Persistent Graph Platform & Deterministic Simulation Testing

6. **Canonical SQLite State Graph & `everystate probe` (`src/store.rs`, `src/probe.rs`)**
   - Self-contained cross-run SQLite graph (`meta`, `strings`, `states`, `edges`, `actions`) with checkpoint/resume, batch candidate-invariant screening, and 1-step inductiveness checks (`Inv /\ Next => Inv'`).

7. **`everystate schedule` & Live Stepper Oracle (`src/schedule.rs`, `src/wasm.rs`)**
   - Deterministic interleaving/fault schedule export for DST harnesses (`turmoil`, `madsim`, Go/TS simulators) and a stateful WASM/JSON-RPC stepper (`init`, `enabled`, `step`, `checkInvariants`) for property-based testing.
