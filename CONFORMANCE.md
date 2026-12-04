# Conformance

Real TLC (`tla2tools.jar`) is the reference. Results below are for the Rust engine.

All of it in one command, against reference material pinned by commit and checksum:

```sh
scripts/fetch-refs.sh     # into $EVERYSTATE_REFS, default ./refs
cargo build --release
npm run gates             # -- --skip tlc leaves out the slow comparison with TLC's test models
```

The sections below name the script behind each gate; each takes the directory it checks as an optional
argument and otherwise finds it under `$EVERYSTATE_REFS`.

## tlaplus/Examples manifest

`npm run conformance:examples -- --max-runtime 5` (run from the Examples checkout, as the Examples CI runs TLC)

Models whose upstream runtime is 5 seconds or less: **122 of 122** match on result kind and exact
generated and distinct state counts.

- State depth is not compared: the upstream numbers were recorded with several workers.
- The script passes `-Dtlc2.tool.impl.Tool.cdot=true`, as the Examples CI does for TLC; two models
  need action composition.
- Models up to 60 seconds: 161 of 161, measured before the last round of fixes and not repeated.
- The manifests record no result for the three models of mode `generate` (DiningPhilosophers_stats,
  SimTokenRing, SimKnuthYao), so the gate does not run them. They run with `-generate` and were compared with
  TLC by hand: the same 1001 states for DiningPhilosophers_stats with `num=10`, and the same statistics within
  sampling noise (the share of eating philosophers over 80,000 behaviours, the distribution of the steps to
  stabilization in SimTokenRing over 5,000, the sides of the die in SimKnuthYao over 6,000).
  `test/simulate.test.ts` holds what is deterministic in the mode.

## TLC's own `test-model` directory

`npm run conformance:tlc -- --cache test/tlc/tlc-cache.json --jobs 1`

Each model is run with TLC and with everystate; outcome, state counts and trace length are
compared. TLC's results are kept in `test/tlc/tlc-cache.json` (TLC 2026.11.06; without `--cache` every
model is run with live TLC), and the models that do not match are listed in
`test/tlc/expected-nonpass.txt`, which `npm run gates` enforces in both directions. **389 of 414** match.
5 are skipped because TLC itself times out. `pcal/Detlefs` takes about 40 of the 60 seconds allowed and may time out on a
slower machine; the expected list allows that.

| Reason for mismatch | Count | Specs |
|---|---|---|
| Result depends on TLC's random seed | 5 | `RandomElement`, `RandomElementXandY`, `RandomSubsetNext`, `SpanTreeRandom`, `Github648` |
| TLC fingerprints strings by low byte, so distinct states collide (not copied: it drops reachable states) | 3 | `Unicode*Fingerprint` |
| Java class module override | 1 | `UserModuleOverride` |
| SANY-only semantic errors | 4 | `suite/test212`, `213`, `214`, `217` |
| Large assumption suites on TLC value internals | 3 | `EmptySetEqAssume`, `ValueSemanticsAssume`, `KSubsetAssume` |
| TLC normalizes sets lazily | 3 | `NormalizationAssume`, `NormalizationLiveness`, `NormalizationTLCSet` |
| TLC evaluates the predicates of temporal properties as each state is found, and reports an error in one then | 1 | `InitialLivenessEvaluationError` |

## pstack `statechart` corpus

`npm run conformance:statechart`

The unmodified script runs with `everystate java` standing in for Java: **33 of 33** charts and
reports are byte-identical to those recorded from TLC 2.19.

## Self-contained tests

`npm test`: the WebAssembly API (6 cases), the value pretty-printer against 337 outputs recorded
from the Java implementation, and the community-module operators (21 of 21 runnable fixtures).

## Known differences from TLC

- `-json` has one name for a liveness violation, the first of the properties that the counterexample
  violates; the text names them all, as TLC does. (The Java stand-in prints "Temporal properties
  were violated." as TLC 2.19 does.)
- TLC's warnings and the "Trace exploration spec path" line are not printed.
- Error messages about a value. TLC has some three hundred, and breaks the value into lines of 80 columns
  in nearly all of them. Here the messages of the standard modules' operators about an argument ("The
  second argument of @@ should be a function, but instead it is:"), of `Assert` and of a function applied
  outside its domain have TLC's words and its line breaks. Many others say the same thing in other words
  and print the value on one line: comparing values of different kinds, a field that a record does not
  have, a non-boolean condition, `Len` and `Append` of something that is not a sequence, an operator of
  `Integers` on a non-integer (TLC: "Cannot cast ...").
- `-coverage N`: of TLC's report, the lines for the initial predicates and the actions are printed
  (`<Init ...>: 3:6`, `<Inc ...>: 5:18`; -tool codes 2201, 2773, 2772, 2202, and 2777 for the last
  line after five minutes), once, at the end of the run. On 47 small models (test/coverage: every shape
  of action and initial predicate we know TLC to name differently, clean runs, invariant and action
  property violations, also under SYMMETRY, VIEW and a CONSTRAINT, deadlocks, evaluation errors in
  an action, an invariant and the initial states, a successor with an undefined variable, a temporal
  counterexample) and 18 models of tlaplus/Examples the lines are TLC's. Not done:
  - TLC's other lines: the number of distinct values of each variable, the lines for invariants,
    properties, constraints and action constraints, and the indented cost lines of every
    subexpression. TLC has no option that prints the report without them (any `-coverage N` with N >= 0
    prints all of it), so everystate's report is a part of TLC's. They need a count on every
    expression evaluated, which the compiled plans and the step cache do not have.
  - The reports during the run (every N minutes in TLC, at a progress report).
  - `-simulate`: TLC prints the report twice there, and after a violation its figures depend on how
    far the other threads got; everystate prints none.
  - A temporal property that TLC checks with a tableau (`P ~> Q`, `[](P => []Q)`): while TLC builds
    the graph it generates the successors of some states again and counts them, so its `generated`
    figures are higher than everystate's (SimpleAllocator: Request 183:702 in TLC, 183:576 here). The
    `distinct` figures agree, and so does everything for `[]<>P`, `<>[]P`, `<>P` and fairness.
  - After a temporal counterexample TLC adds the states it generates again along it, so the figures
    follow the behaviour printed: they are TLC's only when everystate prints the counterexample TLC
    prints, and TLC does not find the same one in every run.
  - What a `Print` in an action prints, TLC prints again when it generates the behaviour of a
    violation again (with and without `-coverage`); everystate does not.
  - A successor with an undefined variable: of the action that gave it, TLC counts every successor
    when it prints the behaviour; everystate those up to that one.
  - An intermediate state of `A \cdot B` is not counted for an action, and after a stack overflow
    nothing is added for the behaviour printed; neither was compared with TLC.
- Periodic liveness checking (TLC's default, `-lncheck default`): TLC checks the partial state graph 3 s
  after the search starts and then once a minute, by the clock; everystate when 65536 states have been
  expanded and then at every fourfold growth. When such a check finds a violation, the run stops with
  exit status 13 in both, at a different point, so the state counts and the counterexample differ (TLC's
  differ from run to run). With `-lncheck final` both check once, on the complete graph.
- `TLCGet("level")` in a temporal property or a fairness condition: the exit status and the counts are
  those of TLC with one worker, with any number of workers here (771 properties on small graphs
  without a VIEW, with weak and strong fairness, all the same; docs/TLC_NOTES.md 7.6 says what the
  level is in each place, which is not the place of a state in a behaviour). The counterexample
  is chosen as TLC chooses it on that graph (`test/liveness/Levels`, 131 violated configurations,
  23 values of `-fp`: TLC prints one whatever `-fp` is in 46, and that is the one printed here in
  all 46; in 74 of the other 85 the one printed here is one of TLC's 23), and the message names no
  property where TLC's names none. TLC itself has no single verdict with several workers: the level of
  a state is that of the worker that finds it first. Under a VIEW its verdict can depend on `-fp`
  with one worker too, as other verdicts under a VIEW do: of 276 properties (4 values of `-fp`) TLC had one
  verdict in 259, the one given here, and in the other 17 its verdict changes with `-fp` (a
  violation, or a counterexample it cannot print, exit status 1) and the one here is one of them. Still different: under SYMMETRY and in
  simulation such a formula is checked as before, with a level that is not TLC's (simulation, a ring
  of four states, nine properties: four verdicts are TLC's); a next-state relation that reads the
  level itself, where TLC's counterexample is sometimes one it cannot print (one property of 20 on a
  6-state model: exit status 1 in 6 of 14 runs, each with the `-fp` TLC picked, 13 in the others;
  13 here); and the other keys of `TLCGet` (`"distinct"`, `"queue"`,
  `"generated"`, a register) in a temporal formula are read once before the search, where TLC reads
  them while it builds its graph. Inside `ENABLED`, `TLCGet("level")'` is 1 as in TLC, in invariants
  too.
- An expression that cannot be evaluated: the exit status, the state counts and the behaviour printed
  are TLC's (945 small models, each kind of error in each place, compared with TLC: 32 differ). The
  text of the message is often ours, and TLC's list of "nested expressions" is not printed. Still
  different: an error in an invariant, constraint, VIEW or property on an initial state, where the
  error comes from inside a value (a tuple applied outside its domain, a stack overflow): TLC counts
  every initial state as generated, everystate those up to the failing one. An error in a predicate of
  a temporal property is met when the temporal properties are checked and then reported from the
  state TLC's search stops at: progress lines have been printed by then (on an initial state TLC
  stops before "Finished computing initial states"), and a violation that the search finds first is
  reported instead (`InitialLivenessEvaluationError`). TLC exits with 255 where it fails before it
  computes initial states (a definition that overrides itself, `CyclicRedefineVars`) or cannot print
  the state the error is in (`Github696b`); everystate meets these errors in the initial predicate
  and exits with 75.
  A condition of a fairness formula or a property that the check of the graph never needs is not
  evaluated at all, so an error in it is not found (TLC evaluates every one on every step). Whether a
  module's operator fails with its own error (255) or a general one (75) was compared with TLC for
  some 200 operator errors; still different are operators that refuse an argument in one and not in
  the other (`TLCSet` with a string, `SortSeq` with a value for its operator, `Seq(1)`, `CopiesIn`
  and `BagCardinality` of a function that is not a bag, `BagUnion(1)`), `Assert` with a first argument
  that is not a Boolean (TLC: a failed assertion, 14), and `RandomElement`, `Permutations` and
  `BagToSet` of a set that cannot be enumerated (TLC: the module's error, here a general one). A
  successor with an undefined variable is counted as TLC counts it, but TLC also prints it as the last
  state, with `null` for the variable. The WebAssembly command (`wasm/cli.mjs`) exits with 255 for
  every evaluation error.
- How a value is printed depends, in TLC, on how it was made and not only on what it is; everystate has
  one form for equal values. Where they differ:
  - TLC remembers that a function was defined over an interval. `DOMAIN [i \in 2..3 |-> i]` is printed
    `2..3` by both, but after `EXCEPT`, or when the function comes from a variable of an earlier state,
    TLC still prints its domain `2..3` and everystate `{2, 3}`. `(2..3) \cup {}` is `{2, 3}` in TLC and
    `2..3` here.
  - A function with strings for its domain is printed as a record, `[a |-> 1]`, when every string is an
    identifier, and as `("5" :> 5)` otherwise, by both. TLC's record values are printed as records
    whatever the names are, and what `JsonDeserialize`, `ndJsonDeserialize`, `CSVRead` and `IOEnv` make
    is a record value: `[5 |-> 6, a b |-> 1]` for the JSON object `{"5": 6, "a b": 1}`, also after
    `EXCEPT`; here `("5" :> 6 @@ "a b" :> 1)`. (`[5 |-> 5]` cannot be written in a module, and
    `[n \in {"5"} |-> 5]` is `("5" :> 5)` in TLC too.)
  - `SUBSET Nat`, `[1..2 -> Nat]` and the like are printed as written; in TLC printing `SUBSET Nat` is an
    error ("Attempted to compute the number of elements in the overridden value Nat.").
- `RandomElement` and the `Randomization` module use a different generator.
- `TLCExt!Trace` in a state other than the one being expanded (under a prime, in a constraint): TLC
  builds it from a "current state" that an earlier evaluation of `Trace` can leave on an ancestor,
  and the behaviour then lacks states. With `[][P(Trace, Trace')]_v`, for one, `Trace'` on a step to
  a state seen before is two states long when the step before it led to a new state three or more
  deep. everystate always gives the behaviour to the state being expanded followed by the other
  state. In an ALIAS, TLC's `Trace'` cannot be evaluated, and on a temporal counterexample found
  during the search its `Trace` fails from the second state on; everystate gives the behaviour up to
  the state in both. In simulation `Trace` is an error (TLC: the behaviour simulated so far, each
  state with an `_action` field).
- `TLCGet("revision")` has the `timestamp` and the `date` of the TLC build followed, so a
  specification that asks for a TLC of some date or later is checked; `tag` is `"development"`,
  `count` is 0 and `calver` is `"everystate"` (TLC: its commit, the number of commits, its version).
  In `TLCGet("config")`, `install` is the path of the everystate binary (TLC: of its jar;
  `"unknown"` in the WebAssembly build) and `seed` in exhaustive checking is `"0"` (TLC draws one).
  A specification that starts another check with `java -jar install ...` or
  `java -cp install tlc2.TLC ...` (`IOExec`) runs everystate where `java` is everystate's stand-in;
  a real Java refuses the binary ("Invalid or corrupt jarfile") and the specification gets its
  exit value 1.
- The value of `DOMAIN f` is printed by what `f` is equal to: `1..n` when the domain is `1..n`, an
  enumerated set otherwise. TLC prints it by how `f` was made: `1..n` for a tuple or a sequence,
  `a..b` for `[i \in a..b |-> e]` (also after EXCEPT), an enumerated set for `[i \in {1, 2} |-> e]`
  and `1 :> a @@ 2 :> b`, which are equal to tuples. So with `F == [i \in 2..4 |-> i]` and
  `G == [i \in {1, 2} |-> i]`, `DOMAIN F` is `{2, 3, 4}` here and `2..4` in TLC, and `DOMAIN G` is
  `1..2` here and `{1, 2}` in TLC. (`DOMAIN` written in front of the constructor itself is the
  constructor's set in both.) The sets are equal and states have the same fingerprints.
- `conform` knows the actions by their own names also where they are parts of one action to TLC: an
  operator of an instance with substitutions (`I!Step`: a step is `Send`, not `I!Step`), a
  conjunction list with one item (`N == /\ A`: a step is `A`, not `N`).
- An operator of an instance that is defined in a LET (`LET J == INSTANCE M WITH ... IN J!Step`): TLC
  names the step `J!Step` and locates it at the definition of `J`; everystate names it after the
  definition the LET is in and locates it where the operator is applied.
- An operator constant replaced by a definition (`CONSTANT Op <- MyOp`) and applied as an action: TLC
  names the step `MyOp(3)` and locates it in the body of `MyOp`; everystate names it after the
  definition `Op(3)` is written in and locates it there.
- A POSTCONDITION whose definition is a constant, such as `Post == FALSE`: TLC rejects it after a
  run without a violation ("The post condition Post cannot be a constant.") and, after a violation,
  silently evaluates no postcondition at all. everystate evaluates it like any other.
- `RandomElement` of `SUBSET S` with 21 to 30 elements in S, or of a `kSubset` too large to enumerate,
  makes the subset at the position it draws. TLC builds the whole set first and fails when its heap
  cannot hold it (`RandomElement(kSubset(10, 1..30))`, 30 million subsets, with a 3 GB heap: "GC
  overhead limit exceeded" after three minutes).
- A `\E` at the top of the next-state relation over a set that is only walked (`SUBSET S` with more than
  26 elements in S, a large `kSubset`) is one action; TLC makes an action of every subset (for half a
  million in five seconds; for the 2^27 of 27 elements it was stopped after five minutes). The steps and
  their order are the same, but a trace names such a step by the whole `\E`, where TLC names it by the
  body or by the definition the body applies.
- Over such a set, or a filter of one, these still stop with an error where TLC walks the set (keeping
  at most a million elements of it): `{e : x \in S}`, `\A` in an action, `\subseteq` as a test, `\cup`
  and `\`, and whatever needs a function `[x \in S |-> e]` as a whole (comparing it, keeping it in a
  variable). Such a function can be applied.
- TLC's bound on a set it constructs (`-maxSetSize`, one million elements) is applied only to what a
  filter keeps of a set that cannot be built (`SUBSET S` with more than 26 elements in S, a large
  `kSubset`), and to a set of functions, records or tuples of more than 50 million elements; other
  sets may be larger than TLC allows.
- Sets of 2^31 elements or more, which TLC cannot count, end a run with TLC's error (its text, its
  exception class, its exit status; under `-generate` its whole output). What still differs, of 270
  small models (27 uses of 10 such sets) compared with TLC:
  - `SUBSET S` with 27 to 30 elements in S, where something needs every subset at once: "Attempted to
    enumerate SUBSET of a set with 27 elements; this is too large." where TLC runs out of Java heap
    (with 1 GB; with enough memory it would go on).
  - TLC keeps a function `[x \in S |-> e]` and a `UNION` unevaluated until the state is fingerprinted,
    so it has counted the successor when the error comes: 2 states generated where everystate says 1
    (16 models). Under `-simulate` and `-generate`, which do not fingerprint, TLC goes on with such a
    value and everystate stops.
  - Where TLC answers without counting the set, or walks it, everystate stops with the overflow error:
    `S \cap {}`, `S \subseteq {}`, `RandomElement` of a set of functions, records or tuples, a filter
    `{x \in S : P}` of such a set or of an interval that is then enumerated, and `{e : x \in SUBSET S}`
    with 31 or more elements in S (TLC: "too many elements" after a million).
  - Where everystate answers and TLC stops: `\A` and `\E` over `0..2147483647` (walked here; TLC:
    "Size of interval value exceeds the maximum representable size"), such an interval as the value
    of a variable or compared with itself, and printing `[1..2 -> SUBSET (1..31)]`.
  - `x' \in {y \in SUBSET (1..31) : P}` under `-generate` is the overflow error; TLC filters the 2^31
    subsets one by one. A `\E` over such a set at the top of the next-state relation is an error at
    the first step; TLC makes an action of every subset first and does not finish.
  - Errors of `Cardinality` and `RandomElement` under `-simulate` are printed inside "TLC threw an
    unexpected exception"; TLC prints them without it.
  - Where TLC fails and everystate may run out of memory: a set of 1 to 50 million functions, records
    or tuples that is built (`\E y \in [1..25 -> {0, 1}] : P` inside an expression; TLC: "too many
    elements"), and an interval of up to 2^31 - 1 integers that is built (`(1..2147483647) = {}`: 32 GB;
    TLC runs out of Java heap).
  - `x' \in [{} -> 0..2147483647]` under `-generate` gives the one function; TLC fails on the range.
  - A model with more states than fit in memory (`x' \in SUBSET (1..28)` in exhaustive checking) still
    ends when the memory does: TLC writes its states to disk and goes on.
- Community modules. Every operator that TLC computes with a Java override is computed natively, except
  `SVG!NodesOfDirectedMultiGraph`, which is an error: TLC lays the graph out with a library.
  - `GraphViz!DotDiGraph` names a node by TLC's fingerprint of its value, which depends on a polynomial
    that TLC draws at random for every run unless `-fp N` names one. everystate uses the one of `-fp N`,
    and polynomial 0 without the option; the strings are then TLC's. A node that is or contains a model
    value is an error: its fingerprint is the number TLC's JVM gave the name.
  - `CBOR`: bytes, values and error messages are TLC's. Two things differ because of the values
    themselves: a set of values that cannot be compared (`{1, "a"}`) is an error when it is built, where
    TLC can still encode it, and a string is a sequence of Unicode characters, so `SubSeq` cannot cut a
    character above U+FFFF in two as TLC's UTF-16 strings allow (TLC then refuses to encode the half).
    `FromCBOR` knows a model value of `TLCExt!TLCModelValue` once that expression has been evaluated. TLC
    evaluates every constant definition before anything else, so `M == TLCModelValue("m")` is enough
    for it; here `M` must have been used before the bytes are decoded, or the model value is an error.
    Errors of the file system, and of a set that is not a constant like `Nat` and cannot be enumerated,
    have other words than TLC's.
  - `Json!ToJsonObject` and `ToJsonArray` depend, in TLC, on how a value was made and not only on what
    it is: `ToJsonObject(<<4, 5>>)` is `{"0":4,"1":5}` and `ToJsonObject([i \in 1..2 |-> i + 3])` is
    `[4,5]`, and `ToJsonArray([a |-> 1])` is an error where `ToJsonArray("a" :> 1)` is `{"a":1}`.
    everystate has one form for equal values and gives the second answer of each pair, and `{}` for the
    empty sequence.
  - `CSV!CSVRead` of a line with fewer fields than there are column names: TLC makes a record with all
    the names and the fields there are, which fails when it is sorted or the missing field is read
    ("Index 2 out of bounds for length 2"). So printing it, comparing it with a record of as many fields
    or keeping it in a variable fails in TLC, while `Len` of the result, the other lines and the fields
    that are there can be used. everystate gives a record without the last columns: the fields that are
    there read the same and a missing one is an error too, but the record as a whole is a value. A column
    named twice is the same kind of record in TLC ("Field name a occurs multiple times in record." when
    it is sorted); here the first one counts.
  - An operator argument whose body is a number or a string (`FoldSet(LAMBDA x, y : 7, 0, S)`) makes TLC's
    overrides fail ("Cannot cast tlc2.value.impl.IntValue to tlc2.value.impl.OpValue"); here it is an
    operator like any other.
- Reproductions of behaviours fixed during the port are in `test/regress/port/` and run as part of `npm test`.
