// Small specifications from bug reports, each with the result Java TLC gives (exit status, states generated,
// distinct states). test/regress.test.ts runs them with every evaluator setting.
//
// A case gives its root module either inline (`tla`) or as a file under test/regress (`file`), and its
// configuration either inline (`cfg`) or as the file next to the module (`<module>.cfg`, when `cfg` is absent).
// `also` lists further module files the root module extends or instantiates.
const m = (name, ext, body) => `---- MODULE ${name} ----\nEXTENDS ${ext}\n${body}\n====\n`;
const INV = 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n';
const INV0 = 'INIT Init\nNEXT Next\nINVARIANT Inv\n';
// issue 10: a definition whose value is a lazy filtered set, first read inside Print, kept its first value
const stale = (R, Inv, extra = '') => m('T', 'TLC, FiniteSets, Naturals', `VARIABLE b\n${extra}\nR == ${R}\nId(x) == x\nInit == b = FALSE\nNext == b' = TRUE\nInv == ${Inv}`);
const P = 'Print(0, R = {})';
// issue 43: invariants that name one another
const SHARED = `VARIABLES x, y
TypeOK == x \\in 0..3 /\\ y \\in 0..5
Tight == x \\in 0..3 /\\ y \\in 0..2
Small == TypeOK /\\ x + y < 5
Loose == TypeOK /\\ x + y < 7
Nested == \\A i \\in 0..1 : TypeOK /\\ (Small => x + y + i < 5)
TightSmall == Tight /\\ x + y < 5
NotTight == ~Tight \\/ y < 2
Step == ENABLED (x' = x + 1 /\\ y' = y /\\ TypeOK')
Init == x \\in 0..1 /\\ y \\in 0..1
Next == \\/ x < 3 /\\ x' = x + 1 /\\ y' = y
        \\/ y < 3 /\\ y' = y + 1 /\\ x' = x`;
// searches among values of several kinds (`search-...` below): `a` and `b` are model values
const SEARCH_CFG = 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS a = a b = b\n';
const SEARCH = Inv => m('SearchKinds', 'Naturals, TLC', `CONSTANTS a, b
VARIABLE x
S == {a, 1, 2, b, 3}
F == (a :> 10) @@ (1 :> 11) @@ (b :> 12) @@ (2 :> 12) @@ (5 :> 15)
G == [i \\in {0, 2, 4, 6} |-> i * i]
W == {"s", "t", "u"}
Init == x = 0
Next == x < 7 /\\ x' = x + 1
Inv == ${Inv}`);
// evaluation errors: E(v) fails for v = 2, in each place TLC evaluates an expression of the specification.
// TLC's exit status depends on the kind of error and on what its second pass over the state meets
// (a general error, one of a standard module's operators, Assert, a stack overflow)
const FAILS = { tuple: '<<1, 1>>[v + 1] = 1', function: '[i \\in {0, 1, 3} |-> 1][v] = 1', head: 'v # 2 \\/ Head(SubSeq(<<1>>, v, 1)) = 1', assert: 'Assert(v # 2, "boom")', overflow: 'v # 2 \\/ Rec(v) = 1' };
const NEXT = "x' = (x + 1) % 4 /\\ y' \\in {0, 1}", NEXT1 = "x' = (x + 1) % 4 /\\ y' = y", NEXT2 = `(${NEXT}) \\/ (E(x) /\\ x' = x /\\ y' = 1 - y)`;
const INIT4 = 'x = 0 /\\ y \\in {0, 1, 2, 3}';
const PLACES = {
  init: { init: INIT4 + ' /\\ E(y)' },
  'init-value': { init: 'y \\in {0, 1, 2, 3} /\\ x = (IF E(y) THEN 0 ELSE 0)' },
  next: { next: 'E(x) /\\ ' + NEXT },
  'next-primed': { next: NEXT + " /\\ E(x')" },
  'next-second-action': { next: NEXT2 },
  'next-second-action-after-violation': { next: NEXT2, defs: 'Inv == x < 3', cfg: 'INVARIANT Inv' },
  'next-deadlock': { next: "E(x) /\\ x < 1 /\\ x' = x + 1 /\\ y' = y" },
  invariant: { defs: 'Inv == E(x)', cfg: 'INVARIANT Inv' },
  'invariant-one-successor': { next: NEXT1, defs: 'Inv == E(x)', cfg: 'INVARIANT Inv' },
  'invariant-two-states': { defs: 'Inv == E(x + y)', cfg: 'INVARIANT Inv' },
  'invariant-then-violation': { next: "x' = (x + 1) % 4 /\\ y' \\in {0, 1, 2}", defs: 'Inv == E(x + y) /\\ ~(x = 2 /\\ y = 2)', cfg: 'INVARIANT Inv' },
  'invariant-second': { defs: 'Inv0 == x \\in 0..3\nInv == E(x)', cfg: 'INVARIANT Inv0\nINVARIANT Inv' },
  'invariant-initial-state': { init: INIT4, defs: 'Inv == E(y)', cfg: 'INVARIANT Inv' },
  'invariant-out-of-model': { defs: 'Con == x < 2\nInv == E(x)', cfg: 'CONSTRAINT Con\nINVARIANT Inv' },
  constraint: { defs: 'Con == E(x)', cfg: 'CONSTRAINT Con' },
  'constraint-initial-state': { init: INIT4, defs: 'Con == E(y)', cfg: 'CONSTRAINT Con' },
  'action-constraint': { defs: "AC == E(x')", cfg: 'ACTION_CONSTRAINT AC' },
  'action-property': { defs: "AP == [][E(x')]_<<x, y>>", cfg: 'PROPERTY AP' },
  'action-property-one-successor': { next: NEXT1, defs: "AP == [][E(x')]_<<x, y>>", cfg: 'PROPERTY AP' },
  'action-property-seen-state': { defs: "AP == [][x = 3 => E(x' + 2)]_<<x, y>>", cfg: 'PROPERTY AP' },
  view: { defs: 'View == <<x, y, E(x)>>', cfg: 'VIEW View' },
  'view-initial-state': { init: INIT4, defs: 'View == <<x, y, E(y)>>', cfg: 'VIEW View' },
  assume: { defs: 'ASSUME \\A v \\in {1, 2} : E(v)' },
  postcondition: { defs: 'Post == E(2)', cfg: 'POSTCONDITION Post' },
  'property-initial-state': { init: INIT4, defs: 'IP == E(y)', cfg: 'PROPERTY IP' },
  'property-always': { defs: 'TP == []E(x)', cfg: 'PROPERTY TP' },
  'property-eventually': { defs: 'TP == <>(E(x) /\\ x = 3)', cfg: 'PROPERTY TP' },
  'property-eventually-always': { defs: 'TP == <>[]E(x)', cfg: 'PROPERTY TP' },
  'property-leads-to': { defs: 'TP == (x = 0) ~> (E(x) /\\ x = 3)', cfg: 'PROPERTY TP' },
  'property-eventually-step': { defs: "TP == <><<E(x) /\\ x' = 3>>_<<x, y>>", cfg: 'PROPERTY TP' },
  'fairness-weak': { spec: 'Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(E(x) /\\ Next)', defs: 'TP == <>(x = 3)', cfg: 'PROPERTY TP' },
  'fairness-strong': { spec: "Init /\\ [][Next]_<<x, y>> /\\ SF_<<x, y>>(Next /\\ E(x'))", defs: 'TP == <>(x = 3)', cfg: 'PROPERTY TP' },
};
// (where TLC's second pass over the initial states counts states that its first pass did not reach, we differ)
const NOT_YET = ['invariant-initial-state-tuple', 'invariant-initial-state-overflow', 'constraint-initial-state-tuple', 'constraint-initial-state-overflow',
  'view-initial-state-overflow', 'property-initial-state-tuple', 'property-initial-state-overflow'];
const evalErrors = Object.entries(PLACES).flatMap(([place, p]) => Object.entries(FAILS).map(([kind, e]) => ({
  name: `eval-error-${place}-${kind}`,
  cfg: (p.spec ? 'SPECIFICATION Spec\n' : 'INIT Init\nNEXT Next\n') + (p.cfg ? p.cfg + '\n' : ''),
  tla: m('M', 'Naturals, Sequences, TLC', `VARIABLES x, y\nRECURSIVE Rec(_)\nRec(n) == Rec(n + 1) + 1\nE(v) == ${e}\nInit == ${p.init ?? 'x = 0 /\\ y \\in {0, 1}'}\nNext == ${p.next ?? NEXT}\n${p.spec ? 'Spec == ' + p.spec + '\n' : ''}${p.defs ?? ''}`),
}))).filter(c => !NOT_YET.includes(c.name.slice(11)));
// an operator whose Java method fails in TLC with an exception that is not the module's own: a general error like
// any other (75 after TLC's second pass, where a module's own error gives 255), whatever our text for it is
const javaErrors = Object.entries({ tlcget: 'TLCGet("nosuch")', 'random-element': 'RandomElement({})', 'is-finite-set': 'IsFiniteSet(1)', max: 'Max({})', not: 'Not("a")' }).map(([n, e]) => ({
  name: 'eval-error-java-method-' + n, cfg: 'INIT Init\nNEXT Next\n',
  tla: m('M', 'Naturals, FiniteSets, TLC, FiniteSetsExt, Bitwise', `VARIABLES x, y\nInit == x = 0 /\\ y \\in {0, 1}\nNext == (${NEXT}) \\/ (x = 2 /\\ (${e}) = (${e}) /\\ x' = x /\\ y' = 1 - y)`),
}));
// a successor with an undefined variable: TLC has counted it, and has dealt with the successors found before it
const incomplete = Object.entries({ 'second-action': "(x < 3 /\\ x' = x + 1 /\\ y' = y) \\/ (x = 1 /\\ x' = 5)", 'first-action': "(x = 1 /\\ x' = 5) \\/ (x < 3 /\\ x' = x + 1 /\\ y' = y)",
  'one-action': "x < 3 /\\ \\E i \\in 1..3 : x' = x + i /\\ (i # 2 => y' = y)" }).map(([n, next]) => ({
  name: 'incomplete-successor-' + n, cfg: 'INIT Init\nNEXT Next\n', tla: m('M', 'Naturals', `VARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == ${next}`),
}));
// a set that TLC cannot count (2^31 elements or more) or will not build (a set of functions or records of more
// than a million elements), met in the third state: a general error with the states counted by then
const hugeSets = Object.entries({ interval: '(0..2147483647) = {}', subset: 'SUBSET (1..31) = {}', 'choose-functions': '(CHOOSE f \\in [1..31 -> {0, 1}] : TRUE) = <<>>',
  'cardinality-product': 'Cardinality((1..70000) \\X (1..70000)) = 0', 'forall-records': '\\A r \\in [a: 1..70000, b: 1..70000] : r = r', 'image-interval': '{<<i>> : i \\in 0..2147483647} = {}' }).map(([n, e]) => ({
  name: 'huge-set-' + n, cfg: 'INIT Init\nNEXT Next\n', tla: m('M', 'Naturals, FiniteSets', `VARIABLE x\nInit == x = 0\nNext == (x < 4 /\\ x' = x + 1) \\/ (x = 2 /\\ ${e} /\\ x' = 0)`),
}));
const INVS = invs => `INIT Init\nNEXT Next\nINVARIANTS ${invs}\nCHECK_DEADLOCK FALSE\n`;
// a process that logs where it started: strings, numbers and tuples in the state
const LOG = "VARIABLES phase, n, log\nInit == phase = \"idle\" /\\ n = 0 /\\ log = <<>>\nStart == phase = \"idle\" /\\ n < 4 /\\ phase' = \"busy\" /\\ log' = <<phase, n>> /\\ UNCHANGED n\nStep == phase = \"busy\" /\\ phase' = (IF n = 3 THEN \"late\" ELSE \"idle\") /\\ n' = n + 1 /\\ UNCHANGED log\nReset == phase = \"late\" /\\ phase' = \"idle\" /\\ n' \\in 0..2 /\\ log' = <<>>\nNext == Start \\/ Step \\/ Reset";
// issue 63: an action property and an invariant found to hold for thousands of combinations of the values
// they read (the memos of stepmemo.rs), also with the action false and the subscript unchanged; `t` is
// read by neither, so every combination comes back
const WIDE = (prop, sub = 'vars') => m('T', 'Naturals', `VARIABLES x, y, t\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0 /\\ t = 0\nNext == \\/ x < 40 /\\ x' = x + 1 /\\ UNCHANGED <<y, t>>\n        \\/ y < 40 /\\ y' = y + 1 /\\ UNCHANGED <<x, t>>\n        \\/ t < 2 /\\ t' = t + 1 /\\ UNCHANGED <<x, y>>\nSpec == Init /\\ [][Next]_<<x, y, t>>\nInv == x + y <= 80\nProp == [][${prop}]_${sub}`);
const WIDE_CFG = 'SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n';
export const cases = [
  { name: 'issue18-cardinality-of-nested-filter', cfg: INV, tla: m('T', 'FiniteSets, Naturals', `Keys == {"p", "q"} \\X {"x", "y"}\nVARIABLE on\nInit == on = [k \\in Keys |-> FALSE]\nNext == \\E k \\in Keys : on' = [on EXCEPT ![k] = TRUE]\nOpen == {k \\in Keys : on[k]}\nInv == Cardinality({k \\in Open : k[1] = "p"}) <= 1`) },
  ...[['cross', '{k \\in {0} \\X {0} : b}'], ['tuple-pattern', '{<<x, y>> \\in {0} \\X {0} : b}'], ['subset', '{k \\in SUBSET {0} : b}'], ['fcnset', '{f \\in [{0} -> {0}] : b}'],
    ['recset', '{r \\in [a : {0}] : b}'], ['named-base', '{k \\in S : b}', 'S == {0} \\X {0}'], ['explicit', '{k \\in {0} : b}'], ['interval', '{k \\in 0..0 : b}']]
    .map(([n, R, extra]) => ({ name: 'issue10-print-' + n, cfg: INV, tla: stale(R, P, extra) })),
  ...[['printt', 'PrintT(R) /\\ R = {}'], ['cardinality', 'Print(0, Cardinality(R) = 0)'], ['exists', 'Print(0, ~\\E k \\in R : TRUE)'], ['plain', 'R = {}'], ['id', 'Id(R) = {}']]
    .map(([n, Inv]) => ({ name: 'issue10-inv-' + n, cfg: INV, tla: stale('{k \\in {0} \\X {0} : b}', Inv) })),
  // issue 3: a lazy filtered set assigned in Init reads a variable assigned by an earlier conjunct
  { name: 'issue3-init-filter', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a = TRUE\n        /\\ y = {row \\in {1, 2} \\X {3} : a}\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-in-definition', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nF == {row \\in {1, 2} \\X {3} : a}\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y = F\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-nested', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y = <<[f |-> {row \\in {1, 2} \\X {3} : a}], {{s \\in SUBSET {1} : a}}>>\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-in-choice', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y \\in {{row \\in {1, 2} \\X {3} : a}, {}}\nNext == UNCHANGED <<a, y>>`) },
  // the same in a step, with the predicate on the old and on the new state
  { name: 'next-filter-of-old-state', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == /\\ n < 3 /\\ n' = n + 1\n        /\\ y' = {p \\in (0..3) \\X (0..1) : p[1] <= n}\nInv == Cardinality(y) = 2 * n`) },
  { name: 'next-filter-of-new-state', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == \\E d \\in 1..2 : /\\ n < 4 /\\ n' = n + d\n        /\\ y' = {p \\in (1..6) \\X (0..1) : p[1] <= n'}\nInv == Cardinality(y) = 2 * n`) },
  { name: 'filter-in-let-used-twice', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == LET S == {p \\in (0..3) \\X (0..1) : p[1] < n'} IN /\\ n < 3 /\\ n' = n + 1 /\\ y' = S \\cup y\nLive == {p \\in (0..3) \\X (0..1) : p[1] < n}\nInv == y = Live /\\ Cardinality(Live) = 2 * n`) },
  { name: 'issue15-exists-over-filtered-function-set', cfg: 'SPECIFICATION Spec\nINVARIANT Sound\n', file: 'Issue15.tla' },
  // behaviours fixed while porting (test/regress/port): parser rules, lazy sets, ALIAS, INSTANCE of an extended module
  { name: 'port-alias', file: 'port/Alias.tla' },
  { name: 'port-axiom-skip', file: 'port/AxiomSkip.tla' },
  { name: 'port-lazy-cup', file: 'port/LazyCup.tla' },
  { name: 'port-lazy-param', file: 'port/LazyParam.tla' },
  { name: 'port-lazy-union', file: 'port/LazyUnion.tla' },
  { name: 'port-instance-of-extended-module', file: 'port/MCBase.tla', also: ['port/Base.tla'] },
  { name: 'port-precedence-conflict-prefix-infix', file: 'port/PrecConflict.tla' },
  { name: 'port-precedence-conflict-infix-prefix', file: 'port/PrecConflict2.tla' },
  { name: 'port-step-reference', file: 'port/StepRef.tla' },
  // issue 31: an argument that reads the next state, passed down a chain of definitions, was recomputed at
  // every use (exponential in the depth). The test fails by timing out.
  { name: 'issue31-primed-argument-chain', file: 'Issue31.tla', cfg: 'SPECIFICATION Spec\nPROPERTY PropPrimed\nCHECK_DEADLOCK FALSE\n' },
  ...['P1', 'P2', 'P3'].map(p => ({ name: 'step-predicate-' + p, file: 'StepPair.tla', cfg: `SPECIFICATION Spec\nPROPERTY ${p}\nCHECK_DEADLOCK FALSE\n` })),
  { name: 'step-predicate-action-constraint', file: 'StepPair.tla', cfg: 'SPECIFICATION Spec\nACTION_CONSTRAINT C1\nCHECK_DEADLOCK FALSE\n' },
  // labels and subexpression selectors (TLA+ version 2), and three uses that SANY rejects
  { name: 'labels-and-subexpression-selectors', file: 'Labels.tla', also: ['LabelsBase.tla'] },
  // what TLC does not take apart (test/cli.test.ts has the names of the steps)
  { name: 'conjunction-lists-with-one-item', file: 'Bullets.tla' },
  { name: 'actions-of-instances', file: 'Held.tla', cfg: INV0, also: ['HeldInner.tla', 'HeldMid.tla'] },
  { name: 'actions-of-an-instance-as-the-specification', file: 'Held.tla', cfg: 'SPECIFICATION Through\n', also: ['HeldInner.tla', 'HeldMid.tla'] },
  { name: 'actions-of-an-instance-without-a-name', file: 'HeldBare.tla', cfg: INV0, also: ['HeldInner.tla'] },
  { name: 'actions-of-instances-without-with', file: 'HeldSame.tla', cfg: INV0, also: ['HeldInner.tla'] },
  ...[['label-not-found', 'F == lab:: 1', 'F!other'], ['label-without-bound-identifier', 'F == \\A i \\in {1} : lab:: i = 1', 'F!lab'], ['selector-of-missing-operand', 'F == <<1, 2>>', 'F!3']]
    .map(([n, def, e]) => ({ name: n, cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLE b\n${def}\nInit == b = ${e}\nNext == UNCHANGED b`) })),
  // issue 59: `X <- [M]Def` where the specification reaches the standard module M only through another one
  { name: 'issue59-scoped-override-of-a-module-reached-through-another', cfg: 'CONSTANT Nat <- [Naturals]MyNat\nSPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n',
    tla: m('G', 'Integers', `---- MODULE Base ----\nEXTENDS Integers\nVARIABLES x\nSpec == x = 0 /\\ [][(x \\in Nat /\\ x' = x + 1)]_x\n====\nVARIABLES x\nF == INSTANCE Base\nSpec == F!Spec\nMyNat == 0..1`) },
  // issue 50: a set of records or a product too large to build is an error, not an abort for lack of memory
  // (TLC: exit 10, an assumption that cannot be evaluated), and one with an empty component is empty
  ...[['record-set', '(CHOOSE r \\in [a: 1..1000, b: 1..1000, c: 1..1000] : r.a = 1).a = 1'], ['product', '(CHOOSE t \\in (1..1000) \\X (1..2000000) : t[1] = 1)[1] = 1'], ['empty-component', '\\A r \\in [a: {}, b: 1..1000000000] : r.b >= 1']]
    .map(([n, e]) => ({ name: 'issue50-huge-' + n, cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `ASSUME ${e}\nVARIABLE x\nInit == x = 0\nNext == x' = x`) })),
  // issue 45: a lazy filtered set whose predicate reads the state through a delayed binding (a LET name, an
  // operator argument, the substitution of an instance) was taken for a constant and kept its first value
  ...Object.entries({
    let: ["C == LET x == n IN {p \\in {0} \\X (1..2) : p[2] <= x}", 'Cardinality({p \\in C : TRUE}) = n'],
    'let-direct': ["C == LET x == n IN {p \\in {0} \\X (1..2) : p[2] <= x}", 'Cardinality(C) = n'],
    argument: ["F(x) == {p \\in {0} \\X (1..2) : p[2] <= x}\nC == F(n)", 'Cardinality({p \\in C : TRUE}) = n'],
    'function-argument': ["G(f) == {p \\in (DOMAIN f) \\X (1..2) : p[2] <= f[0]}\nC == G([y \\in {0} |-> n])", 'Cardinality({p \\in C : TRUE}) = n'],
    instance: ["---- MODULE Inner ----\nEXTENDS Naturals\nCONSTANT K\nC == {p \\in {0} \\X (1..2) : p[2] <= K}\n====\nI == INSTANCE Inner WITH K <- n\nC == I!C", 'Cardinality({p \\in C : TRUE}) = n'],
    'primed-argument': ["F(x) == {p \\in {0} \\X (1..2) : p[2] <= x}\nK(S) == Card(S') = Card(S) + 1", "[][K(F(n))]_n"],
  }).map(([n, [defs, inv]]) => ({ name: 'issue45-filter-reads-state-through-' + n, cfg: `INIT Init\nNEXT Next\n${inv.startsWith('[]') ? 'PROPERTY' : 'INVARIANT'} Inv\nCHECK_DEADLOCK FALSE\n`,
    tla: m('T', 'Naturals, FiniteSets', `VARIABLE n\nCard(S) == Cardinality({p \\in S : TRUE})\n${defs}\nInit == n = 0\nNext == n < 2 /\\ n' = n + 1\nInv == ${inv}`) })),
  { name: 'issue45-filter-in-a-guard', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, FiniteSets', "VARIABLES n, k\nC == LET x == n IN {p \\in {0} \\X (1..2) : p[2] <= x}\nInit == n = 0 /\\ k = 0\nInc == n < 2 /\\ n' = n + 1 /\\ UNCHANGED k\nUse == Cardinality({p \\in C : TRUE}) > k /\\ k' = k + 1 /\\ UNCHANGED n\nNext == Inc \\/ Use") },
  { name: 'issue45-filter-assigned-to-a-variable', cfg: INV, tla: m('T', 'Naturals, FiniteSets', "VARIABLES n, y\nF(x) == {p \\in {0} \\X (1..2) : p[2] <= x}\nInit == n = 0 /\\ y = F(n)\nNext == n < 2 /\\ n' = n + 1 /\\ y' = F(n')\nInv == Cardinality(y) = n") },
  // issue 58: an initial state is checked as soon as it is found, as in TLC: a violation comes before a
  // later state that cannot be computed, and an invariant sees what Init had done when the state was found
  ...[['violation-before-a-failing-state', 'Integers', 'x \\in {1, 2} /\\ (10 \\div (2 - x)) >= 0', 'x # 1'], ['invariant-reads-what-init-set', 'Integers, TLC', 'x \\in 1..3 /\\ TLCSet(1, x)', 'TLCGet(1) = x'], ['invariant-fails-on-the-first', 'Integers, TLC', 'x \\in 1..3 /\\ TLCSet(1, x)', 'TLCGet(1) = 3']]
    .map(([n, ext, init, inv]) => ({ name: 'issue58-initial-state-' + n, cfg: INV, tla: m('T', ext, `VARIABLE x\nInit == ${init}\nNext == UNCHANGED x\nInv == ${inv}`) })),
  // issue 61: TLCFP gave 0 for every value, so an invariant comparing fingerprints never failed
  { name: 'issue61-tlcfp-distinguishes-values', cfg: INV, tla: m('T', 'Naturals, TLC, TLCExt', "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == TLCFP(x) = TLCFP(0) /\\ TLCFP(<<x, 1>>) = TLCFP([i \\in 1..2 |-> IF i = 1 THEN x ELSE 1]) /\\ TLCFP(0..x) = TLCFP({i \\in {0, 1, 2} : i <= x})") },
  // issue 49: the k-subsets of a finite set are a finite set, also when there are too many to enumerate;
  // two SUBSETs are equal when their bases are
  { name: 'issue49-large-ksubset-is-finite', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, FiniteSets, FiniteSetsExt', "ASSUME IsFiniteSet(kSubset(10, 1..30)) /\\ Cardinality(kSubset(10, 1..30)) = 30045015\nASSUME SUBSET (1..30) = SUBSET (1..30) /\\ SUBSET (1..30) # SUBSET (1..31)\nVARIABLE x\nInit == x = 0\nNext == x' = x") },
  // issue 60: Trace is the behaviour by which the search first reached the state: in an invariant and in an
  // action that of the state, in a constraint and under a prime that of the state being expanded and then
  // the successor. Each case holds, or stops where it does, only with those values.
  ...Object.entries({
    'in-an-invariant': ['INVARIANT Inv', "Inv == /\\ Trace[Len(Trace)] = [x |-> x, y |-> y] /\\ Trace[1].x \\in {0, 1} /\\ Trace[1].y = \"a\"\n       /\\ \\A i \\in 1..(Len(Trace) - 1) : Step(Trace[i], Trace[i + 1])\n       /\\ (x = 4 => Trace = <<[x |-> 0, y |-> \"a\"], [x |-> 2, y |-> \"b\"], [x |-> 4, y |-> \"b\"]>>)"],
    'ends-the-search': ['INVARIANT Inv', 'Inv == Len(Trace) < 3'],
    'in-a-constraint': ['CONSTRAINT Con\nINVARIANT Inv', "Con == Len(Trace) <= 2 /\\ Trace[Len(Trace)] = [x |-> x, y |-> y]\nInv == x <= 4"],
    'in-an-action-constraint': ['ACTION_CONSTRAINT Con', "Con == Len(Trace) < 2 /\\ Trace' = Append(Trace, [x |-> x', y |-> y'])"],
    'in-an-action-property': ['PROPERTY Prop', "Prop == [][Trace[Len(Trace)] = [x |-> x, y |-> y] /\\ (x = 2 /\\ y = \"a\" /\\ x' = 4 => Trace = <<[x |-> 1, y |-> \"a\"], [x |-> 2, y |-> \"a\"]>>)]_<<x, y>>"],
    'with-a-view': ['VIEW View\nINVARIANT Inv', "View == x\nInv == Trace[Len(Trace)] = [x |-> x, y |-> y] /\\ (x = 4 => Len(Trace) = 3 /\\ Trace[2].x = 2)"],
    'in-a-temporal-property': ['PROPERTY Live', 'Live == <>[](Len(Trace) < 3)'],
  }).map(([n, [cfg, defs]]) => ({ name: 'issue60-trace-' + n, cfg: `${n === 'in-a-temporal-property' ? 'SPECIFICATION Spec' : 'INIT Init\nNEXT Next'}\n${cfg}\nCHECK_DEADLOCK FALSE\n`,
    tla: m('T', 'Naturals, Sequences, TLCExt', `VARIABLES x, y\nInit == x \\in {0, 1} /\\ y = "a"\nNext == \\/ x < 3 /\\ x' = x + 1 /\\ y' = y\n        \\/ x < 3 /\\ x' = x + 2 /\\ y' = "b"\nStep(s, t) == \\/ t.x = s.x + 1 /\\ t.y = s.y\n              \\/ t.x = s.x + 2 /\\ t.y = "b"\nSpec == Init /\\ [][Next]_<<x, y>>\n${defs}`) })),
  { name: 'issue60-trace-in-an-action', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, Sequences, TLCExt', "VARIABLE x\nInit == x \\in {0, 5} /\\ Trace = <<[x |-> x]>>\nNext == Len(Trace) < 3 /\\ x' = x + 1 /\\ Trace' = Append(Trace, [x |-> x'])") },
  // ... and over a thousand states: a state that carries its own history has one behaviour, which Trace must be
  ...[['', 'INVARIANT Inv'], ['-in-a-constraint', 'CONSTRAINT Con'], ['-under-a-prime', 'ACTION_CONSTRAINT Step']].map(([n, cfg]) => ({ name: 'issue60-trace-is-the-history' + n, cfg: `INIT Init\nNEXT Next\n${cfg}\nCHECK_DEADLOCK FALSE\n`,
    tla: m('T', 'Naturals, Sequences, TLCExt', `VARIABLES x, h\nXs(t) == [i \\in 1..Len(t) |-> t[i].x]\nInit == x \\in 0..2 /\\ h = <<x>>\nNext == Len(h) < 6 ${n ? '' : '/\\ Xs(Trace) = h '}/\\ \\E d \\in 1..3 : x' = (x * 3 + d) % 17 /\\ h' = Append(h, x')\nInv == Xs(Trace) = h /\\ Trace[Len(Trace)] = [x |-> x, h |-> h]\nCon == Xs(Trace) = h\nStep == Xs(Trace') = h'`) })),
  // ... and CounterExample is the empty graph wherever it is not a postcondition after a violation
  { name: 'issue60-counterexample-during-the-search', cfg: INV, tla: m('T', 'Naturals, TLCExt', "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == CounterExample = [state |-> {}, action |-> {}]") },
  // issue 49, the rest: SUBSET of more than 20 elements and a kSubset too large to enumerate are walked, not
  // built, by a quantifier, CHOOSE, an assignment and a filter, in TLC's order (by size, then by position)
  ...Object.entries({
    'choose-and-quantify-over-subset': "ASSUME Cardinality(CHOOSE E \\in SUBSET ((1..6) \\X (1..6)) : Cardinality(E) = 2 /\\ \\A e \\in E : e[1] # e[2]) = 2\nASSUME (CHOOSE s \\in SUBSET (1..30) : Cardinality(s) = 3 /\\ 30 \\in s) = {1, 2, 30}\nASSUME (\\E s \\in SUBSET (1..30) : Cardinality(s) = 2) /\\ ~(\\A s \\in SUBSET (1..30) : Cardinality(s) > 0)",
    'choose-and-quantify-over-ksubset': "ASSUME Cardinality(CHOOSE s \\in kSubset(10, 1..30) : 1 \\in s) = 10 /\\ (CHOOSE s \\in kSubset(10, 1..30) : 5 \\notin s) = (1..11) \\ {5}\nASSUME (\\E s \\in kSubset(10, 1..30) : 1 \\in s) /\\ (\\A s \\in kSubset(9, 1..22) : Cardinality(s) = 9)",
    // the first bound variable varies fastest, whichever of the sets is walked
    'several-bounds': "ASSUME (\\E i \\in 1..2, t \\in kSubset(10, 1..30) : i = 2 /\\ 12 \\in t) /\\ (\\E t \\in kSubset(10, 1..30), i \\in 1..2 : i = 1 /\\ 12 \\in t)\nASSUME \\E s \\in SUBSET (1..30), t \\in kSubset(10, 1..30) : s = {30} /\\ t = 1..10\nASSUME \\E s, t \\in kSubset(9, 1..22) : s = 1..9 /\\ t = (1..8) \\cup {10}",
    'filter-of-subsets': "F == {s \\in SUBSET (1..21) : Cardinality(s) = 2}\nASSUME Cardinality(F) = 210 /\\ (CHOOSE s \\in F : 5 \\in s) = {1, 5}\nASSUME {t \\in kSubset(9, 1..22) : 1..8 \\subseteq t} = {(1..8) \\cup {i} : i \\in 9..22}",
    'random-element': "ASSUME Cardinality(RandomElement(kSubset(5, 1..50))) = 5 /\\ RandomElement(kSubset(5, 1..50)) \\subseteq 1..50\nASSUME RandomElement(SUBSET (1..22)) \\subseteq 1..22",
    // what answered without the elements still does: a function over a filter of such a set is applied and
    // changed without its domain being enumerated, a definition whose value is such a filter is only asked
    // about membership, an intersection enumerates its other side
    'function-over-a-filter': "f == [s \\in {t \\in kSubset(10, 1..30) : 1 \\in t} |-> Cardinality(s)]\ng == [s \\in {t \\in SUBSET (1..30) : Cardinality(t) = 2} |-> Cardinality(s)]\nASSUME f[1..10] = 10 /\\ [f EXCEPT ![1..10] = 3][1..10] = 3 /\\ g[{1, 2}] = 2 /\\ [g EXCEPT ![{1, 2}] = 3][{1, 3}] = 2\nASSUME LET Good == {a \\in {b \\in SUBSET (1..30) : Cardinality(b) = 2} : 1 \\in a} IN {1, 2} \\in Good /\\ {2, 3} \\notin Good\nASSUME Cardinality({s \\in kSubset(10, 1..30) : 1 \\in s} \\cap {1..10, 2..11}) = 1",
    // what TLC refuses: a kSubset of more than 2^31 - 1 subsets, a set kept of more than a million elements
    'ksubset-with-too-many-subsets': "ASSUME \\E s \\in kSubset(15, 1..40) : 1 \\in s",
    'filter-that-keeps-too-many': "ASSUME \\E t \\in {s \\in kSubset(5, 1..50) : 1 \\notin s} : 2 \\in t",
    'random-element-of-too-many': "ASSUME RandomElement(SUBSET (1..31)) \\subseteq 1..31",
  }).map(([n, assumes]) => ({ name: 'issue49-' + n, cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, FiniteSets, FiniteSetsExt, TLC', `${assumes}\nVARIABLE x\nInit == x = 0\nNext == x' = x`) })),
  { name: 'issue49-states-from-a-subset', cfg: INV, tla: m('T', 'Naturals, FiniteSets', "VARIABLES x, y\nInit == x \\in SUBSET (1..21) /\\ Cardinality(x) <= 1 /\\ y = 0\nNext == /\\ y = 0 /\\ Cardinality(x) = 0\n        /\\ x' \\in SUBSET (1..21) /\\ Cardinality(x') = 2 /\\ (21 \\in x' \\/ 1 \\in x')\n        /\\ y' = 1\nInv == ~(y = 1 /\\ x = {2, 21})") },
  { name: 'issue49-states-through-a-filter-and-a-ksubset', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, FiniteSets, FiniteSetsExt', "VARIABLES x, y\nOne(i) == (1..8) \\cup {i}\nInit == x \\in {s \\in kSubset(9, 1..22) : 1..8 \\subseteq s} /\\ y = 0\nNext == \\/ y = 0 /\\ x = One(9) /\\ x' \\subseteq (1..21) /\\ Cardinality(x') = 20 /\\ y' = 1\n        \\/ y = 0 /\\ x = One(10) /\\ x' \\in kSubset(9, 1..22) /\\ (\\A i \\in x' : i > 12) /\\ y' = 2\n        \\/ y = 0 /\\ x = One(11) /\\ (\\E s \\in kSubset(9, 1..22) : 14..21 \\subseteq s /\\ x' = s) /\\ y' = 3\n        \\/ y = 0 /\\ x = One(12) /\\ (\\E s \\in {t \\in kSubset(9, 1..22) : 15..22 \\subseteq t} : x' = s) /\\ y' = 4\n        \\/ y = 0 /\\ x = One(13) /\\ x' \\in {t \\in kSubset(5, 1..50) : 1 \\notin t} /\\ (\\A i \\in x' : i > 44) /\\ y' = 5") },
  // compiled code walks too: CHOOSE and quantifiers that stop early over 2^30 subsets, and over 2^21 an \\E in
  // an action and quantifiers that go through all of them
  { name: 'issue49-compiled-code-walks', cfg: INV, tla: m('T', 'Naturals, FiniteSets', "VARIABLE x\nS == SUBSET (1..30)\nT == SUBSET (1..21)\nInit == x = 1\nNext == \\/ x = 1 /\\ \\E s \\in T : Cardinality(s) = 1 /\\ s \\subseteq {2, 3} /\\ x' \\in s\n        \\/ x > 1 /\\ x < 5 /\\ x' = x + 2\nInv == /\\ (CHOOSE s \\in S : x \\in s /\\ 30 \\in s) = {x, 30}\n       /\\ ~(\\A s \\in S : x + 24 \\notin s)\n       /\\ \\E s \\in S : s = {x, x + 1}\n       /\\ x = 1 => /\\ \\A s \\in T : x \\in s => s # {}\n                   /\\ ~(\\E s \\in T : Cardinality(s) = 22)") },
  { name: 'issue49-function-over-a-filter-in-a-step', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, FiniteSets, FiniteSetsExt', "VARIABLES x, r\nOf(n) == [s \\in {t \\in kSubset(10, 1..30) : n + 1 \\in t} |-> Cardinality(s)]\nInit == x = 0 /\\ r = [f |-> 0]\nNext == /\\ x < 2\n        /\\ x' = x + Of(x)[1..10] - 9\n        /\\ r' = [f |-> [Of(x) EXCEPT ![1..10] = x][1..10] + [a |-> Of(x)].a[(1..9) \\cup {30}]]") },
  // issue 60: after a run without a violation, CounterExample is the empty graph and its trace is empty
  { name: 'issue60-counterexample-of-a-clean-run', cfg: 'INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals, TLC, TLCExt', "VARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == CounterExample = [action |-> {}, state |-> {}] /\\ ToTrace(CounterExample) = <<>>") },
  // recursive operators are compiled as functions, and a function handed to one is applied point by point:
  // the values, the cells the step cache notes, and the errors are those of the tree-walker and of TLC
  { name: 'recursive-operators', file: 'Recursive.tla' },
  { name: 'recursive-operator-reads-in-the-step-cache', file: 'RecursiveCache.tla' },
  // a recursive operator that takes the elements of a set one at a time runs as a loop: the values, the order
  // of the elements and the errors are those of the recursion
  { name: 'recursive-operators-over-a-set', file: 'SetFold.tla' },
  ...Object.entries({
    'outside-the-domain': 'Sum(f, 0..x) >= 0',
    'not-a-set': 'x < 2 \\/ Count(IF x = 2 THEN <<1>> ELSE {}) = 0',
    'overflow': 'Prod(1..x) > 0',
    'element-of-another-kind': 'Alt(IF x = 2 THEN {"a"} ELSE {x}) < 5',
    // the call on the left: the operator fails on the last element, which is the first it is applied to
    'step-with-the-call-on-the-left': 'Len(Left(IF x = 2 THEN {1, 2} ELSE {<<x>>})) > 0',
  }).map(([n, inv]) => ({ name: 'recursive-operator-over-a-set-error-' + n, cfg: INV, tla: m('T', 'Integers, Sequences', `VARIABLE x
RECURSIVE Sum(_, _), Count(_), Prod(_), Alt(_), Left(_)
Sum(g, S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \\in S : TRUE IN g[e] + Sum(g, S \\ {e})
Count(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \\in S : TRUE IN 1 + Count(S \\ {e})
Prod(S) == IF S = {} THEN 1 ELSE LET e == CHOOSE e \\in S : TRUE IN (e * 100000) * Prod(S \\ {e})
Alt(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \\in S : TRUE IN e - Alt(S \\ {e})
Left(S) == IF S = {} THEN <<>> ELSE LET e == CHOOSE e \\in S : TRUE IN Left(S \\ {e}) \\o e
f[i \\in 0..2] == i + x
Inv == ${inv}
Init == x = 0
Next == x < 3 /\\ x' = x + 1`) })),
  ...Object.entries({
    'outside-the-domain': 'f[i \\in 0..2] == i + x\nRECURSIVE S(_, _)\nS(g, k) == IF k = 0 THEN g[0] ELSE g[k] + S(g, k - 1)\nInv == S(f, x) >= 0',
    'wrong-number-of-arguments': 'f[i \\in 0..5, j \\in 0..1] == i + x\nAp(g, k) == g[k, 0]\nAp1(g, k) == g[k]\nInv == Ap(f, x) >= 0 /\\ (x < 2 \\/ Ap1(f, x) >= 0)',
    'not-a-boolean': 'RECURSIVE B(_)\nB(k) == IF k = 0 THEN 7 ELSE B(k - 1)\nInv == x < 2 \\/ B(x)',
  }).map(([n, defs]) => ({ name: 'recursive-operator-error-' + n, cfg: INV, tla: m('T', 'Naturals', `VARIABLE x\n${defs}\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1`) })),  // a function left unevaluated for `f[1]` is not the value of `f` anywhere else, and one that reads the next
  // state is not kept from one next state to another
  { name: 'function-parameter-applied-and-used-whole', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals', "VARIABLES x, y, z\nF[i \\in {1, 2}] == x + i\nRECURSIVE R(_, _)\nR(f, k) == IF k = 0 THEN (IF f[1] > 0 THEN f ELSE <<>>) ELSE R(f, k - 1)\nOp(f) == f[1] > 0 /\\ y' = f\nInit == x = 0 /\\ y = <<>> /\\ z = <<>>\nNext == Op(F) /\\ z' = R(F, 2) /\\ x' = (x + 1) % 3") },
  { name: 'function-of-the-next-state-as-an-argument', cfg: 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n', tla: m('T', 'Naturals', "VARIABLES x, y\nF[i \\in {1, 2}] == x' + i\nOp(a) == \\E v \\in {1, 2} : x' = v /\\ a > 2 /\\ y' = a\nInit == x = 0 /\\ y = 0\nNext == Op(F[1])") },
  // issue 43: an invariant found true is not evaluated again inside a later one that names it
  // (`Small == TypeOK /\ ...` after TypeOK). The result is that of evaluating both: the later one fails
  // where the earlier holds; the earlier one fails, in either order; named inside a quantifier, under a
  // negation, in the next state (which is another state), listed twice; in a step and in an initial state
  ...Object.entries({ 'later-fails': 'TypeOK Small', 'includer-first': 'Small TypeOK', 'earlier-fails': 'Tight TightSmall', 'earlier-fails-inside': 'TightSmall Tight', 'in-a-quantifier': 'TypeOK Small Nested',
    'listed-twice': 'TypeOK TypeOK Small', negated: 'Tight NotTight', holds: 'TypeOK Loose', 'in-the-next-state': 'TypeOK Step' })
    .map(([n, invs]) => ({ name: 'issue43-invariant-in-invariant-' + n, cfg: INVS(invs), tla: m('T', 'Naturals', SHARED) })),
  ...[['fails', 'TypeOK Inv'], ['holds', 'TypeOK Fine']].map(([n, invs]) => ({ name: 'issue43-invariant-in-invariant-initial-state-' + n, cfg: INVS(invs),
    tla: m('T', 'Naturals', "VARIABLES x, y\nTypeOK == x \\in 0..9 /\\ y \\in 0..9\nInv == TypeOK /\\ x + y < 18\nFine == TypeOK /\\ x + y < 19\nInit == TypeOK\nNext == UNCHANGED <<x, y>>") })),
  // ... and where the search skips an invariant it knows to hold (a step that changes nothing its conjuncts
  // read, or values seen before), a later one that names it still takes it for true
  ...[['holds', 'ZW'], ['fails', 'ZWbad']].map(([n, last]) => ({ name: 'issue43-invariant-in-invariant-known-to-hold-' + n, cfg: INVS('TypeOK XY ' + last),
    tla: m('T', 'Naturals', "VARIABLES x, y, z, w\nTypeOK == x \\in 0..3 /\\ y \\in 0..3 /\\ z \\in 0..6 /\\ w \\in 0..2\nXY == TypeOK /\\ x + y < 7\nZW == XY /\\ TypeOK /\\ z + w < 9\nZWbad == XY /\\ TypeOK /\\ z + w < 7\nInit == x = 0 /\\ y = 0 /\\ z = 0 /\\ w = 0\n"
      + "Next == \\/ x < 3 /\\ x' = x + 1 /\\ UNCHANGED <<y, z, w>>\n        \\/ y < 3 /\\ y' = y + 1 /\\ UNCHANGED <<x, z, w>>\n        \\/ z < 6 /\\ z' = z + 1 /\\ UNCHANGED <<x, y, w>>\n        \\/ z = 6 /\\ w < 2 /\\ w' = w + 1 /\\ UNCHANGED <<x, y, z>>") })),
  // ... and an invariant that holds under the substitution of an instance says nothing about the same
  // definition outside the instance
  { name: 'issue43-invariant-of-an-instance-is-another-invariant', file: 'Issue43.tla', also: ['Issue43Base.tla'], cfg: 'SPECIFICATION Spec\nPROPERTIES IProp RootProp\nCHECK_DEADLOCK FALSE\n' },
  // issue 41: compiled code looks for a field first where it was in the record read at that place before;
  // here one place reads records that have the field first, second and third
  ...[['holds', 9], ['fails', 8]].map(([n, k]) => ({ name: 'issue41-field-at-different-places-' + n, cfg: INV,
    tla: m('T', 'Naturals', `VARIABLE s\nRecs == {[a |-> 0, b |-> 0, v |-> 3], [a |-> 0, v |-> 2], [v |-> 1], [v |-> 4, z |-> 0]}\nInit == s = [v |-> 1]\nNext == s.v < 5 /\\ s' \\in Recs\nInv == s.v + s.v < ${k}`) })),
  // issue 52: GraphViz!DotDiGraph was the TRUE of its TLA+ definition. The strings are TLC's with -fp 0 (see the module)
  { name: 'issue52-dot-digraph', file: 'Issue52.tla' },
  // issue 53: the CBOR module, bytes and values as TLC gives them, through a file too; and input TLC refuses
  { name: 'issue53-cbor', file: 'Issue53.tla' },
  ...[['truncated-input', 'FromCBOR(<<130, 1>>) = <<1>>'], ['unknown-model-value', 'FromCBOR(<<216, 39, 97, 113>>) = 1'], ['duplicate-set-element', 'FromCBOR(<<217, 1, 2, 130, 1, 24, 1>>) = {1}'],
    ['float', 'FromCBOR(<<249, 0, 0>>) = 0'], ['infinite-set', 'ToCBOR(Nat) = <<>>'], ['missing-file', 'CBORDeserialize("no-such-file.cbor") = 0']]
    .map(([n, e]) => ({ name: 'issue53-cbor-' + n, cfg: '', tla: m('T', 'Naturals, CBOR', 'ASSUME ' + e) })),
  // an invariant on a new state that was computed from values, not taken from the step cache: its strings and
  // tuples get their ids before the memo of the invariant's conjuncts is asked; an interval never has an id
  ...Object.entries({
    holds: [LOG, '~(phase = "late" /\\ log = <<"idle", 3>> /\\ n = 5)'],
    violated: [LOG, '~(phase = "idle" /\\ log = <<"idle", 2>> /\\ n = 3)'],
    interval: ["VARIABLES phase, n, s\nInit == phase = \"a\" /\\ n = 0 /\\ s = 0..0\nUp == n < 4 /\\ n' = n + 1 /\\ s' = 0..n' /\\ phase' = (IF phase = \"a\" THEN \"b\" ELSE \"a\")\nFlip == phase' = (IF phase = \"a\" THEN \"b\" ELSE \"a\") /\\ UNCHANGED <<n, s>>\nNext == Up \\/ Flip", '~(phase = "a" /\\ s = 0..3)'],
  }).map(([n, [spec, inv]]) => ({ name: 'invariant-of-a-state-found-on-values-' + n, cfg: INV, tla: m('T', 'Naturals', `${spec}\nInv == phase \\in {"idle", "busy", "late", "a", "b"} /\\ ${inv} /\\ (phase = "late" => n = 4)`) })),
  // a CONSTRAINT is compiled like an invariant: it prunes initial states and successors alike, a state outside
  // it is counted as generated only, and one it cannot be evaluated in is an error with the tree-walker's words
  ...Object.entries({
    prunes: ['Len(q) <= 2 /\\ n # 1', 'Len(q) <= 3'],
    'of-a-definition-with-a-quantifier': ['Bounded', '\\A i \\in DOMAIN q : q[i] <= n + 1'],
    'cannot-be-evaluated': ['(6 \\div (3 - Len(q))) > 0', 'TRUE'],
    'reads-the-level': ['TLCGet("level") < 4 /\\ Len(q) <= 2', 'Len(q) <= 3'],
  }).map(([n, [con, inv]]) => ({ name: 'constraint-' + n, cfg: 'INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n',
    tla: m('T', 'Integers, Sequences, TLC', `VARIABLES q, n\nBounded == Len(q) <= 2 /\\ \\A i \\in DOMAIN q : q[i] < 2\nInit == q = <<>> /\\ n \\in 0..2\nPut == \\E v \\in 0..2 : q' = Append(q, v) /\\ UNCHANGED n\nGet == q # <<>> /\\ q' = Tail(q) /\\ n' = Head(q)\nNext == Put \\/ Get\nCon == ${con}\nInv == ${inv}`) })),
  // the order of strings: TLC has seen those that are tokens of a module it read (its standard modules too,
  // and _TLCTrace always) before the others, and CHOOSE takes the first; the number of states says which
  ...[['a-standard-module', 'Naturals, Sequences', '"zz", "seq", "val", "b", "a"'], ['no-module-named', 'Naturals', '"zz", "level", "out", "d", "e"'],
    ['its-own-tokens', 'Naturals', '"zz", "Next", "0", "x", "L"'], ['bags', 'Naturals, Bags', '"zz", "elt", "B1", "d", "f"']]
    .map(([n, ext, strs]) => ({ name: 'string-order-' + n, cfg: 'INIT Init\nNEXT Next\n', tla: m('T', ext, `VARIABLE x\nL == <<${strs}>>\nFirst == CHOOSE s \\in {L[i] : i \\in 1..5} : TRUE\nRank == CHOOSE i \\in 1..5 : L[i] = First\nInit == x = 0\nNext == x' = IF x < 3 * Rank THEN x + 1 ELSE x`) })),
  // TLCGet("level") of the next state inside ENABLED is 1 in TLC, whatever the level of the state
  ...[['is-one', "L' = 1 /\\ Next"], ['is-one-after-the-step', "Next /\\ L' = 1"], ['is-not-one-more', "Next /\\ L' = L + 1"]]
    .map(([n, e]) => ({ name: 'level-of-the-next-state-in-enabled-' + n, cfg: INV, tla: m('T', 'Naturals, TLC', `VARIABLE x\nL == TLCGet("level")\nInit == x = 0\nNext == x' = (x + 1) % 4\nInv == ENABLED (${e})`) })),
  // issue 101: temporal properties checked without the states where the steps of the search decide the
  // fairness conditions, and on kept states where they do not (see the module): every way of writing the
  // fairness, with every kind of property, alone, under a VIEW and under a CONSTRAINT
  ...['Spec', 'PerProc', 'PerAction', 'Strong', 'Whole', 'Mixed', 'Let', 'Other'].flatMap(spec => ['Live', 'Some', 'Often', 'Settles', 'Enters'].flatMap(prop =>
    [['', ''], ['-view', 'VIEW V\n'], ['-constraint', 'CONSTRAINT Few\n']].map(([n, extra]) => ({ name: `issue101-${spec}-${prop}${n}`.toLowerCase(), file: 'Issue101.tla',
      cfg: `SPECIFICATION ${spec}\nCONSTANT N = 3\nINVARIANT Mutex\nPROPERTY ${prop}\n${extra}` })))),
  { name: 'issue63-many-combinations', cfg: WIDE_CFG, tla: WIDE("x' + y' > x + y") },
  { name: 'issue63-many-combinations-quiet', cfg: WIDE_CFG, tla: WIDE("x' > x /\\ y >= 0", 'x') },
  { name: 'issue63-many-combinations-violated', cfg: WIDE_CFG, tla: WIDE("x' + y' > x + y /\\ ~(x = 39 /\\ y = 37 /\\ x' = 40)") },
  { name: 'issue63-many-combinations-quiet-violated', cfg: WIDE_CFG, tla: WIDE("x' > x /\\ y >= 0 /\\ ~(x = 39 /\\ y = 37)", 'x') },
  ...evalErrors, ...javaErrors, ...incomplete, ...hugeSets,
  // `f @@ g` over keys that are all numbers or all strings is one merging pass, any other keys are sorted:
  // the first function's value stands for a key of both, and the result is a tuple or a record when its
  // domain says so (the search builds each function by `@@` and by a constructor: they must be one state)
  { name: 'function-merge', file: 'FcnMerge.tla' },
  // The search for a key in a domain or for an element in a set (`value::bsearch`) has a loop of its own
  // for a number among numbers, a model value among model values and a string among strings. Among
  // values of other kinds the answer, or TLC's refusal to compare, must be that of the general search.
  { name: 'search-among-other-kinds', cfg: SEARCH_CFG, tla: SEARCH(`/\\ (x \\in S) = (x \\in 1..3)
       /\\ a \\in S /\\ b \\in S
       /\\ F[a] = 10 /\\ F[b] = 12
       /\\ (x \\in DOMAIN F) = (x \\in {1, 2, 5})
       /\\ (x \\in DOMAIN F => F[x] = 10 + x)
       /\\ (x \\in DOMAIN G => G[x] = x * x)
       /\\ (x \\in DOMAIN G) = (x % 2 = 0)
       /\\ "s" \\in W /\\ "u" \\in W /\\ "v" \\notin W
       /\\ [F EXCEPT ![b] = x][b] = x
       /\\ [G EXCEPT ![4] = x][4] = x`) },
  ...Object.entries({ 'number-among-strings': 'x \\in W', 'string-among-numbers': '"s" \\in {1, 2, 3}', 'string-among-keys': 'F["s"] = 1', 'number-among-model-values-and-a-string': 'x \\in {a, "s", b}' })
    .map(([k, e]) => ({ name: 'search-' + k, cfg: SEARCH_CFG, tla: SEARCH('x < 2 \\/ ' + e) })),
  // A worker of the parallel search lets go of the values of variables it has not met for a level; here
  // they come back, by a state, by a step that builds one and by a memo (see the module), also on the
  // way to a violation
  { name: 'worker-values-come-back', file: 'Returns.tla' },
  { name: 'worker-values-come-back-violated', file: 'Returns.tla', cfg: 'SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Grows Twice\nCHECK_DEADLOCK FALSE\n' },
  // Operators of a LET as actions: Next is taken apart through them (L(1), L(2), the two parts of Op for
  // M, T), and the fairness conditions name the same actions through a LET of their own and directly
  ...['P1', 'P2', 'P3'].map(p => ({ name: 'let-operator-actions-' + p.toLowerCase(), cfg: `SPECIFICATION Spec\nPROPERTY ${p}\n`, tla: m('LetLive', 'Naturals', `VARIABLES x, y
Init == x = 0 /\\ y = 0
Op(i, j) == \\/ x + i <= 3 /\\ x' = x + i /\\ y' = j
            \\/ x = 3 /\\ x' = 0 /\\ y' = j
Next == LET L(i) == Op(i, y)
            M == Op(0, 1)
            T == y = 1 /\\ y' = 0 /\\ x' = x
        IN L(1) \\/ L(2) \\/ M \\/ T
Fair == LET L(i) == Op(i, y) IN WF_<<x, y>>(L(1)) /\\ SF_<<x, y>>(Op(0, 1)) /\\ WF_<<x, y>>(Next)
Spec == Init /\\ [][Next]_<<x, y>> /\\ Fair
P1 == []<>(x = 3)
P2 == []<>(y = 1)
P3 == <>[](y = 0)`) })),
];
