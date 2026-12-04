# TLC behaviour reference (derived from the Java source)

Source root: `tlatools/org.lamport.tlatools/src` of tlaplus/tlaplus at commit d8fb231 (`scripts/fetch-refs.sh` puts
it under `$EVERYSTATE_REFS/tlaplus`). Citations are `file:line`
relative to that root. Abbreviations: `V/` = `tlc2/value/impl/`, `T/` = `tlc2/tool/`,
`TI/` = `tlc2/tool/impl/`, `L/` = `tlc2/tool/liveness/`, `O/` = `tlc2/output/`.
Everything below was read from the code. Items marked **(not traced)** were not followed to the end.

---

## 1. Value ordering (`compareTo`), equality, normalization

### 1.1 Atoms

| Class | Same-kind compare | Other kind |
|---|---|---|
| `BoolValue` | `FALSE(0) < TRUE(1)`: `x - y` (V/BoolValue.java:38-44) | not a `ModelValue` => fail; else `mv.modelValueCompareTo(this)` (:45-49) |
| `IntValue` | `Integer.compare` (V/IntValue.java:74-78) | same pattern (:79-83) |
| `StringValue` | `this.val.compareTo(other.val)` on `UniqueString` (V/StringValue.java:47-50) | same pattern (:52-56) |
| `ModelValue` | `this.val.compareTo(other.val)` on `UniqueString` (V/ModelValue.java:160-173) | see 1.3 |

**Strings and model values do NOT compare by contents.** `UniqueString.compareTo` is
`return this.tok - uniqueString.tok;` with the lexicographic version commented out
(util/UniqueString.java:227-231). `tok` is `++tokenCnt` assigned the first time a string is interned
(util/InternTable.java:118-120, 130-152). So the order is the *order of first interning in the JVM run*:

- The config file is parsed before SANY runs (TI/Spec.java:99-100), so model values
  (`ModelValue.make` -> `UniqueString.uniqueStringOf`, V/ModelValue.java:91) and config strings
  (`new StringValue(contents)`, TI/ModelConfig.java:531-577) are interned in config order, before any
  spec token.
- Every parser token image is interned when its `SyntaxTreeNode` is built
  (tla2sany/parser/SyntaxTreeNode.java:227, 245). A string literal token is interned *with its quotes*;
  the stripped contents are interned later, in semantic analysis, by `StringNode`
  (tla2sany/semantic/StringNode.java:35-39, created at tla2sany/semantic/Generator.java:3076).
  Consequence: a string `"x"` whose contents equal an identifier/keyword that was already lexed gets
  that identifier's (earlier) token; otherwise it gets a token at semantic-analysis time.
- Built-in names are interned by static initializers (e.g. tla2sany/semantic/ASTConstants.java:117-140).
- The whole order, read from the table itself after runs of the nightly of 2026-11-06
  (`UniqueString.uidToUniqueString(tok)` for tok = 1, 2, ... in a shutdown hook):
  1. the configuration's model values and strings;
  2. the built-in operators and every spelling of them (`STRING`, `FALSE`, ..., `$AngleAct`, ..., `\leq`, `≤`, ...);
  3. the root module's header (`---- MODULE` is one token, then the name, then the dashes), then the
     kinds of syntax tree nodes (`N_ActDecl`, ...), then the image of every further token of the root
     module in the order of the text: identifiers, keywords, numbers, punctuation, strings with their
     quotes. An infix operator in use also gets a name with a dot (`=.`, `\in.`);
  4. the tokens of the other modules, one module at a time in the order of SpecObj.loadSpec
     (modanalyzer/SpecObj.java:903-990): `findNextUnresolvedExtention` (the first unresolved name after
     EXTENDS of the root, else recursively of its resolved extendees, then of its resolved instancees),
     and when there is none `findNextUnresolvedInstantiation`. ParameterizedSpecObj adds `_TLCTrace`
     (the module of the POSTCONDITION that writes the trace file) to the root's extendees, so `TLC`,
     `TLCExt`, `Naturals`, `Sequences`, `FiniteSets` and `Integers` are always read;
  5. `LAMBDA`, `$$InAssume`, `nullODN`, `nullOpArg`, `nullLabelNode`, then the contents of the strings,
     module by module in the order of SpecObj.calculateDependencies (extendees, instancees, the module);
     the names of an instance's operators (`I!Op`) are made here too;
  6. the Java method names of the overrides of the loaded modules (`SelectInSeq`, `error`, `getTrace`,
     ...; their order differs from run to run), the trace file's name, the strings made by constant
     definitions, `UnnamedAction`, the field names of TLCGet("config"), "revision" and "stats", the
     seeds, the jar's path, the field names of an action's record (`beginLine`, ..., `name`, `location`,
     `context`, `parameters`, `_action`);
  7. strings made while assumptions, initial states and steps are evaluated.

Fingerprints use string *contents* (V/RecordValue.java:743-746), so only ordering, not state identity,
depends on the intern order.

Error messages (exact; `ppr` = `Values.ppr(x.toString())`, see 3.4):

- Bool: `"Attempted to compare boolean " + ppr(this) + " with non-boolean:\n" + ppr(obj)` (V/BoolValue.java:46);
  equals: `"Attempted to compare equality of boolean " + ... + " with non-boolean:\n" + ...` (:63).
- Int: `"Attempted to compare integer " + ... + " with non-integer:\n" + ...` (V/IntValue.java:80);
  equals: `"Attempted to check equality of integer " + ... + " with non-integer:\n" + ...` (:97).
- String: `"Attempted to compare string " + ... + " with non-string:\n" + ...` (V/StringValue.java:53);
  equals: `"Attempted to check equality of string " + ... + " with non-string:\n" + ...` (:70).
- `member` on an atom: `"Attempted to check if the value:\n" + ppr(elem) + "\nis an element of the
  boolean|integer|string|model value " + ppr(this)` (V/BoolValue.java:77, IntValue.java:111,
  StringValue.java:84, ModelValue.java:275).

### 1.2 Sets, intervals, tuples, records, functions

- **SetEnumValue** (V/SetEnumValue.java:100-121): other side is `obj.toSetEnum()`; if that is null:
  model value => `modelValueCompareTo`, else fail
  `"Attempted to compare the set " + ppr(this) + " with the value:\n" + ppr(obj)` (:107). Otherwise both
  are normalized, then **cardinality first** (`sz - setElems.size()`), then elementwise in sorted order.
  equals fail: `"Attempted to check equality of the set " + ... + " with the value:\n" + ...` (:135).
- **IntervalValue** (V/IntervalValue.java:35-50): vs interval: size first; two empty intervals are
  equal; else `Integer.compare(low, low)`. Vs anything else: `this.toSetEnum().compareTo(obj)`.
  `member` of a non-int: fails `"Attempted to check if the value:\n" + ppr(elem) + "\nis in the integer
  interval " + ppr(this)` unless the interval is empty or elem is an *untyped* model value (:77-87).
- **TupleValue** (V/TupleValue.java:67-86): other = `obj.toTuple()`; if null,
  `this.toFcnRcd().compareTo(obj)`. Else **length first**, then elementwise. `member` on a tuple:
  `"Attempted to check set membership in a tuple value."` (:121).
- **RecordValue** (V/RecordValue.java:308-334): other = `obj.toRcd()`; if null: model value =>
  `modelValueCompareTo`, else fail `"Attempted to compare record:\n" + ppr(this) +
  "\nwith non-record\n" + ppr(obj)` (:315; equals: `"Attempted to check equality of record:\n" ...`, :348).
  Both normalized; **field count first**, then *all names* pairwise (`UniqueString.compareTo`, i.e.
  token order), then all values.
- **FcnRcdValue** (V/FcnRcdValue.java:150-259): other = `obj.toFcnRcd()`; null: model value =>
  `modelValueCompareTo`, else fail `"Attempted to compare the function " + ppr(this) +
  " with the value:\n" + ppr(obj)` (:158; equals: `"Attempted to check equality of the function " ...`,
  :268). Both normalized; **domain size first** (:164); then *all domain elements*, then all values
  (:205-216). Interval-domain variants: both intervals => compare `low`, then values (:226-236); mixed
  => the explicit domain must be all `IntValue` else `"Attempted to compare integer with
  non-integer\n" + ppr(dElem) + "."` (:188; the other branch's text has a colon: `non-integer:\n`, :242).
- Conversions used by the above (default returns null, V/Value.java:340-366):
  `TupleValue.toFcnRcd` = interval `1..n` domain (V/TupleValue.java:265-269); `TupleValue.toRcd` only
  for the empty tuple (:260-262); `RecordValue.toTuple` only for the empty record
  (V/RecordValue.java:446-448); `RecordValue.toFcnRcd` = string domain (:451-459);
  `FcnRcdValue.toTuple` succeeds iff domain is exactly `1..n` (V/FcnRcdValue.java:621-642);
  `FcnRcdValue.toRcd` iff explicit domain of all strings (:645-657).
  So comparison is **asymmetric**: `<<1>>.compareTo([a|->1])` goes through functions (and ends in
  int-vs-string failure), whereas `[a|->1].compareTo(<<1>>)` fails immediately with the record message.
- **SubsetValue** (V/SubsetValue.java:55-67): `SUBSET S` vs `SUBSET T` => `S.compareTo(T)`; otherwise
  `convertAndCache().compareTo(obj)` (the enumerated, deep-normalized `SetEnumValue`).
- **SetOfFcnsValue, SetOfRcdsValue, SetOfTuplesValue, SetCupValue, SetCapValue, SetDiffValue,
  UnionValue, SetPredValue**: all `this.convertAndCache().compareTo(obj)`
  (V/SetOfFcnsValue.java:48-50, SetOfRcdsValue.java:53-55, SetOfTuplesValue.java:64-66,
  SetCupValue.java:42-44, SetCapValue.java:36-38, SetDiffValue.java:36-38, UnionValue.java:48-50,
  SetPredValue.java:87-89), i.e. the `SetEnumValue` rules (cardinality, then elements).
- **LazyValue**: `"Error(TLC): Attempted to compare lazy values."` if not evaluated
  (V/LazyValue.java:210-216).

### 1.3 Model values (V/ModelValue.java)

- Type: `type = val.charAt(0)` iff `val.length() > 2 && val.charAt(1) == '_'`, else `0` = untyped
  (:93-97). At most `Short.MAX_VALUE+1` model values (:87-90).
- Untyped `mv.compareTo(x)`: model value => token compare; **anything else => `-1`** (:162-167).
  `x.compareTo(mv)` for a non-model `x` returns `mv.modelValueCompareTo(x)` = **`1`** (:218-226).
  So an untyped model value is smaller than every non-model value.
- Untyped equality: `false` against any non-model value, no error (:190-193, 239-247).
- Typed: comparable with same type or untyped (:171, :196-198). Otherwise:
  - `"Attempted to compare the differently-typed model values " + ppr(a) + " and " + ppr(b)` (:174)
  - `"Attempted to compare the typed model value " + ppr(a) + " and non-model value\n" + ppr(b)` (:178)
  - `"Attempted to check equality of the differently-typed model values " + ... + " and " + ...` (:201)
  - `"Attempted to check equality of typed model value " + ... + " and non-model value\n" + ...` (:207)
  - from the other side: `"Attempted to compare the typed model value " + ... + " and the non-model
    value\n" + ...` (:221), `"Attempted to check equality of the typed model value " + ... +
    " and the non-model value\n" + ...` (:242), `"Attempted to check if the typed model value " + ... +
    " is an element of\n" + ...` (:258).

### 1.4 Normalization

- `SetEnumValue.normalize()` sorts a copy with `ValueVec.sort(true)` (V/SetEnumValue.java:289-297):
  binary-insertion sort using `elem.compareTo(existing)`, dropping an element when `cmp == 0`
  (V/ValueVec.java:172-203). A comparison failure during sorting therefore surfaces as the
  "Attempted to compare ..." error of the *inserted* element's class.
- `member` on an unnormalized set is a linear `equals` scan; on a normalized set a binary search with
  `compareTo` (V/ValueVec.java:144-168) - the error text can differ accordingly.
- `RecordValue.normalize` sorts fields by name token; duplicate => `"Field name " + name +
  " occurs multiple times in record."` (V/RecordValue.java:601-641).
- `FcnRcdValue.normalize` sorts the explicit domain by `compareTo`; duplicate => `"The value\n" + d +
  "\noccurs multiple times in the function domain."` (V/FcnRcdValue.java:714-748). Interval-domain
  functions are always normalized (:60-65).
- `SetOfRcdsValue` sorts its field names at construction (V/SetOfRcdsValue.java:33-42, 287-320).

---

## 2. Enumeration order and CHOOSE

### 2.1 Who asks for which order

- Every bounded quantifier / set constructor goes through `Tool.contexts(...)`, which uses
  `Ordering.NORMALIZED` (TI/Tool.java:4075-4078, 4102, 4107). The default `elements(NORMALIZED)` is
  `toSetEnum().normalize().elements()` (V/EnumerableValue.java:83-97); `SubsetValue` overrides it with
  a native enumerator (V/SubsetValue.java:732-738). So `\E`, `\A`, `{e : x \in S}`, and action
  splitting always see a **sorted, duplicate-free** sequence.
- `x \in S` / `x' \in S` *assignments* call plain `elements()` (TI/Tool.java:818-850 init, :1422-1462 next, :3442-3478 enabled), which for lazy set values is
  **not** normalized (2.3).
- Multiple bound variables: `ContextEnumerator.nextElement` advances index 0 first
  (TI/ContextEnumerator.java:62-71, loop `for (int i = 0; i < enums.length; i++)`), so in
  `\E x \in S, y \in T` **`x` varies fastest**, `y` slowest.

### 2.2 Per class `elements()`

- `SetEnumValue`: the `Enumerator` constructor calls `normalize()`; yields sorted elements
  (V/SetEnumValue.java:475-494).
- `IntervalValue`: `low .. high` ascending (V/IntervalValue.java:353-374).
- `SubsetValue` (`elementsNormalized`, V/SubsetValue.java:534-604): over the normalized base set, by
  **increasing cardinality** `k = 0,1,...,n`; within one `k`, index combinations in lexicographic order
  (`{e0,e1}, {e0,e2}, ..., {e1,e2}, ...`). The bit-counter enumerator (:762-809) is only reachable via
  `elementsLexicographic()`. Nothing is built and the size of the base is not limited: `\E`, `\A`,
  CHOOSE and `x \in SUBSET S` go through any `SUBSET S` one subset at a time.
- `KSubsetValue` (`FiniteSetsExt!kSubset`; V/KSubsetValue.java:50-56, `SubsetValue.kElements` :627-641,
  `KElementEnumerator` :643-724): the index combinations of size `k` over the normalized base in
  lexicographic order, one at a time; `{{}}` for `k = 0`, empty for `k < 0` or `k` above the size of the
  base. Its limits are exceptions, not messages of their own: a count above 2^31 - 1 is
  `IllegalArgumentException("Subset too large.")` when the enumerator is made (:657-660), a count that
  does not fit 63 bits `"k=%s and n=%s"` (:616-618), and `size()` above 2^31 - 1 the latter too
  (V/KSubsetValue.java:87-92). In an assumption they read "Evaluating assumption ... failed." and the
  text; in a model TLC reports an unexpected exception, exit status 75.
- A set TLC constructs element by element holds at most `TLCGlobals.setBound` = 1000000 of them
  (`-maxSetSize`; tlc2/TLCGlobals.java:132, V/ValueVec.java:90-94): the next one is
  `"Attempted to construct a set with too many elements (>1000000)."`. That covers `{e : x \in S}`
  (counted before duplicates are removed) and `SetPredValue.toSetEnum` (:294-310), hence a quantifier
  or CHOOSE over `{x \in S : P}` (2.1), but neither `x \in {x \in S : P}` as an assignment, which filters
  `S` as it goes (:350-408), nor `SubsetValue.toSetEnum`, which allocates the vector whole.
- `size()` is an int, and a set whose count does not fit is an error wherever TLC counts it, which is
  before it enumerates in most places (`toSetEnum`, `elements(Ordering.RANDOMIZED)` of the generator,
  `Cardinality`, the fingerprint of a state): `SubsetValue.size` for 31 or more elements in S and
  `SetOfRcdsValue.size` by `Assert.fail(EC.TLC_MODULE_OVERFLOW, ...)` ("Overflow when computing the
  number of elements in:" and the set on the next line), `SetOfFcnsValue.size` with the same text but
  no code, `SetOfTuplesValue.size` with " in (A \X B)" on the same line, `IntervalValue.size` with
  "Size of interval value exceeds the maximum representable size (32bits): lo..hi.". In exhaustive
  checking all are unexpected exceptions (java.lang.RuntimeException, exit status 75). The simulator
  (tlc2/tool/Simulator.java) prints a TLCRuntimeException that has a code as "Error: " and the text,
  and one without as an unexpected exception, both followed by the behaviour and the Progress line and
  neither by the summary; exit status 255. The million bound above is `util.WrongInvocationException`.
- `RandomElement` (tlc2/module/TLC.java:381-437) builds every set that is not a set of functions,
  records or tuples or an interval (`toSetEnum`), so of `SUBSET S` it needs 2^|S| subsets in memory, and
  refuses 31 or more elements in S (`SubsetValue.size`, V/SubsetValue.java:184-197: "Overflow when
  computing the number of elements in:"); of a `kSubset` it refuses more than 2^31 - 1 subsets.
- `SetOfFcnsValue` (V/SetOfFcnsValue.java:458-640): empty if domain nonempty and range empty;
  otherwise an odometer over the normalized domain where the **last domain element varies fastest**
  (`for (int i = len-1; i >= 0; i--)`, :538-549, :623-634); each position iterates
  `range.elements()`. `[{} -> T]` yields exactly one empty function (:525-528, :610-613).
- `SetOfRcdsValue` (V/SetOfRcdsValue.java:472-529): fields are in sorted-name (token) order; odometer
  with the **last field fastest**.
- `SetOfTuplesValue` (V/SetOfTuplesValue.java:497-550): odometer, **last component
  fastest**.
- `SetCupValue`: all of `set1.elements()` then all of `set2.elements()`, **no de-duplication**
  (V/SetCupValue.java:298-304). `SetCapValue`: `set1` order filtered by `set2.member`
  (V/SetCapValue.java:280-312). `SetDiffValue`: `set1` order filtered (V/SetDiffValue.java:284-309).
  `UnionValue`: outer set order, then each inner set's order, no de-dup (V/UnionValue.java:336-380).
  `SetPredValue`: underlying order filtered by the predicate (V/SetPredValue.java:363-408).
  All of these return the cached normalized set once `convertAndCache` has run (e.g. after a
  fingerprint or comparison).

### 2.3 When lazy set values actually arise (TI/Tool.java evalAppl)

- `{a, b}` => unnormalized `SetEnumValue` (:2428-2436). `{e : x \in S}` => unnormalized
  `SetEnumValue`, values appended in context order (:2437-2449).
- `{x \in S : P}`: if `S` is `Reducible` (only `SetEnumValue` and `IntervalValue` implement it) an
  eager `SetEnumValue` in `S.elements()` order; otherwise a lazy `SetPredValue` (:2469-2515).
- `S \cup T`: `Reducible.cup` if either side is reducible, else `SetCupValue` (:2708-2719).
  `SetEnumValue.cup` is eager only when the other side is also `Reducible`, producing this-elements then
  the other's missing elements, unnormalized (V/SetEnumValue.java:217-237). `\cap`, `\` analogous
  (:2682-2700).
- `UNION S`: eager only if `S` and all its elements are `SetEnumValue` (V/UnionValue.java:215-239).
- `SUBSET S` => `SubsetValue`; `[S -> T]` => `SetOfFcnsValue`; `[a : S]` => `SetOfRcdsValue` (lazy).

### 2.4 CHOOSE (TI/Tool.java:2115-2200)

`inVal.normalize(); enumSet = inVal.elements(Ordering.NORMALIZED)`; returns the **first** element (in
normalized order) for which `P` is TRUE. Errors:

- not enumerable: `"Attempted to compute the value of an expression of\nform CHOOSE x \\in S: P, but S
  was not enumerable.\n" + expr` (:2121-2122)
- tuple form on a non-tuple: `"Attempted to compute the value of an expression of form\nCHOOSE <<x1,
  ... , xN>> \\in S: P, but S was not a set\nof N-tuples.\n" + expr` (:2166-2168)
- none satisfies: `"Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no
  element of S satisfied P.\n" + expr` (:2197-2198)
- unbounded: `"TLC attempted to evaluate an unbounded CHOOSE.\nMake sure that the expression is of form
  CHOOSE x \\in S: P(x).\n" + expr` (:2529-2534)
- non-boolean predicate: `EC.TLC_EXPECTED_VALUE` ("TLC expected a boolean value, but did not find one. ...").

---

## 3. Printing values and states

### 3.1 `toString` per class

- Bool `TRUE` / `FALSE` (V/BoolValue.java:192); Int decimal (V/IntValue.java:220); model value its
  name (V/ModelValue.java:393).
- String: `"` + escaped + `"`, escaping only `"` -> `\"`, `\` -> `\\`, TAB -> `\t`, LF -> `\n`,
  FF -> `\f`, CR -> `\r` (V/StringValue.java:212-261).
- Set: normalizes first, then `{e1, e2}`; empty `{}` (V/SetEnumValue.java:418-449).
- Interval: `low..high` (no spaces); empty interval prints `{}` (V/IntervalValue.java:307-313).
- Tuple: `<<e1, e2>>`; empty `<<>>` (V/TupleValue.java:366-378).
- Record: `[n1 |-> v1, n2 |-> v2]` (`RECORD_ARROW = " |-> "`, util/TLAConstants.java:134), fields in the
  record's current order: normalized order (name **token** order, not alphabetical) once normalized,
  construction order otherwise (V/RecordValue.java:781-796, snapshot :586-598). Values stored in states
  have been fingerprinted and are therefore normalized.
- Function (V/FcnRcdValue.java:957-1004), first matching rule:
  1. zero-length => `<<>>` (the empty function prints as the empty tuple);
  2. `isRcd()`: explicit domain of strings that are all "names" => `[a |-> 1, b |-> 2]`. `isName`
     (:912-924): only letters/digits/`_`, at least one letter, not starting `WF_`/`SF_` when length >= 4;
  3. `isTuple()`: domain exactly `1..n` => `<<v1, ..., vn>>` (:937-953);
  4. otherwise `(d1 :> v1 @@ d2 :> v2)` in normalized domain order.
- `SUBSET S`: if `TLCGlobals.expand` (default true, tlc2/TLCGlobals.java:291; `-terse` clears it) and
  `S.size() < 7`, the expanded set; else `SUBSET ` + S, parenthesized only for `ParenthesizedSubset`
  (V/SubsetValue.java:317-341).
- `[S -> T]`: expanded if `expand` and size `< TLCGlobals.enumBound` (2000, TLCGlobals.java:129), else
  `[S -> T]` (V/SetOfFcnsValue.java:415-449). Set of records: same threshold, else `[a: S, b: T]`
  (V/SetOfRcdsValue.java:404-444). Cartesian product: else `(S \X T)` (V/SetOfTuplesValue.java:453-468).

### 3.2 State printing (T/TLCStateMut.java:328-355)

```java
if (vlen == 1) { key + " = " + Values.ppr(val) + "\n" }
else for each var: "/\\ " + key + " = " + Values.ppr(val) + "\n"
```

- Variable order = `rootModule.getVariableDecls()` order (TI/SpecProcessor.java:473-483).
- One variable: no `/\ ` prefix. Every line ends in `\n` (so a printed state is followed by a blank
  line because the message printer uses `println`).
- With `-view`/`useView` and a VIEW, the view value is printed instead (:329-332).
- `-difftrace` uses `toString(lastState)`: only changed variables are listed (:358-392).

### 3.3 Trace state header (O/StatePrinter.java, T/TLCStateInfo.java, T/Action.java)

- Template `EC.TLC_STATE_PRINT2` (2217): `"%1%: %2%\n%3%"` (O/MP.java:1495-1500), params
  `{num, info, stateString, fp}`; message class STATE prefixes `"State "` in non-tool mode
  (O/MP.java:361-382). Result: `State 3: <Inc line 8, col 8 to line 8, col 17 of module M>` newline,
  then the state text.
- Initial state info is the literal `<Initial predicate>` (T/TLCStateInfo.java:21-23, 40-42): in model
  checking `TLCState.setAction` is a no-op (T/TLCState.java:198-206).
- Otherwise `Action.getLocation()` = `String.format("<%s%s %s>", name, params, pred.getLocation())`
  (T/Action.java:101-117, joiner :31-33): `name` = action name or `Action` if unnamed; `params` = values bound in
  the action context for the opDef's formal parameters, joined by `,` in `(...)`, empty string if none
  (so `<Send(1,a) line ...>`, no space after the comma).
- Location text: `"line " + bLine + ", col " + bCol + " to line " + eLine + ", col " + eCol +
  " of module " + name` (tla2sany/st/Location.java:344-361).

### 3.4 `Values.ppr` line breaking (tlc2/value/Values.java:32-43, tlc2/pprint/*)

`ppr(s) = PrettyPrint.mypp(s, 80)` (width from `-Dtlc2.value.Values.width`, default 80). It is applied
**per value**; the `/\ x = ` prefix is not counted and continuation lines are not indented under it.

- `mypp` parses the string; on any parse/format exception, or if the parse did not consume the whole
  string (`tree.last() < value.length()-1`), it returns the **original string unchanged**
  (tlc2/pprint/PrettyPrint.java:15-27).
- Parser limits (tlc2/pprint/Parse.java): a constant is a `"`-string scanned to the next `"` with no
  escape handling, an interval `d+..d+`, `-`digits, or a run of `Character.isLetterOrDigit`
  (parseConstant). So values containing an identifier with `_`, an escaped quote, or other unexpected
  characters are never wrapped.
- `Format.format(node, width, trailer, pad)`: if `node.length() <= width - trailer` emit the original
  text (tlc2/pprint/Format.java:93-94). Otherwise by node kind:
  - set: `"{ "` + elements + `" }"`, sequence `"<< "`..`" >>"`, pad 2 resp. 3 spaces, each element
    followed by `","` + newline + pad (:45-53, 144-193);
  - record `"[ "`..`" ]"` with `" |->"`, function `"( "`..`" )"` with `" :>"` and separator `" @@"`,
    pad 2, value pad 4 (:55-67). For each pair: if `arg + div + 1 + val + sep` fits in the column
    width, one line; else if `arg + div` fits, the value goes on the next line indented by pad+4;
    else the argument is itself formatted multi-line (:235-320);
  - `SUBSET`: `"SUBSET "` + child (:69-72, 121-124).

---

## 4. ModelChecker: init, next, counting, checks

### 4.1 Startup (T/ModelChecker.java modelCheckImpl, :134-330)

1. If liveness is checked and there are no checkers: error `TLC_LIVE_FORMULA_TAUTOLOGY` (:142-144).
2. `checkAssumptions()`; on failure return (no summary).
3. Print `TLC_COMPUTING_INIT`, then `doInit(false)`.
4. If `doInit` returns an error code: run post condition and **return immediately - no
   `printSummary`** (:157-166). If it throws: print `TLC_INITIAL_STATE` (`msg` + "While working on the
   initial state:" + state) or `GENERAL`, replay with `CallStackTool`, then `printSummary` (:167-222).
5. Print `TLC_INIT_GENERATED1` if generated == distinct, else `TLC_INIT_GENERATED2` (:225-234).
6. If there are no actions: success if the queue is empty, else `TLC_STATES_AND_NO_NEXT_ACTION` (:238-248).
7. `runTLC`; then liveness final check (preceded by a 4-parameter `TLC_PROGRESS_STATS`), post
   condition, `reportSuccess`; `printSummary` in `finally` (:251-330).

### 4.2 Initial states (`DoInitFunctor.addElement`, T/ModelChecker.java:1141-1260)

Per generated initial state, in generation order:

1. `numberOfInitialStates++` - **every** generated state, including duplicates and states excluded by
   CONSTRAINT.
2. `!isGoodState` => `TLC_INITIAL_STATE` with params `{"current state is not a legal state", state}`.
3. `inModel = isInModel(state)`; if in model: `seen = theFPSet.put(fp)`; if unseen: write to trace,
   **enqueue**, add to liveness.
4. `if (!seen || forceChecks)`: check invariants in order, then implied-inits. A state that violates a
   CONSTRAINT has `seen == false`, so **invariants are checked on it too**, although it is neither
   counted as distinct nor enqueued.
5. Violation => `TLC_INVARIANT_VIOLATED_INITIAL` ("Invariant %1% is violated by the initial
   state:\n%2%") with the state text inline (no "behavior up to this point", no numbered state);
   implied-init => `TLC_PROPERTY_VIOLATED_INITIAL`.

Because the state is enqueued before the invariant check, the violating initial state is on the queue.

### 4.3 Successors (`Worker.run` T/Worker.java:95-137, `Worker.addElement` :418-490)

For each dequeued state, `tool.getNextStates(this, curState)` iterates actions in `actions[]` order
(TI/Tool.java:912-917); each produced successor calls `addElement`:

1. `this.statesGenerated++` - before any check. Counts duplicates, self-loops, and states later
   rejected by constraints.
2. `!isGoodState(succ)` (`state.allAssigned()`, TI/Tool.java:2867-2868) => error 2109 (4.5) and stop.
3. `inModel = isInModel(succ) && isInActions(cur, succ)` (CONSTRAINTs first, then ACTION_CONSTRAINTs;
   each list in config order, short-circuit).
4. `unseen = true; if (inModel) unseen = !isSeenState(...)`. `isSeenState` puts the fingerprint in the
   FP set and, if new, writes the trace record (which also updates the depth, 4.6).
5. `if (unseen)` check invariants in order (config INVARIANTs first, then those derived from
   PROPERTYs, section 5). **A successor rejected by a constraint always has `unseen == true`, so its
   invariants are checked every time it is generated.**
6. Always check implied actions on `(cur, succ)`, even for seen states.
7. `if (inModel && unseen)` enqueue.

Distinct states = `theFPSet.size()` = in-model states only. Queue = FIFO of in-model unseen states.

### 4.4 Deadlock

`if (this.checkDeadlock && preNext == this.statesGenerated)` => `TLC_DEADLOCK_REACHED`
(T/Worker.java:125-130). It is decided on **generated** successors, i.e. *before* constraints: a state
whose only successors are constraint-rejected (or are itself) is not a deadlock. The check runs after
all successors were processed, so an invariant violation in a successor is reported first.
`checkDeadlock = !"-deadlock" && config CHECK_DEADLOCK` (tlc2/TLC.java:1408).

### 4.5 Error reporting

- `doNextSetErr(cur, succ, keep, ec, param)` prints `MP.printError(ec[, param])` then
  `trace.printTrace(cur, succ)` (T/ModelChecker.java:575-590).
- Not completely specified (:592-616): with exactly one action,
  `Successor state is not completely specified by the next-state action. The following variable%1% not
  defined: %2%.` with `%1%` = `" is"` or `"s are"` and names joined by `", "`; with several actions,
  `Successor state is not completely specified by action %1% of the next-state relation. The following
  variable%2% not defined: %3%.` (O/MP.java:611-620; template ends in `\n`). Unassigned variables are
  sorted by name (T/TLCStateMut.java:299).
- Evaluation failure in Next (`doNextFailed`, :628-685): `ec` = the `EvalException` code or
  `EC.GENERAL`; for GENERAL the text is built by `ECGeneralMsg` (section 8). Then the trace.
- Invariant evaluation failure: `TLC_INVARIANT_EVALUATION_FAILED` with `{name, message}`.
- `printTrace` (T/TLCTrace.java:349-440) prints `Error: The behavior up to this point is:` and then
  states numbered from 1: the prefix to `cur`, `cur`, and `succ` if non-null. States are re-generated
  from fingerprints; the action shown for a state is the **first action in `actions[]` order** whose
  successors of the predecessor contain it (TI/Tool.java:3785-3800, 3805-3833).
- With `-continue` the invariant error and trace are printed and checking goes on
  (T/Worker.java:556-565).

### 4.6 Summary lines (T/ModelChecker.java:895-931)

```java
MP.printMessage(EC.TLC_STATS, {getStatesGenerated(), theFPSet.size(), theStateQueue.size()});
MP.printMessage(EC.TLC_SEARCH_DEPTH, getStatesGenerated() == 0 ? 0 : trace.getLevelForReporting());
if (success && observations > 0) MP.printMessage(EC.TLC_STATE_GRAPH_OUTDEGREE, {min, round(mean), round(p95), max});
```

- `getStatesGenerated()` = initial states generated + sum of workers' `statesGenerated` (:1040-1047).
- "states left on queue" = `theStateQueue.size()` when the summary is printed: enqueued and not yet
  dequeued. A violating successor is never enqueued (the error is raised before step 7).
- Depth = `max(1, max over workers of maxLevel)` (T/ConcurrentTLCTrace.java:76-82), where
  `maxLevel = max(curState.getLevel() + 1, maxLevel)` is updated in `Worker.writeState`, i.e. whenever
  a **new in-model** successor is recorded (T/Worker.java:301-303). Initial states have level 1. A
  newly found state that violates an invariant is already recorded, so it counts.
- Outdegree sample per expanded state = number of *unseen* successors recorded for it
  (T/Worker.java:317, sampled in `run`).
- Success (`reportSuccess`, T/ModelChecker.java:962-973, T/AbstractChecker.java:206-235): optimistic
  probability `distinct * ((generated - distinct) / 2^64)`. If it is `< 1E-10` only the calculated line
  is printed (1 parameter); otherwise also `1 / anFpSet.checkFPs()` as "based on the actual
  fingerprints". Both formatted by `ProbabilityToString(val, 2)` and prefixed with `val = `. Zero
  prints `0.0`.

---

## 5. SpecProcessor: SPECIFICATION, PROPERTY, action splitting

Order in `processConfig` (TI/SpecProcessor.java:782-957): config INVARIANTs first
(`processConfigInvariants`, :1005-1047; an invariant of level >= 2 fails with
`TLC_INVARIANT_VIOLATED_LEVEL`), then SPECIFICATION or INIT/NEXT (both => `TLC_CONFIG_NOT_BOTH_SPEC_AND_INIT`),
then each PROPERTY in config order. Missing Init/Next => `TLC_CONFIG_MISSING_INIT` /
`TLC_CONFIG_MISSING_NEXT` (:882-892).

### 5.1 `processConfigSpec(pred, c, subs, stack)` (:1049-1396)

1. `SubstInNode` => recurse on body with the substitution pushed. `LetInNode` => recurse on body.
2. `OpApplNode` with **zero args**, after `lookup`:
   - `OpDefNode` (arity must be 0, else `TLC_CONFIG_OP_NO_ARGS`): if `getLevelBound(body) == 1` the body
     becomes an **init predicate** `Action(body, c, opDef, isInit=true)`; otherwise recurse into the body;
   - `null` => `TLC_CONFIG_OP_NOT_IN_SPEC`; boolean `FALSE` => `TLC_CONFIG_SPEC_IS_TRIVIAL` (TRUE is
     ignored); `LazyValue` => recurse on its expression; anything else => `TLC_CONFIG_OP_IS_EQUAL`.
3. `OpApplNode` with args whose operator is a non-recursive `OpDefNode` of matching arity and no
   pending substitutions => bind params (`getOpContext`) and recurse into the body.
4. `\EE` / `\AA` => `TLC_SPECIFICATION_FEATURES_TEMPORAL_QUANTIFIER`.
5. `/\` or conjunction list => recurse on each conjunct in order.
6. `[]`:
   - argument of level <= variable => `TLC_LIVE_CANNOT_HANDLE_FORMULA`;
   - argument is `[A]_v`: collect the variables in the subscript (tuples, definitions, LETs,
     substitutions are followed); warn `TLC_SUBSCRIPT_CONTAIN_NO_STATE_VAR` for each declared variable
     missing from it; set `nextPred = new Action(addSubsts(A, subs), c)` - an **unnamed** action
     (opDef null). A second such conjunct => `TLC_CANT_HANDLE_TOO_MANY_NEXT_STATE_RELS`;
   - anything else => a temporal (fairness) formula, named `pred.toString()`.
7. `OPCODE_nop` => recurse on the argument.
8. Fallback on `getLevelBound(pred)`: `<= 1` => init predicate (unnamed); `3` => temporal;
   `2` => `TLC_CANT_HANDLE_CONJUNCT`.

With INIT/NEXT in the config, `initPredVec` gets `Action(def.getBody(), Empty, def, true, false)` and
`nextPred = Action(def.getBody(), Empty, def)` (named) (:959-1003).

### 5.2 `processConfigProps(name, configName, pred, c, subs)` (:1398-1608)

1. Substitution / LET => recurse on the body.
2. Zero-arg non-variable operator: `OpDefNode` => recurse on its body with `name` = operator name;
   `null` / FALSE / other => same errors as 5.1; `LazyValue` => recurse.
3. Operator application with args of a non-recursive definition => expand and recurse.
4. `\A x \in S : P` (bounded forall): if the contexts can be enumerated, recurse on `P` once per
   context (empty => `TLC_LIVE_FORMULA_TAUTOLOGY`).
5. `/\` => recurse on each conjunct, each named `conj.toString()`.
6. `[]arg`:
   - `arg` is `[A]_v` => **implied action** (checked on every transition); name = operator name if the
     box argument has no args, else the inherited `name`;
   - `getLevelBound(arg) < 2` => **invariant**, appended after the config invariants; name = the
     argument's operator name if it is a zero-arg application, else the inherited `name`;
   - otherwise => **implied temporal** (liveness).
7. Fallback by level: `<= 1` => **implied init** (checked on initial states only); `3` => implied
   temporal; `2` => `TLC_CONFIG_PROPERTY_ACTION_LEVEL[_SQUARE_A_SUB_V|_ANGLE_A_SUB_V]`.

### 5.3 Splitting Next into actions (TI/Tool.java:225-430)

`getActions(pred, con, opDef, cm)` starting from `nextPred` (name = its opDef, possibly none):

- `LetInKind`, `LabelKind` => recurse on the body. `SubstInKind` with no substitutions => recurse; with
  substitutions => one leaf action for the whole node (:287-298).
- `OpApplKind` (`getActionsAppl`, :333-428):
  - user-defined operator (`opcode == 0`, lookup yields an `OpDefNode`): if **all arguments are
    constant level** (`args[i].getLevel() == 0`), evaluate them, bind the formals, and recurse into
    the body with `actionName = that opDef` (:347-362; any exception falls through). Otherwise one leaf
    `new Action(this, next, con, (OpDefNode) opNode)` - named after the operator, located at the
    **call site** (:366-370);
  - `\E` (bounded): enumerate contexts (normalized order, first variable fastest) and recurse on the
    body per context. An empty enumeration, or any exception, yields a single leaf action for the whole
    `\E` (:373-399);
  - `\/` and disjunction lists: recurse on each disjunct in order (:400-407);
  - everything else (`/\`, `IF`, `CASE`, `=`, ...): one leaf `Action(next, con, actionName)` (:408-414).
- Anything else => `"The next state relation is not a boolean expression.\n"`.

Naming consequences: the action name is the **innermost definition expanded on the way down**; the
location is that of the **leaf expression** (`pred.getLocation()`), e.g. the body of `Inc` (the text
after `==`), or one disjunct of `Next` - never the whole definition including `Inc ==`. For
`Next == A \/ B` the names are `A`, `B`; for `Next == (x'=1) \/ (x'=2)` both are `Next` with the
disjuncts' locations; for a `\E`-quantified action each binding is a separate action with the bound
values of the *definition's formal parameters* shown as `Name(v1,v2)` (\E-bound identifiers that are
not formal parameters are not shown).

Action ids: init predicates first, then actions (TI/Tool.java:237-241).

---

## 6. Tool: getInitStates / getNextStates / enabled

Conjunctions are flattened into an `ActionItemList` continuation: `kind > 0` conjunct, `-1` predicate,
`-2` UNCHANGED, `-3` CHANGED (`<A>_e`).

### 6.1 `getInitStates` (TI/Tool.java:473-895)

Node kinds: OpAppl => below; LET => body (LET definitions are *not* bound here); SubstIn => bind
substitutions lazily, body; Label => body; else `"The init state relation is not a boolean
expression.\n"`. The top-level init conjuncts are processed first-to-last (:436-452).

Continuation `getInitStates(acts, ps, ...)` (:527-572): empty list => emit `ps.copy()`; **if
`ps.allAssigned()`** the remaining items are evaluated as plain booleans (so a later `x = e` is a test,
never an assignment); else continue with the next item.

`getInitStatesAppl` (:574-895) opcodes:

- user operator: expand body with lazily bound args; a `LazyValue` with no cached value => recurse on
  its expression; other values must be boolean (`TLC_EXPECTED_EXPRESSION_IN_COMPUTING`,
  "initial states").
- `\/`, disjunction list: each disjunct in order with the same continuation.
- `/\`, conjunction list: push conjuncts 2..n, process the first.
- `\E`: body per context. `\A`: push the body for every further context, process the first; empty =>
  continue.
- `IF`: guard must be boolean. `CASE`: first true arm in order, `OTHER` last, none =>
  `"In computing initial states, TLC encountered a CASE with no conditions true.\n"`.
- function application: lazy function body is entered; otherwise apply and require boolean.
- `=`: `var = getVar(args[0])`. Not a variable => evaluate the whole equation. Variable unassigned =>
  **bind** `var := eval(rhs)`, continue, unbind. Variable already assigned => `lval.equals(rval)` test.
- `\in`: same detection; unassigned => for each element of `rval.elements()` (plain order) bind,
  continue, unbind; non-enumerable => `"In computing initial states, the right side of \\IN is not
  enumerable.\n"`. Assigned => `rval.member(lval)`.
- `\subseteq`: like `\in` over `SubsetValue(rhs)`.
- `=>`: false antecedent => continue; else process the consequent.
- default: evaluate as boolean (`"In computing initial states, TLC expected a boolean
  expression,\nbut instead found " + bval + ".\n"`).

### 6.2 `getNextStates` (TI/Tool.java:895-1545)

`s0` = current state, `s1` = partial successor. Continuation `getNextStates0` (:1001-1045): empty =>
`nss.addElement(s0, action, s1)` and return a copy; **if `TLCGlobals.warn && s1.allAssigned()`** =>
`getNextStatesAllAssigned` (:1047-1080), which evaluates remaining conjuncts as booleans,
UNCHANGED items via `processUnchanged`, CHANGED items via inequality. (So with `-nowarning` the
all-assigned shortcut is not taken.) Item kinds: conjunct/predicate => process; `-2` =>
`processUnchanged`; `-3` => continue iff `eval(e, s0) != eval(e, s1)`.

`getNextStatesAppl` opcodes:

- user operator: `OpDefNode` => body with `getOpContext(opDef, args, c, cachable=true)`; `LazyValue`
  without a usable cache => its expression in its own context; otherwise the value must be boolean
  (`TLC_EXPECTED_EXPRESSION_IN_COMPUTING`, "next states").
- `/\`: push conjuncts, process first. `\/`: each disjunct in order, threading the working state.
- `\E`: per context (normalized). `\A`: as in init.
- function application: as in init.
- `<A>_e`: push `e` as CHANGED, process `A`. `[A]_e`: process `A`, **then** `processUnchanged(e)`
  (both alternatives are produced).
- `IF`, `CASE`: as in init, messages say "In computing next states".
- `x' = e` (:1353-1376): `var = getPrimedVar(args[0], c, false)`.
  - null (left side is not a primed variable) => evaluate the equation as a boolean;
  - variable unassigned in `s1` => bind `rval`, continue, unbind;
  - **already assigned => `if (!lval.equals(rval)) return`** - i.e. it becomes a test, no error;
    equal => continue.
- `x' \in S` (:1422-1462): unassigned => bind each element of `S.elements()` (plain order);
  non-enumerable => `"In computing next states, the right side of \\IN is not enumerable.\n"`;
  assigned => membership test. `x' \subseteq S` analogous.
- `=>`: as in init. `UNCHANGED e` => `processUnchanged`.
- `\cdot` => `"The current version of TLC does not support action composition. ..."` unless the system
  property is set.
- default: evaluate as boolean with both states.

Detecting the assigned variable:

- `getPrimedVar` (TI/Spec.java:138-206): looks through substitutions, LET (zero-arity definitions bound
  as lazy values), labels; `e'` => `getVar(e)`; a zero-arity operator that resolves to a `LazyValue`
  (an **operator parameter**) or an `OpDefNode` is followed into its expression/body. So `Op(v) == v = 1`
  applied as `Op(x')`, and `xp == x'` used as `xp = 1`, are assignments.
- `getVar` (TI/SymbolNodeValueLookupProvider.java:29-84): same traversal; returns the declaration only
  for an actual `VARIABLE`.

`processUnchanged` (:1560-1680): expression that resolves to a variable => if unassigned in `s1`, bind
the `s0` value; if assigned and equal, continue; if assigned and different => only a **warning**
`TLC_UNCHANGED_VARIABLE_CHANGED` and the branch is dropped. Tuple `<<a, b>>` => each component as an
UNCHANGED item. Zero-arity operator => its body / lazy expression. Anything else => `verifyUnchanged`:
continue iff `eval(e, s0) == eval(e, s1)` (no assignment is synthesized).

Incomplete successor: reported by the caller (4.3 step 2 / 4.5), not by `Tool`.

### 6.3 `enabled` (TI/Tool.java:2950-3560)

Returns the first satisfying partial state or null (no enumeration of all). Same structure as
next-state with `EvalControl.Enabled`; differences:

- `\E`, `\/`: first success wins. `[A]_e`: `A`, else `enabledUnchanged(e)`.
- `x' = e`: unassigned => bind and continue; assigned => equality test. `x' \in S`: first element that
  leads to success.
- CHANGED item: `eval(e, s0)` vs `eval(e, s1)`; equal => null.
- Temporal operators inside ENABLED are errors: `TLC_ENABLED_WRONG_FORMULA` for `SF`, `WF`, `[]`, `<>`;
  `"In computing ENABLED, TLC encountered a temporal formula (a ~> b).\n"`; temporal quantifiers and
  unbounded quantifiers likewise.
- `enabledUnchanged`: variable unassigned => bind old value; assigned and different => warning + null.

### 6.4 LazyValue caching (V/LazyValue.java)

- Created for operator arguments (`getOpContext`/`getVal`, TI/SymbolNodeValueLookupProvider.java:120-147),
  LET definitions of arity 0 (TI/Tool.java:1848-1860) and INSTANCE substitutions.
- A lazy value is uncachable if constructed with `cachable == false` or `-Dtlc2.value.impl.LazyValue.off=true`
  (:139-149).
- `getCachedValue(tool, s0, s1, control)` returns the cached value only if: same tool id,
  `TLCState.isSubset(s0, cache.s0)` and `isSubset(s1, cache.s1)` are definitely true, and the control
  flags are equivalent ignoring `KeepLazy | Init | Const` (:164-176; T/TLCState.java:259-290;
  T/EvalControl.java:108-124). `isSubset(a, b)`: true if `b` is null/Empty or the same object;
  otherwise every variable assigned in `b` must have an equal value in `a`.
- `getValue` evaluates on a miss and stores `(value, toolId, s0.copy(), s1.copy(), control)` (:191-204).
- In `evalAppl`: `if (s1 == null) val = this.eval(lv.expr, lv.con, s0, TLCState.Null, control, ...)`
  (no cache), `else return lv.getValue(this, s0, s1, control)` (TI/Tool.java:1924-2031).

---

## 7. Liveness

### 7.1 Formula construction (L/Liveness.java)

`parseLiveness` (:604-638): `F = /\ fairness_i`, properties `P_j`:
no properties and no fairness => nothing; one property => `F /\ ~P`; several =>
`F /\ (~P_1 \/ ... \/ ~P_n)`.

`astToLive` (:76-600):

- constant-level => `LNBool`; state-level => `LNStateAST`; action-level => `LNAction` (:60-73).
- user operators are expanded (recursive ones only if temporal level); if the result is not temporal,
  the *original* expression is wrapped as a single state/action node (:132-158).
- `\E` => `LNDisj` over contexts (empty => FALSE); `\A` => `LNConj` (empty => TRUE); kept only if the
  result is temporal, else the whole quantifier is one node (:164-236).
- `/\`, `\/`, `~`, `=>` (`~a \/ b`): structural if temporal, else one node.
- `IF`: if the guard evaluates as a constant, pick the branch; else `(g /\ e1) \/ (~g /\ e2)`.
- `WF_e(A)` => `[]<>( ~ENABLED<A>_e \/ <A>_e )`:
  `new LNAll(new LNEven(new LNDisj(new LNNeg(LNStateEnabled), LNAction)))` (:506-514).
- `SF_e(A)` => `<>[]~ENABLED<A>_e \/ []<><A>_e` (:496-504).
- `a ~> b` => `[](~a \/ <>b)`; `[]a` => `LNAll`; `<>a` => `LNEven`; `<A>_e` => `LNAction` with
  subscript.
- anything else of temporal level => `TLC_LIVE_CANNOT_HANDLE_FORMULA`.

### 7.2 Normal form and decomposition (`processLiveness`, :640-742)

`lexpr.tagExpr(1); lexpr = lexpr.pushNeg(false).simplify().toDNF();` FALSE => no checking. Each DNF
disjunct's conjuncts are classified (`classifyExpr`, :764-790):

- `<>[]X` with X below temporal level => `EAAction`
- `[]<>X` with X state level => `AEState`; action level => `AEAction`
- anything else must contain no action (else `TLC_LIVE_WRONG_FORMULA_FORMAT`) and goes to the tableau
  formula `tfs`.

Disjuncts with an equal tableau formula share one `OrderOfSolution` (tableau graph `TBGraph` +
promises `tf.extractPromises()`); each disjunct becomes a `PossibleErrorModel(AEAction[], AEState[],
EAAction[])` indexing shared `checkState` / `checkAction` arrays. Message 2212
`Implied-temporal checking--satisfiability problem has %1% branches.` reports the number of
`OrderOfSolution`s.

### 7.3 Graph and SCC check

- A **stuttering self-loop is always added** for every expanded state:
  `liveNextStates.put(curStateFP, curState, tool)` before `liveCheck.addNextState`
  (T/Worker.java:169-173). Only in-model successors are in the set
  (`isSeenState`, T/Worker.java:522-545).
- `checkComponent` (L/LiveWorker.java:532-640): a single-node component is ignored unless it has a
  self-edge satisfying all EAAction checks (`isStuttering`, :771-786). For the component it requires:
  every `AEState` true at some node; every `AEAction` true on some edge that stays inside the component
  and satisfies the EAAction checks; every promise fulfilled by some node's tableau particle. If all
  hold => counterexample.

### 7.4 Counterexample printing (L/LiveWorker.java:824-955)

1. Prefix = `dg.getPath(state, tidx)` from an initial state to the component entry, consecutive
   duplicate fingerprints dropped; then a path inside the component (DFS/BFS postfix) back to the
   entry state.
2. `Error: Temporal property %1% was violated.` (or `Temporal properties a, b, and c were violated.`,
   O/MP.java:668-683; the names come from `findViolatedProperties`, which re-evaluates each property
   on the lasso), then `Error: The following behavior constitutes a counter-example:` (2264).
3. All states with `TLC_STATE_PRINT2`, numbered by their `stateNumber`.
4. If the last printed state *is* the cycle state: `State N: Stuttering` where `N` = cycle state's
   number + 1 (`printStutteringState(num)` prints `num + 1`, O/StatePrinter.java:130-133). Otherwise
   `Back to state N: <action location>` where N is the cycle state's number and the action is the one
   leading back to it (non-tool template `"Back to state %1%: %2%\n"`, O/MP.java:728-746).

### 7.5 Temporal properties under a VIEW

The behaviour graph is keyed by the fingerprint, which under a VIEW is that of the view's value, so
states with one view are one node (L/LiveCheck.java `addNextState`, L/TableauNodePtrTable.java). The
graph is built from what the search hands over: the state it expands (the first state found with
that fingerprint) and the set of its successors inside the model (`SetOfStates`, without repeated
states, **iterated in the order of its hash buckets**, which depends on `-fp`; the default index is
random). Consequently verdicts and counterexamples can differ from run to run with one worker. Run
on the models of `test/liveness` (Turns, Flips): some verdicts are the same for every `-fp`, others
are not (Flips S5 P3 under V: holds with most indexes, violated with 7 and 57).

- **Without a tableau** (`LiveChecker`): a node per fingerprint. A transition to a successor's
  fingerprint is added if that node has not been written yet (`ptr == -1`: also the node itself) or
  no transition to it exists; predicates and actions are evaluated on the expanded state and the
  real successor (`checkState`, `checkAction`).
- **With a tableau** (`TableauLiveChecker`): a node per (fingerprint, tableau node). Whether a tableau
  node goes with a successor is asked of the **real successor state** (`isConsistent`), and one
  transition is kept per target node. A target (fp, tableau node) that is new is recorded; if the
  state with `fp` has been expanded already (`isDone`), it is expanded at once by the recursive
  `addNextState(s1, fp1, tnode1)` **with the real successor `s1`**: first the stuttering step, then
  `s1`'s own successors (`tool.getNextStates`), with `s1`'s truth values. Otherwise it waits and is
  expanded with the state the search keeps for `fp`. Initial nodes exist for the kept initial states.
- The on-the-fly report of a safety-shaped property (exit 12) happens only in the recursive part,
  when `tnode1.isAccepting()` and the model has an empty possible-error model; the path is
  `TableauDiskGraph.getPath`, a breadth-first search from the initial nodes.
- A node whose state the search has not met when a recursive expansion steps to it is recorded all
  the same (`recordNode`), and is expanded with the kept state if the search meets it later.
- A printed state is recovered from its fingerprint by `Tool.getState(fp, previous state)`: the first
  successor of the previously printed state with that fingerprint. The graph may have a step there
  that this state does not take (the step of another state with its view); then `getState` throws
  `EvalException(TLC_FAILED_TO_RECOVER_NEXT)`, "Failed to recover the next state from its
  fingerprint." (the exception's text is made by `MP.getMessage(2117)`, so in `-tool` mode it is
  framed, `@!@!@STARTMSG 2117:0 @!@!@ ... @!@!@ENDMSG 2117 @!@!@`, inside the message 1000 that
  reports the exception):
  - in a liveness counterexample (L/LiveWorker.java `printTrace`) TLC ends with "TLC threw an
    unexpected exception ... tlc2.tool.EvalException", exit status 1 and no last lines: before it
    prints anything when a state of the prefix or of the cycle is missing, after the states when
    only the step back to the first state of the cycle is;
  - in the on-the-fly report (`printErrorTrace`) `printedLivenessErrorStack` is set already, so
    T/Worker.java `doNextCheckLiveness` drops the exception and the search goes on. Nothing of this
    kind is reported any more, `errorGraphNode` stays set (that checker never stops at an accepting
    node again; the node it stopped at keeps no transitions), and the checkers after it in
    `LiveCheck.addNextState` never see the state that was being expanded: in their graphs it is not
    done and its nodes have no transitions. Run: `test/liveness/Unkept` (Gone: Q2 alone and before
    P2 exit 0, where P2 alone fails).

So a behaviour through a state that the search did not keep can be absent from the graph, and a
property that hides nothing from the view is the only kind whose verdict is that of the specification.

### 7.6 `TLCGet("level")` in a temporal formula

`TLCGet("level")` is `s0.getLevel()` of the state object the evaluator holds (tlc2/module/TLCGetSet.java
:396), and one more than its predecessor's for a state made by a step. A state therefore has no level
of its own in the behaviour graph: the level is that of the object the graph is built from, and the
graph has one node per fingerprint. Read in the source and run on small models (rings and random
graphs of 4 to 6 states, `test/liveness/Levels`), one worker:

- `TLCGet` has `minLevel = 1` (`@Evaluation`, TLCGetSet.java:160), so `Spec.getLevelBound` gives an
  expression with it the level of a state predicate and L/Liveness.java `astToLive` (:115) does not
  evaluate `TLCGet("level") = 4` once as a constant: it is a predicate of the graph.
- The state the search expands has the level the search found it at (the first, breadth-first, so the
  least). `checkState` evaluates in it; `checkAction(s0, s1)` has `s1` one level on.
- The stuttering step is the expanded state itself, same level, added last to the set of successors
  (T/Worker.java `doNextCheckLiveness`, :172). `SetOfStates.put` keeps the first of two equal states,
  so when a step of the state leads to itself the set has that successor, one level on, and **no**
  step at the same level.
- The tableau's predicates are asked of the successor object (`isConsistent(s1)`): the state at the
  level of the step, not at the level it will be expanded at.
- The recursive `addNextState(s1, fp1, tnode1)` (7.5) expands a node with `s1`: `s1`'s level for the
  predicates, the stuttering step first and always (same level), then `tool.getNextStates(s1)`, one
  level on. So the same state is expanded at several levels, with different truth values.
- Inside `ENABLED` the level of the primed state is 1: `Tool.enabled` builds the successor from
  `TLCState.Empty`, which has no predecessor (`INVARIANT ENABLED (Next /\ TLCGet("level")' = 1)`
  holds, `... = TLCGet("level") + 1` is violated by the initial state). The unprimed level is that
  of the state.
- The guard of an `IF` over temporal formulas, when it is not a constant for `getLevelBound`, is
  evaluated on `TLCState.Empty` (Liveness.java:455): level 1. (`(TLCGet("level") = 1) => <>P` at the
  top is a state predicate of the initial states, level 1 too.)
- A counterexample is checked and printed from the path's states (`Liveness.findViolatedProperties`
  `evalOnLasso`), whose levels are their places in it. So the message can name no property where
  only one is checked and there is no VIEW: the states printed need not violate it at those levels
  (`Levels` Spec P10 and P28: "Temporal properties were violated." with each of 23 values of `-fp`;
  in 18 more of its 69 violated configurations without the VIEW with some values and not others).

So what such a property says is about TLC's graph, not about behaviours: on the ring of 4 states with
weak fairness `<>(TLCGet("level") = 4)` holds, and so do `<>(TLCGet("level") = 5)` (the tableau sees
the first state again one level after the fourth) and `[]<>(TLCGet("level") = 1)`, although no
behaviour is at level 1 twice.

With one worker and no VIEW the exit status and the counts did not depend on `-fp` in what was run
(88 cases of one random graph with a random index, 3 and 77; the 108 of `Levels` with 14 indexes);
the length of the counterexample did (with 23 values, of the 131 violated configurations of
`Levels` with and without its VIEW 46 have one counterexample and 57 one length; `Levels` Spec P6
has four states with 19 of them and three with 4). The order of the successors (7.5) decides which node is
expanded first at which level, so nothing rules a dependence out. Under a VIEW there is one:
`[](L = 2 => <>(L = 5))` on a 3-state graph with weak fairness and a hidden variable is violated
with `-fp` 77 and 100 and holds with 3, 17 and 40 (the 108 of `Levels` under its VIEW are the same
with 14 indexes). With `-workers 4` there is no single verdict: the level of a state is the one of
the worker that found it first. `(L = 2) ~> [](L # 5)` on a 5-state graph without fairness gave exit
status 13 in 2 of 5 runs and 0 in the others (0 in every run with one worker), and the counts of runs
that stop early (exit 12) vary. The other keys of `TLCGet` are no constants either (the same
`minLevel`): `<>(TLCGet("distinct") = 4)` holds on the ring, read while the graph is built.

Liveness is run by `liveCheck.finalCheck` at the end (T/ModelChecker.java:268-282) and periodically
from `doPeriodicWork` (T/ModelChecker.java:708-752): the main thread waits 3 s (T/AbstractChecker.java
runTLC), then calls it every `progressInterval` (60 s). With `-lncheck` other than `final`, `seqfinal`
or `off` (`TLCGlobals.doLiveness`; an unknown word is the default, `off` also skips the final check,
L/LiveCheck.java:238) it stops the workers and checks the partial graph when a graph has grown by more
than `livenessThreshold` = 10 % since the last check (`LiveCheck.doLiveCheck`, `check`, :176-226) and
`runtimeRatio`, the share of the run time spent in liveness checking, is below `livenessRatio` = 0.2
(`updateRuntimeRatio`). Nodes of unexpanded states are "undone" and skipped (L/LiveWorker.java
checkSccs). No progress line precedes a periodic check. Each run prints 2192
`Checking %3%temporal properties for the %1% state space with %2% total distinct states at (...)`
(`%1%` = `complete`/`current`, `%3%` = `""` or `"<n> branches of "`) and 2267
`Finished checking temporal properties in %1% at ...` (L/LiveCheck.java:261-262, 310, 340).

---

## 8. Messages (O/EC.java, O/MP.java)

### 8.1 Framing (O/MP.java getMessage, :343-432)

- Non-tool mode prefix by class: ERROR `"Error: "`, TLCBUG `"TLC Bug: "`, STATE `"State "`,
  WARNING `"Warning: "`, NONE nothing. Warnings get `"\n(Use the -nowarning option to disable this
  warning.)"` appended while the warning history is empty.
- Tool mode (`-tool`): `@!@!@STARTMSG <code>:<class> @!@!@` newline, body, newline,
  `@!@!@ENDMSG <code> @!@!@`. Class numbers: NONE 0, ERROR 1, TLCBUG 2, WARNING 3, STATE 4 (:167-171).
- Parameters are substituted for `%1%`, `%2%`, ... (`replaceString`, :1987-). Every message is emitted
  with `println`. Numbers in progress lines use `DecimalFormat("###,###.###")` (`MP.format`, :2036);
  the final 2199 line uses plain `String.valueOf`.
- Timestamps: `yyyy-MM-dd HH:mm:ss`; `-Dtlc2.output.MP.noTimestamps=true` prints `NOW` (:2026-2033).

### 8.2 Templates

| Code | Constant | Template |
|---|---|---|
| 2262 | TLC_VERSION | `TLC2 %1%` (`%1%` = `Version <N>` or `Version <N> (rev: <r>)`, tlc2/TLC.java:1676-1686) |
| 2187 | TLC_MODE_MC | `Running breadth-first search Model-Checking with fp %13% and seed %12% with %1% worker%2% on %3% cores with %10%MB heap and %11%MB offheap memory` + (` [pid: %14%]` if pid known) + ` (%4% %5% %6%, %7% %8% %9%, %15%, %16%).` (:1166-1178); parameter order in tlc2/TLC.java:1578-1595 |
| 2220 / 2219 | TLC_SANY_START / END | `Starting SANY...` / `SANY finished.` - **printed only in tool mode** (TI/SpecProcessor.java:414-444) |
| 2185 | TLC_STARTING | `Starting... (<now>)` |
| 2265 | TLC_INTEGER_TOO_BIG | `TLC can't handle a number this big.` + newline + the numeral as written (`\hFFFFFFFF`, `0002147483648`). For any numeral above 2^31 - 1 in any module read, used or not (so `-2147483648` cannot be written), but not in a proof, in USE / HIDE, in a theorem that is an ASSUME ... PROVE, or in the substitutions of an INSTANCE that brings no definition (processConstants does not go there); after `Starting...` and before the configuration's names are looked up; exit 255. The first one in the order of SpecProcessor.processConstants (:1950-2090): the modules in the order of their semantic processing, of each its definitions, inner modules, assumptions, theorems |
| 2244 | TLC_CANT_HANDLE_REAL_NUMBERS | `TLC can't handle real numbers.` + newline + the decimal as written; same place, exit 151. A number too big in the configuration file is a java.lang.NumberFormatException (`For input string: "3000000007"`) before any module is read, exit 255 |
| 2189 | TLC_COMPUTING_INIT | `Computing initial states...` |
| 2269 | TLC_COMPUTING_INIT_PROGRESS | `Computed %1% initial states...` (when the count is a power of two > 1) |
| 2190 | TLC_INIT_GENERATED1 | `Finished computing initial states: %1% distinct state%2% generated at <now>.` |
| 2191 | TLC_INIT_GENERATED2 | `Finished computing initial states: %1% state%2% generated, with %3% of them distinct at <now>.` |
| 2200 | TLC_PROGRESS_STATS | 4 params: `Progress(%1%) at <now>: %2% states generated, %3% distinct states found, %4% states left on queue.`; 6 params: `... %2% states generated (%5% s/min), %3% distinct states found (%6% ds/min), %4% states left on queue.` |
| 2107 | TLC_INVARIANT_VIOLATED_INITIAL | `Invariant %1% is violated by the initial state:\n%2%` |
| 2108 | TLC_PROPERTY_VIOLATED_INITIAL | `Property %1% is violated by the initial state:\n%2%` |
| 2110 | TLC_INVARIANT_VIOLATED_BEHAVIOR | `Invariant %1% is violated.` |
| 2112 | TLC_ACTION_PROPERTY_VIOLATED_BEHAVIOR | `Action property %1% is violated.` |
| 2111 | TLC_INVARIANT_EVALUATION_FAILED | `Evaluating invariant %1% failed.` (+ `\n%2%`) |
| 2121 | TLC_BEHAVIOR_UP_TO_THIS_POINT | `The behavior up to this point is:` (printed as an **error**) |
| 2217 | TLC_STATE_PRINT2 | `%1%: %2%\n%3%` (class STATE) |
| 2218 | TLC_STATE_PRINT3 | `%1%: Stuttering` (`"%1%:"` + `" Stuttering"`) |
| 2122 | TLC_BACK_TO_STATE | non-tool `Back to state %1%: %2%\n`; tool `%1%: Back to state: %2%\n` |
| 2114 | TLC_DEADLOCK_REACHED | `Deadlock reached.` |
| 2116 | TLC_TEMPORAL_PROPERTY_VIOLATED | `Temporal property %1% was violated.\n` / `Temporal properties ... were violated.\n` |
| 2264 | TLC_COUNTER_EXAMPLE | `The following behavior constitutes a counter-example:\n` |
| 2193 | TLC_SUCCESS | `Model checking completed. No error has been found.\n  Estimates of the probability that TLC did not check all reachable states\n  because two distinct states had the same fingerprint:\n  calculated (optimistic):  %1%` (+ `\n  based on the actual fingerprints:  %2%`) |
| 2199 | TLC_STATS | `%1% states generated, %2% distinct states found, %3% states left on queue.` |
| 2194 | TLC_SEARCH_DEPTH | `The depth of the complete state graph search is %1%.` |
| 2268 | TLC_STATE_GRAPH_OUTDEGREE | `The average outdegree of the complete state graph is %2% (minimum is %1%, the maximum %4% and the 95th percentile is %3%).` |
| 2186 | TLC_FINISHED | `Finished in %1% at (<now>)`; `%1%` = `<ms>ms` in tool mode, else `ss's'` / `mm'min' ss's'` / `HH'h' mm'min'` / `D'd' HH'h'` (tlc2/TLC.java:1458-1464, 1603-1621) |
| 2104 | TLC_ASSUMPTION_FALSE | `Assumption %1% is false.` |
| 2105 | TLC_ASSUMPTION_EVALUATION_ERROR | `Evaluating assumption %1% failed.\n%2%` |
| 2102 | TLC_INITIAL_STATE | `%1%\nWhile working on the initial state:\n%2%` |
| 2103 | TLC_NESTED_EXPRESSION | `The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n%1%` |
| 2109 | TLC_STATE_NOT_COMPLETELY_SPECIFIED_NEXT | see 4.5 |
| 2106 | TLC_STATE_NOT_COMPLETELY_SPECIFIED_INITIAL | `State is not completely specified by the initial predicate:\n%1%` (used by DFID only) |
| 2115 | TLC_STATES_AND_NO_NEXT_ACTION | `No next state actions defined to generate successor states from.` |
| 2118 | TLC_NO_STATES_SATISFYING_INIT | `There is no state satisfying the initial state predicate.` |
| 2132 | TLC_VALUE_ASSERT_FAILED | `The first argument of Assert evaluated to FALSE; the second argument was:\n%1%` |
| 2143 | TLC_UNCHANGED_VARIABLE_CHANGED | `The variable %1% was changed while it is specified as UNCHANGED at\n%2%` (warning) |
| 2147 | TLC_FINGERPRINT_EXCEPTION | `TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n%1%\nReason:\n%2%` |
| 2215 | TLC_EXPECTED_VALUE | `TLC expected a %1% value, but did not find one. %2%` |
| 2247 | TLC_EXPECTED_EXPRESSION_IN_COMPUTING | `In computing %1%, TLC expected a %2% expression,\nbut instead found %3%.\n%4%` |
| 2248 | ..._IN_COMPUTING2 | `In computing %1%, TLC expected a %2% expression,\nbut didn't find one.\n%3%` |
| 2212 | TLC_LIVE_IMPLIED | `Implied-temporal checking--satisfiability problem has %1% branches.` |
| 2253 | TLC_LIVE_FORMULA_TAUTOLOGY | `Temporal formula is a tautology (its negation is unsatisfiable).` |
| 2231 / 2232 | TLC_CONFIG_MISSING_INIT / NEXT | `The configuration file did not specify the initial state predicate.` / `... the next state predicate.` |
| 2229 | TLC_CONFIG_SPECIFIED_NOT_DEFINED | `The %1% %2% specified in the configuration file\nis not defined in the specification.` |
| 2222 | TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM | `The constant parameter %1% is not assigned a value by the configuration file.` |
| 2226 | TLC_CONFIG_ID_DOES_NOT_APPEAR_IN_SPEC | `In the configuration file, the identifier %1% does not appear in the specification.` |
| 3002 / 2171 | TLC_PARSING_FAILED / 2 | `Parsing or semantic analysis failed.` (+ `%1%`) |
| 5003-5007 | CFG_* | prefix `TLC found an error in the configuration file at line %1%\n` then e.g. `The keyword %2% was not followed by an identifier.` / `The keyword %2% appeared twice.`; 5007: `TLC found an error in the configuration file:\n%1%` |
| 1000 | GENERAL | concatenation of all parameters (:1549-1555) |

`EC.GENERAL` with a throwable is formatted by `ECGeneralMsg` (:1744-1780):

```
TLC threw an unexpected exception.
This was probably caused by an error in the spec or model.
See the User Output or TLC Console for clues to what happened.      (or: The error occurred when TLC was <cause>.)
The exception was a java.lang.RuntimeException                      (TLCRuntimeException is disguised as RuntimeException)
: <throwable message>
```

(the class-name line ends with `\n`, then `": " + message`). This is how the "Attempted to ..." value
errors from sections 1-2 reach the user when raised while computing successors
(`doNextFailed` with `ec == GENERAL`).

Call-stack text for 2103 (T/CallStack.java:55-90): one line per frame
`<i>. Line <bl>, column <bc> to line <el>, column <ec> in <module>` + `\n`, consecutive identical nodes
skipped; empty => `    The error call stack is empty.\n`.

### 8.3 Exit codes (O/EC.java:376-497)

`System.exit(EC.ExitStatus.errorConstantToExitStatus(errorCode))` (tlc2/TLC.java:384).

| Exit | Meaning | Error constants |
|---|---|---|
| 0 | SUCCESS | NO_ERROR |
| 10 | VIOLATION_ASSUMPTION | 2104, 2105, 2404, 2405, 2780 |
| 11 | VIOLATION_DEADLOCK | 2114 |
| 12 | VIOLATION_SAFETY | 2107, 2110 |
| 13 | VIOLATION_LIVENESS | 2112, 2113, 2116, 2108 |
| 14 | VIOLATION_ASSERT | 2132 |
| 75 | FAILURE_SPEC_EVAL | 2109, 2115, 2103, 2147 |
| 76 | FAILURE_SAFETY_EVAL | 2111, 2146 |
| 77 | FAILURE_LIVENESS_EVAL | 2253 |
| 150 | ERROR_SPEC_PARSE | 2171, 3002 |
| 151 | ERROR_CONFIG_PARSE | all `TLC_CONFIG_*` listed at :450-485, 2238-2245, `CFG_*` 5001-5007 |
| 152 / 153 | ERROR_STATESPACE_TOO_LARGE / ERROR_SYSTEM | declared; not returned by the switch |
| 255 | ERROR | everything else (e.g. `GENERAL` 1000) |
| 1 | bad command line / environment | tlc2/TLC.java:328, 332 |

---

## 9. Command-line flags (tlc2/TLC.java handleParameters, :466-1170)

| Flag | Args | Meaning |
|---|---|---|
| `-simulate` | optional 1: comma list of `num=N`, `file=F`, `stats=basic|full`, `sched=rl|rlaction` | simulation mode; `file=` requires `num=` |
| `-generate` | same optional arg | simulation with the probabilistic next-state evaluator |
| `-modelcheck` | 0 | model checking (default) |
| `-difftrace` | 0 | print only changed variables in traces |
| `-deadlock` | 0 | **do not** check for deadlock |
| `-cleanup` | 0 | clean up the states directory |
| `-nowarning` | 0 | `TLCGlobals.warn = false` (also disables the all-assigned shortcut, 6.2) |
| `-suppressMessages` | 1 (comma list of codes) | suppress those message codes |
| `-messagesAsErrors` | 1 (comma list of codes) | turn those messages into errors |
| `-gzip` | 0 | gzip value streams |
| `-terse` | 0 | `TLCGlobals.expand = false` (no expansion of lazy sets when printing) |
| `-continue` | 0 | keep going after an invariant violation |
| `-view` | 0 | apply VIEW when printing states |
| `-debug` | 0 | debug output / stack traces |
| `-inv` | 1 (expression) | add a runtime invariant given as an expression |
| `-invlevel` | 1 (int) | add invariant `TLCGet("level") < n` |
| `-debugger` | optional 1 (`port=N`, `nosuspend`, `nohalt`) | start the debugger (default port 4712) |
| `-tool` | 0 | tool mode (message framing, 8.1) |
| `-generateSpecTE` | optional `nomonolith` | generate a trace-exploration spec on error |
| `-noGenerateSpecTE` / `-noTE` | 0 | do not generate it |
| `-noGenerateSpecTEBin` / `-noTEBin` | 0 | do not generate the binary trace |
| `-teSpecOutDir` | 1 (path) | output directory for the TE spec |
| `-help` / `-h` | 0 | usage |
| `-lncheck` | 1 (strategy, lower-cased, e.g. `final`) | when to check liveness |
| `-config` | 1 (file) | config file (default `<spec>.cfg`) |
| `-dump` | 1 or 2: `[dot[,colorize,actionlabels,snapshot,constrained,stuttering,strict]] file`, or `class,<name>` | dump states; suffix `.dump` / `.dot` appended if missing |
| `-loadTrace` | 2 (format, file) | load a trace as a constraint |
| `-dumpTrace` | 2 (format, file) | dump counterexamples |
| `-postCondition` | 1 (`Module!Op`) | evaluate after exploration |
| `-coverage` | 1 (minutes) | coverage interval |
| `-checkpoint` | 1 (minutes) | checkpoint interval |
| `-depth` | 1 (int) | simulation trace length |
| `-seed` | 1 (long) | random seed |
| `-aril` | 1 (long) | seed adjustment |
| `-maxSetSize` | 1 (int) | `TLCGlobals.setBound` (default 1000000) |
| `-recover` | 1 (dir) | recover from checkpoint |
| `-metadir` | 1 (dir) | metadata directory |
| `-userFile` | 1 (file) | log user output (Print) to file |
| `-workers` | 1 (int or `auto`) | worker threads (>= 1) |
| `-dfid` | 1 (int) | depth-first iterative deepening |
| `-fp` | 1 (int) | fingerprint polynomial index |
| `-fpmem` | 1 (int or fraction) | fingerprint set memory |
| `-fpbits` | 1 (0..30) | MultiFPSet prefix bits |
| other `-x` | - | `Error: unrecognized option: -x` |
| non-flag | - | the spec; trailing `.tla` stripped; a second one => `Error: more than one input files: ...` |

---

## 10. Config file (TI/ModelConfig.java)

- Tokenized with the TLA+ lexer (`new TLAplusParserTokenManager(scs, 2)`, :195), so TLA+ comments
  (`\*`, `(* *)`) and whitespace are skipped by the lexer; a newline is appended to the file.
- Keywords (:60-89): `CONSTANT`, `CONSTANTS`, `CONSTRAINT`, `CONSTRAINTS`, `ACTION_CONSTRAINT`,
  `ACTION_CONSTRAINTS`, `INVARIANT`, `INVARIANTS`, `INIT`, `NEXT`, `VIEW`, `SYMMETRY`,
  `SPECIFICATION`, `PROPERTY`, `PROPERTIES`, `ALIAS`, `POSTCONDITION`, `POSTCONDITIONS`, `_PERIODIC`,
  `_RL_REWARD`, `_POSSIBLE`, `CHECK_DEADLOCK`.
- Single-valued (`INIT`, `NEXT`, `SPECIFICATION`, `VIEW`, `SYMMETRY`, `ALIAS`, ...): exactly one
  following token; EOF => `CFG_MISSING_ID`; given twice => `CFG_TWICE_KEYWORD`.
- List-valued (`INVARIANT(S)`, `PROPERTY/PROPERTIES`, `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)`,
  `_POSSIBLE`): tokens are collected until the next token that is itself a keyword; the singular and
  plural forms share one list; lists accumulate across repeated sections.
- `CHECK_DEADLOCK TRUE|FALSE`; anything else => `CFG_EXPECTED_SYMBOL` "TRUE or FALSE" (:493-512).
- A token that is not a keyword at top level => `CFG_EXPECTED_SYMBOL` "a keyword" (:513-517).
- `CONSTANT(S)` entries (:320-450), repeated until a keyword:
  - `lhs` may be `A!B!C` (tokens joined with `!`);
  - `lhs <- rhs` : operator/definition override (`overrides`);
  - `lhs <- [Mod] rhs` : override scoped to module `Mod` (`modOverrides`);
  - `lhs = value` : constant assignment; `lhs(v1, v2) = value` records argument values;
  - `lhs = [Mod] value` : assignment scoped to module `Mod` (`modConstants`);
  - otherwise `CFG_EXPECTED_SYMBOL` "= or <-".
- `parseValue` (:531-581): number literal => `IntValue` (`Integer.parseInt`; there is no negative
  literal); string literal => `StringValue` of the contents, a backslash is rejected (`CFG_LEXICAL_ERROR`
  "escape sequences are not supported in strings at line N"); `TRUE` / `FALSE`; `{ v, ... }` =>
  unnormalized `SetEnumValue` (nesting allowed); **any other token => `ModelValue.make(image)`**.
  So `c = c` and `S = {a, b}` create model values, and a model value is typed purely by its spelling
  (`x_1` has type `x`, section 1.3).
- `ModelValue.init()` resets the model-value table when the config object is created (:118).

---

## 11. `-dump dot` (tlc2/util/DotStateWriter.java)

TLC always uses the 7-argument constructor with prefix `"strict "` (tlc2/TLC.java:1295;
DotStateWriter.java:108-111). Options are substring matches on the lower-cased `dot...` argument
(tlc2/TLC.java:720-731).

Header (:115-137):

```
strict digraph DiskGraph {
node [shape=box,style=rounded]
edge [colorscheme="paired12"]        <- only with colorize
nodesep=0.35;
subgraph cluster_graph {
color="white";
```

Initial state (`writeState(state)`, :165-183):
`<fp> [label="<state>",style = filled]` newline.

Transition (:224-296), skipped entirely for the stuttering edge unless `stuttering` was requested, and
(with `strict`) skipped if `cfp ^ sfp` was already written:

```
<cfp> -> <sfp>[ label...];
<sfp> [label="<state>",tooltip="<state>"];      <- only if the successor is not flagged IsSeen
```

- Edge attributes are written only when an action is passed:
  `" [label=\"%s%s\",color=\"%s\",fontcolor=\"%s\"]"` with label = `action.getInvocationSignature()`
  (name + `(v1,v2)`), escaped, if `actionlabels`, else empty; plus `"\n" + pred` when a violated
  constraint is reported; color = `black`, or with `colorize` a number assigned per action **name** in
  first-use order starting at 2 (`colorGen` starts at 1 and is pre-incremented, :65, :309-323;
  label format :337-346).
- Stuttering edge: `<cfp> -> <sfp> [style="dashed",color="lightgray"];` (:250).
- Successor outside the model (only written with `constrained`): node suffix
  `",style = filled, fillcolor=lightyellow]` instead of `"]` (:277-282).
- Node id = `Long.toString(state.fingerPrint())` (signed decimal).
- Label escaping (`states2dot`, :394-403):
  `state.toString().replace("\\", "\\\\").replace("\"", "\\\"").trim().replace("\n", "\\n")` - the state
  text of section 3.2 with backslashes doubled, quotes escaped, the trailing newline trimmed and inner
  newlines turned into the two characters `\n`. With `-difftrace` the label is the diff against the
  predecessor; the tooltip is always the full state.
- Ranks: `rankToNodes[state.getLevel()].add(state.fingerPrint())` is called for the initial states and
  for the **source** state of every written edge (:173, :186-188, :287). At `close()` (:409-428) one line per
  level: `{rank = same; <fp>;<fp>;}` (HashMap/HashSet iteration order), then `}` closing the cluster,
  then with `colorize` and more than one action the legend
  `subgraph cluster_legend {graph[style=bold];label = "Next State Actions" style="solid"` newline
  `node [ labeljust="l",colorscheme="paired12",style=filled,shape=record ]` newline, one
  `<name with ! replaced by :> [label="<name>",fillcolor=<n>]` per action, `}`; finally `}`.
- `snapshot`: after every write, the file is copied to `<name>_snapshot.dot` and the same closing
  rank/legend lines are appended to the copy (:431-455).

Plain `-dump file` (tlc2/util/StateWriter.java:20-60): for every initial state and every unseen
successor, `State <n>:` newline, the state text, newline; `n` starts at 1.

## 12. Labels and subexpression selectors (tla2sany/semantic/Generator.java `selectorToNode`, :622-2082)

SANY resolves these, so TLC never sees them.

- A general identifier is a list of parts separated by `!`. The name is extended part by part (`A`, `A!B`, ...)
  until it is a symbol (:777); the name of an instance is one, and resolution goes on from it.
- After an operator or a label, a name is a label of it (`getLabel`, :1064): the labels of an operator are those
  in its body that are not inside another label or inside a LET definition. The label's parameters are added to
  the parameters of the result, its arguments to the arguments (:1089-1113).
- After `!:` or an operand selector, a name is a definition of the LET expression that was reached; labels in
  front of the LET are skipped (:1549-1562). `!:` is legal only after a name, and either before a name or at the
  very end after an operator name (:1130-1139).
- Operand selectors (`ArgNum`, :589-620): `!n` is operand n, `!<<` the first operand, `!>>` the second of exactly
  two. Labels are transparent to them (:1530-1533). The operands are: of a LET, its body (:1148-1160); of an
  application, its arguments; of a record constructor or set of records, the field values; of `r.f`, `r` and the
  string `"f"`; of `f[a, b]`, `f` and `<<a, b>>`; of CASE, `!i!j` with j = 1 the guard and 2 the result
  (:1205-1248); of EXCEPT only `!1` (the rest is refused because of `@`, :1250-1294); of `[A]_v` and `<<A>>_v`,
  `A` and `v`; of `WF_v(A)`, `v` and `A`; of a junction list, its items (a list with one item has one operand);
  `a /\ b /\ c` is `(a /\ b) /\ c`.
- A construct that binds identifiers (quantifiers, CHOOSE, set and function constructors, LAMBDA): `!(a, b)`
  goes to the body with the identifiers bound to the arguments, `!@` does the same without arguments (the result
  is an operator), and `!n` is the n-th bound set (:1320-1387, LAMBDA :1469-1509).
- The result is `LAMBDA params : subexpression` applied to all the arguments in order (:2006-2080), or that
  operator itself where an operator argument is expected (:2033), in which case no part may have arguments (:708).
- A label must list exactly the identifiers bound between it and the enclosing operator or label
  (`Label lab must contain formal parameter` :7084, `Illegal parameter` :6911), and label names are unique among
  the labels of one operator (`Duplicate label` :6942).
- everystate (`modules.rs`, `sub_def`) reports an error for: a selector on an operator defined in a LET or in a
  standard module, the left operand of an infix `/\` or `\/` chain of three or more (kept as one node), the
  tuple of `f[a, b]`, the body of a recursive function definition, a label of an ASSUME/PROVE theorem (such a
  theorem is not a definition here), and an operand of a reference that is itself a
  selector without arguments.

## 13. `TLCExt!Trace`, `CounterExample` and the postconditions

Read from the code and then run (TLC of 6 November 2026); the `test/cli.test.ts` and `test/regress` cases of
issue 60 hold TLC's output.

- `Trace` (`tlc2/module/TLCExt.java:211-280`) evaluates in the state `s0` it is given, which under a prime is
  the successor. A state with an unassigned variable is the error "In evaluating TLCExt!Trace, the state is not
  completely specified yet (variables x, y undefined)." (names sorted as text): a postcondition, an assumption,
  the initial predicate before its last assignment. An initial state gives that state alone. A state that the
  search has stored (the state being expanded; a new state by the time its invariants are checked) gives the
  stored path to it, `getTraceInfo`, and the state. A state not stored yet (in a constraint or an action
  constraint, under a prime; a successor outside the model or seen before) gives the path to the worker's
  current state, that state and `s0`.
- That current state is a thread-local which `getTraceInfo` moves to an ancestor while it rebuilds a path, and the
  branch for a stored state does not put it back. So after `Trace` on a state three or more deep, `Trace` on a
  state that is not stored lacks states (seen: `Trace'` on a step to a known state in `[][A]_v`; `Trace` in a
  CONSTRAINT next to an invariant that reads `Trace`; `Trace` and then `Trace'` in the next-state relation).
  Rebuilding a path also takes the steps again, with the effects of the actions (a `Print` is printed again).
- In an ALIAS `Trace` is bound to the behaviour that is printed, up to and including the state (`T/TLCTrace.java`
  `printTrace`, `subList(0, j)` with `j = idx + 1`). For a lasso (`L/LiveWorker.java:877-881`) the states before
  the one where the cycle starts get `subList(0, j)` with `j = i`, one state less. On a temporal counterexample
  found during the search (`L/LiveCheck.java:795-860`) `Trace` is not bound and fails from the second state on
  ("Index 32767 out of bounds for length 1"); `Trace'` in an ALIAS cannot be evaluated.
- In simulation `Trace` is the behaviour simulated so far, each record with a field `_action`.
- Postconditions (`TI/Tool.java:3667-3700`, `checkPostConditionWithContext`): in order, the first that is not
  true is reported (2404 false, 2405 failed, 2780 a `_POSSIBLE` never witnessed) and ends the loop. After a run
  without a violation the code is the exit status (`T/ModelChecker.java:293`). After a violation the callers drop
  it: `T/Worker.java:612-676` (`doPostCondition`, after `doNextSetErr` has printed the trace: an invariant, an
  action property, a deadlock), `T/ModelChecker.java:160-167` (a violation in an initial state),
  `L/LiveWorker.java:1018` (a lasso, after "Back to state" or the stuttering line), `L/LiveCheck.java:857` (a
  temporal counterexample during the search), `T/Simulator.java:344` (after the statistics). A deadlock in the
  state that completes a temporal counterexample runs them twice. An evaluation that fails in the specification
  (2111, an assertion, an error in Init, an assumption) runs none.
- A postcondition whose definition is constant level was evaluated at startup and replaced by its value
  (`TI/SpecProcessor.java:344-372`), so `Spec.getPostConditionSpecs` (`TI/Spec.java:308-333`) fails with "The
  post condition Post cannot be a constant.": exit status 255 after a run without a violation; after a violation
  the worker's handler swallows it and no postcondition is evaluated.
- `CounterExample` (`V/CounterExample.java`): `[state |-> {<<i, state>>}, action |-> {<<<<i, s>>, action, <<j, t>>>>}]`,
  `i` from 1. An action is `[name, location |-> [beginLine, beginColumn, endLine, endColumn, module]]`, with
  `context` (a record of the parameters) and `parameters` (their names) when it has parameters
  (`V/RecordValue.java:172-196`). A lasso has the step from the last state back, by the action printed as
  "Back to state"; stuttering a step from the last state to itself by the action that led to that state, which for
  an initial state is `[name |-> "UnnamedAction", location |-> [0, 0, 0, 0, "--TLA+ BUILTINS--"]]`. The states
  are what the ALIAS makes of them in `Worker.doPostCondition`, `LiveCheck` and the simulator; plain in a lasso
  and for an initial state. Where no violation is bound (anywhere but these calls) it is the empty graph.
  The fields print in the order `state`, `action` because `_TLCTrace.tla`, which TLC always loads, names
  `state` first (with `-tool` it is the other way round).

## 14. `-generate` (`TI/Tool.java` `PROBABILISTIC`)

Read from the code and then run (TLC of 6 November 2026); `test/simulate.test.ts` holds TLC's counts and output.

- `-generate` takes the arguments of `-simulate` and sets the property `tlc2.tool.impl.Tool.probabilistic`
  (`tlc2/TLC.java:467-471`); the run is a simulation in every other respect (banner, statistics, `-depth`, `-seed`,
  `-aril`, exit status). `TLCGet("config").mode` is `"generate"` (`T/Simulator.java:982`).
- The simulation worker is the functor that receives the successors (`T/SimulationWorker.java:554-623`,
  `addElement`): every successor made is counted and checked (complete, invariants, action properties) and is
  kept if it is inside the constraints. `hasStates` (`:625`) is true once one is kept.
- With the property set, `getNextStates` goes through the choices of an action in a random order and returns as
  soon as `hasStates`: the disjuncts from a random one on by a stride that is a random prime
  (`TI/Tool.java:1201-1213`; a chain of infix `\/` is nested binary applications, so `a \/ b \/ c` chooses
  between `a \/ b` and `c` first), the contexts of `\E` with each bound set in a random order, the first variable
  changing fastest (`:1224-1234`, `TI/ContextEnumerator.java`), the elements of `x' \in S` (`:1442-1453`) and
  the subsets of `x' \subseteq S` (`:1394-1404`). After a random pass over the set of `x' \in S` or
  `x' \subseteq S` that kept nothing, control falls into the ordinary loop and the set is gone through a second
  time, in order (`:1455-1461`, `:1406-1412`); the successors are counted and checked again. `CASE` throws
  `UnsupportedOperationException` (`:1324-1328`); it is reached only while some variable is unassigned, because
  a conjunct that comes when all are assigned is evaluated as a predicate (`:1006-1017`). `ENABLED` is another
  code path and is not affected.
- The random order of a set (`V/EnumerableValue.java:127-208`, `SubsetEnumerator`): indices
  `x := (a * x + c) % m`, values `>= n` skipped, from a random `x < n`; `m` is the smallest number `>= max(n, 9)`
  that is neither a multiple of 4 nor square-free, `a` the product of the prime factors of `m` plus 1
  (`:225-248`), `c` a random one of `tlc2/util/RandomGenerator.java`'s primes, which are the 1341 primes from
  1277011 to 1295953. The orders it gives are few (for `n = 5`: six cyclic orders), so what follows an element
  is not uniform: of five, index 2 or 4 follows index 0 two times in three.
- The actions are tried as in `-simulate`: from a random one on by a random prime stride, until one has kept a
  successor (`T/SimulationWorker.java:677-691`); "Deadlock reached" when none has (`:692-697`).
