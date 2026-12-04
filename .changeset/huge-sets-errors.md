---
"everystate": patch
---

A set with 2^31 elements or more, which TLC cannot count, now ends the run with TLC's error instead of exhausting memory or failing with a text of our own. Under `-generate`, `x' \in SUBSET (1..31)`, `x' \subseteq [1..5 -> 1..3]` and the like used to try to make every subset; they now print TLC's "Overflow when computing the number of elements in: ..." and exit with 255, as TLC does. In exhaustive checking and simulation, such intervals, products and sets of functions, records and subsets fail with TLC's message, exception class and exit status, also inside `Cardinality` and `RandomElement`, and `RandomElement` of an interval no longer builds the interval. Models that worked are unchanged. CONFORMANCE.md lists what still differs, among it: a set of 1 to 50 million functions, records or tuples is still built where TLC refuses more than a million, and may run out of memory.
