---
"everystate": patch
---

`-generate` no longer builds a set of functions `[D -> R]`, a set of records, a Cartesian product or a `SUBSET` to draw one element of it in `x' \in S`, `x' \subseteq S` and `\E v \in S`: it makes the element at the chosen index, as TLC does for the first three. Thirty steps over the 16.7 million functions of `[1..8 -> 1..8]` took 52 s and now take 0.01 s (TLC: 0.5 s), and sets of 50 million to 2^31 - 1 elements, an error before, now work as in TLC, also when no element gives a successor and the set is gone through a second time. The elements drawn for a given `-seed` are the same as before.
