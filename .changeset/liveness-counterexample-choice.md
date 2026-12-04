---
"everystate": patch
---

The counterexample of a violated temporal property is now chosen the way TLC chooses it: the same strongly connected component, the same path to it and the same cycle, so the same states, the same length and the same closing "Back to state" or "Stuttering" line wherever TLC prints the same behaviour whatever `-fp` is (a specification without fairness, for one, now stutters in its initial state as in TLC instead of going round a cycle). Where TLC's own choice depends on `-fp` (the order of a hash table of fingerprints), everystate prints one built by the same rules, which is often but not always one that TLC prints for some `-fp`. Verdicts, state counts and exit statuses are unchanged. A run that finds no violation does no extra work; one that finds a violation searches the graph once more: on 20,000-state models with trivial steps that is from 19 % fewer instructions (TLC's behaviour is often shorter to print) to 1.8 % more.
