---
"everystate": patch
---

Temporal properties under a `VIEW` that hides a variable a property or a fairness condition speaks of now get TLC's verdict, state counts and exit status: the check runs on the graph TLC builds from the one state kept for each value of the view. Properties TLC accepts are no longer reported violated, safety-shaped properties stop with exit 12 where TLC does, and where TLC cannot print its counterexample ("Failed to recover the next state from its fingerprint") the run ends as TLC's does. TLC's own result depends on `-fp` for some such models, and a few results still differ where the counterexample chosen is not TLC's. A liveness check under a VIEW costs 6% to 20% more instructions on the test model (13% when the states are kept); checks without a VIEW cost the same.
