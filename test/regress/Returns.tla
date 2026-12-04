---- MODULE Returns ----
\* A set that grows for three steps, is emptied and grows again through the same sets, three times
\* over: the value of a variable that no state of the next levels has, and that then comes back. A
\* worker of the parallel search lets go of a value it has not met for a level, and must have it
\* again when a state with it arrives, when a step builds it and when a memo names it.
EXTENDS Naturals, FiniteSets
VARIABLES seen, round, last
vars == <<seen, round, last>>
Init == seen = {} /\ round = 0 /\ last = 0
Add(i) == /\ Cardinality(seen) < 3
          /\ \A m \in seen : m.id # i
          /\ seen' = seen \cup {[id |-> i, from |-> "a"]}
          /\ last' = i
          /\ round' = round
Clear == /\ Cardinality(seen) = 3
         /\ round < 3
         /\ seen' = {}
         /\ round' = round + 1
         /\ last' = 0
Next == (\E i \in 1..4 : Add(i)) \/ Clear
Spec == Init /\ [][Next]_vars
Inv == Cardinality(seen) <= 3 /\ (last = 0 \/ \E m \in seen : m.id = last)
Grows == [][seen' = {} \/ (seen \subseteq seen' /\ Cardinality(seen') = Cardinality(seen) + 1)]_vars
Twice == [][seen' # {} \/ round < 2]_vars
====
