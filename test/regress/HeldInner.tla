---- MODULE HeldInner ----
\* Instantiated by Held, HeldBare and HeldSame.
EXTENDS Naturals
CONSTANT K
VARIABLE v
Set(a, b) == v = a /\ v' = b
Two == \/ Set(K, K + 1)
       \/ Set(K + 1, K + 2)
Ex == \E i \in {K} : Set(i, i + 1)
One == /\ Set(K, K + 1)
Spec == v = K /\ [][Two]_v
====
