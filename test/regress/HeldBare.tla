---- MODULE HeldBare ----
\* As Held, for an INSTANCE statement without a name.
EXTENDS Naturals
VARIABLE x
INSTANCE HeldInner WITH K <- 0, v <- x
Init == x = 0
Next == Two \/ Set(2, 3) \/ (x = 3 /\ Set(3, 4)) \/ \E n \in {4} : Set(n, 5)
Inv == x < 5
====
