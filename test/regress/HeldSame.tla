---- MODULE HeldSame ----
\* As Held, for instances without WITH: the constant and the variable are substituted by those of the
\* same names here.
EXTENDS Naturals
VARIABLE v
K == 0
INSTANCE HeldInner
Q == INSTANCE HeldInner
Init == v = 0
Next == Two \/ Q!Set(2, 3) \/ (v = 3 /\ Q!Set(3, 4))
Inv == v < 4
====
