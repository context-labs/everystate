---- MODULE Held ----
\* Actions inside an instance with substitutions: TLC does not take the operator of the instance apart.
\* Every step by it is named after the operator, with the parameters of the instance before its own,
\* and located at the INSTANCE statement (test/cli.test.ts has the names of TLC's trace).
EXTENDS Naturals
VARIABLE x
I0 == INSTANCE HeldInner WITH K <- 0, v <- x
J(k) == INSTANCE HeldInner WITH K <- k,
                                v <- x
I8 == INSTANCE HeldInner WITH K <- 8, v <- x
Z == INSTANCE HeldMid WITH w <- x
Init == x = 0
Wrapped == I0!Set(12, 13)
Next == \/ I0!Two
        \/ J(2)!Set(2, 3)
        \/ x = 3 /\ J(3)!Set(3, 4)
        \/ \E n \in {4} : J(n)!Ex
        \/ \E n \in {5} : x = n /\ I0!Set(n, 6)
        \/ /\ J(6)!One
        \/ J(7)!One
        \/ I8!Ex
        \/ Z!MStep
        \/ Z!M!Set(10, 11)
        \/ Z!Local
        \/ Wrapped
        \/ LET s == 13 IN I0!Set(s, 14)
Through == I0!Spec
Inv == x < 14
====
