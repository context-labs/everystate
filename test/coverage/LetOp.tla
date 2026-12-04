---- MODULE LetOp ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Op(i, j) == \/ x < 3 /\ x' = x + i /\ y' = j
            \/ x = 3 /\ x' = 0 /\ y' = j
A == LET L(i) == x = 4 + i /\ x' = x + 1 /\ y' = y
         M == \/ x = 4 /\ x' = 5 /\ y' = y
              \/ x = 7 /\ x' = 8 /\ y' = y
         K(v) == v = 8 /\ x' = 9 /\ y' = y
         D == LET E(j) == x = j /\ x' = j + 1 /\ y' = y IN E(9) \/ E(10)
     IN L(1) \/ L(2) \/ M \/ K(x) \/ D
B(k) == LET P(i) == x = i + k /\ x' = 12 /\ y' = y
        IN \E i \in {0, 1} : P(i)
Next == \/ LET L(i) == Op(i, y)
               M == Op(0, 1)
           IN L(1) \/ L(2) \/ M
        \/ A
        \/ B(11)
        \/ LET Q == /\ x = 12
                    /\ x' = 13
                    /\ y' = y
           IN Q
        \/ LET R(i) == x = i /\ x' = 14 /\ y' = y IN (R(13))
Inv == x < 14
====
