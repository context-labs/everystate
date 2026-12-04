---- MODULE Bullet ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
A == \/ (x = 0 /\ x' = 1)
     \/ /\ (x = 1 /\ x' = 2)
     \/ /\ /\ x = 2
           /\ (x' = 3)
B == \/ /\ (x = 3) /\ (x' = 4)
     \/ x = 9 /\ (x' = 9)
Next == A \/ B
Inv == x < 4
====
