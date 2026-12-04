---- MODULE Paren ----
EXTENDS Naturals, Sequences
VARIABLES x, y
Init == x = 0 /\ y = 0
A == (x)' = 1 /\ x = 0 /\ y' = y
B == (x') = 2 /\ x = 1 /\ y' = y
C == (<<x>>)[1] = 2 /\ x' = 3 /\ y' = y
D == ([a |-> x]).a = 3 /\ x' = 4 /\ y' = y
E == (x = 4) => (x' = 5 /\ y' = y /\ x = 4)
F == ((x) = 5 /\ x' = 6) /\ (y' = y)
G == (x = 6 /\ x' = 7) /\ (
       y' = y  )
H == \/ (x = 7 /\ x' = 8) /\ y' = y
     \/ ((x = 8) /\ x' = 9 /\ y' = y)
     \/ /\ (x = 9)
        /\ (x' = 10) /\ (y' = y)
I == (({x}) \X ({y})) = {<<10, 0>>} /\ x' = 11 /\ y' = y
J == (LET z == 11 IN x = z) /\ (IF TRUE THEN x' = 12 ELSE FALSE) /\ y' = y
K == (\E i \in {12} : x = i) /\ (\E i \in {13} : x' = i /\ y' = y)
L == (x = 13) /\ (x' = 14 /\ y' = (1 \div (y)))
Next == A \/ B \/ C \/ D \/ (E /\ x = 4) \/ F \/ G \/ H \/ I \/ J \/ K \/ L
Inv == x < 14
====
