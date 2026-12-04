---- MODULE Bullets ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == /\ x = 0 /\ x' = 1
B ==
  /\ x = 1
     /\ x' = 2
C(n) == /\ x = n /\ x' = n + 1
N1 == /\ A
D == /\ \/ x = 4 /\ x' = 5
        \/ x = 5 /\ x' = 6
E == \/ x = 6 /\ x' = 7
F == /\ (x = 7 /\ x' = 8)
G == /\ \E i \in {8, 9} : x = i /\ x' = i + 1
H == /\ /\ x = 10
        /\ x' = 11
Next == \/ N1
        \/ B
        \/ /\ x = 2 /\ x' = 3
        \/ C(3)
        \/ D
        \/ E
        \/ F
        \/ G
        \/ H
        \/ /\ /\ x = 11 /\ x' = 12
        \/ \E j \in {12} : /\ x = j /\ x' = 13
        \/ /\ C(13)
        \/ (/\ x = 14 /\ x' = 15)
        \/ /\ LET k == 15 IN x = k /\ x' = 16
Inv == x < 16
====
\* Conjunction lists with one item: TLC does not take one apart. A step by it is a step of the
\* definition the list is in, located from its bullet (test/cli.test.ts has the names of TLC's trace).
