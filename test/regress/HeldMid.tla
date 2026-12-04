---- MODULE HeldMid ----
\* Instantiated by Held: an instance inside an instance.
EXTENDS Naturals
VARIABLE w
M == INSTANCE HeldInner WITH K <- 9, v <- w
MStep == M!One
Local == w = 11 /\ w' = 12
====
