---
"everystate": patch
---

With `-workers`, a model whose variables keep taking new large values (a set of messages that grows) takes less memory: a worker no longer keeps every value of a variable it has met to the end, only those it met in the last two levels, and builds one again if it comes back. MCPaxosSmall from tlaplus/Examples with four workers peaks at 230 to 234 MB where it was 297 to 302 MB, and PaxosCommit at 711 to 735 MB where it was 1,080 to 1,093 MB. Results and the time taken are unchanged, and so is a check with one worker; a model whose values recur from level to level uses the memory it did.
