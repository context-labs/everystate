---
"everystate": patch
---

A little less memory in every check that keeps its values by id: a value rebuilt when it was interned kept room for up to twice its elements. MCPaxosSmall with one worker peaks at 106 MiB instead of 116 without its action property and at 120 instead of 128 with it; with four workers the gain is about 10 MiB of 300, which is close to the spread between runs. Speed and results are unchanged. That model still takes more memory with its action property than in 0.4.6 (66 to 122 MiB with one worker, 136 to 158 with four): since the action-property change it is searched like a model without the property, which takes 32 to 36 s of processor time instead of 53 s with one worker.
