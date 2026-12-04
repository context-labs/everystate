---
"everystate": patch
---

A check with large states and several workers takes less memory, and nearly the same from run to run. A state that the step cache's timing trial takes with the cache stays in the table of values until the check ends; where nothing else keeps the states (workers that search on values, e.g. under a VIEW or with temporal properties) a trial now ends once it has added more than the cache's budget (32 MB per thread). A model with 46,656 states of 600 numbers each took 340 to 470 MB with `-workers 4` and now takes 285 to 305 MB; one worker stays at about 100 MB. A cache that the trial judges as paying on such a thread still grows the table as before. With the bound, interning again skips the parts of a value that are already interned: 0.2 to 0.5% fewer instructions on ACP_SB_TLC, StaleShrink and MCBakery of tlaplus/Examples with the step cache forced on, a quarter fewer on the model above. Results are unchanged.
