---
"everystate": patch
---

Exhaustive checking runs 1% to 7.5% fewer instructions (about 5% on most of seventeen measured models, for example SimpleRegular 12.97 to 11.99 billion and ACP_SB 1.97 to 1.84 billion): small blocks are allocated through mimalloc's shorter entry point, an action that the step cache has given up on no longer pays for the cache's bookkeeping, and looking up a number, string or model value in a set or function compares only values of that kind. Peak memory and every result are unchanged.
