# Finite cubic H2: matched held-out late-window replay

The tested interval is `7,602,176 ≤ j < 7,864,320`, width 262,144. Both files check **all 120** admissible exponent classes modulo 360, the exact same **1,521** supplied position/witness rows, and yield the same typed kernel exclusion of the equation in that window for every prime base and every admissible exponent. This is one diagnostic window, **not whole H2 or original platform acceptance**.

The ordinary and indexed variants use the same packed inputs and Lean project. The checked indexed dispatcher uses the membership-audited tail index from immutable commit `1ee51ba66c4fa7da65382f9a05295074841ebea1`. Each match was run serially. The peak values are sampled process RSS (KiB), not exclusively held memory.

| Test order | Variant | Exit | Wall (s) | Peak RSS (KiB) |
|--|--|--:|--:|--:|
| Indexed → ordinary | Indexed | 0 | 34.378 | 4,854,088 |
| Indexed → ordinary | Ordinary | 0 | 30.878 | 5,388,616 |
| Ordinary → indexed | Ordinary | 0 | 30.898 | 5,388,172 |
| Ordinary → indexed | Indexed | 0 | 27.171 | 4,854,200 |

All four typed closure receipts list only `propext`, `Classical.choice`, and `Quot.sound`. On the actual held-out integrated scope the index consistently reduces peak by about 9.9%; no stable wall-time speedup is established across the orders. This differs from the separate isolated 1,024-lookup stress check, where the ordinary version was killed and the indexed version completed. Neither establishes the cause of the full local V11 stock rejection.

All three whole V15 widths, 65,536 (1,894,009 bytes), 196,608 (1,807,980 bytes), and 262,144 (1,793,719 bytes) passed original **lint-only**. The lighter V16 wrapper-pruned variants preserve the precise target and every numeric payload; each removes 9,292 bytes of legacy code. Static V16 sizes are 1,884,717 / 1,798,688 / 1,784,427 bytes respectively. All three V16 exact whole sources also passed original lint-only. No check of only one interval or source lint claims full stock acceptance. The untouched byte-identical V11 public one-job CircleCI rehearsal is separate.
