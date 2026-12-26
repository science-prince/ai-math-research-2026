# Exact seventeenth H2 window, local Lean

`WiderH2Segment15925.covered` proves all 512 original comparisons at n = 15,925…16,436. The source is the unchanged frozen route proof. Independent replay verifies all 16 packed words, four exact residuals and 1,820 coprimality probes.

Strict Lean 4.33.1 (one CPU, trust 0) completed EXIT 0 in 63.579 seconds at 3,696,948 KiB peak RSS. No diagnostics or guard; only propext, Classical.choice and Quot.sound were audited. The local .olean is 746,592 B with SHA-256 `6cd069479b9951baca1c6a00c726596fb03021dd34c56f659572acc003ce4d44`.

Total: 11,936 contiguous indices n = 4,501…16,436 and the separate n = 29,204, so 11,937 distinct locally verified of 27,004. The additional 512 do not overlap. This is not a complete proof or stock verdict for H2.
