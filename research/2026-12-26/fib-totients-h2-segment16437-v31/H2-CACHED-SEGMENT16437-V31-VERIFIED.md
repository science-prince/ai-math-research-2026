# Exact eighteenth H2 window, local Lean

`WiderH2Segment16437.covered` proves the original 512 comparisons n = 16,437…16,948. All frozen route inputs are unchanged. The independent exact integer replay checks 16 route words, five original residual rows, and 6,218 coprimality probes.

One CPU, strict Lean 4.33.1 trust 0: EXIT 0 in 69.022 seconds; peak 3,710,988 KiB; no diagnostics and no guard stop. The audited theorem uses only propext, Classical.choice and Quot.sound. The local .olean is 800,496 B, SHA-256 `862aaee9c4c4ac47faf3cf02326cd8aac61e6eaf185b05127755b2a83085ddf1`.

There are now 12,448 strict contiguous cases from n = 4,501 through 16,948 and the separate n = 29,204. The 512 new cases give 12,449 distinct local cases of 27,004. This only verifies the local window, not the complete H2 statement or the official checker.
