# Exact thirteenth H2 window with one already-proved residual

Strict local Lean 4.33.1 verified all 512 original comparisons n=13,877…14,388, with the single hard marker n=14,209 replaced by the kernel-audited typed comparison from V24 and all 16 packed words and the other three residual rows byte-identical. EXIT 0, no diagnostics or guard, 59.549 s and 3,556,080 KiB peak aggregate RSS. The covered theorem uses only the three standard axioms. The .olean was 732,928 B, SHA-256 5a5a9e4632afd3a8c272a6b9d38148986dc3f456a1cfb8c649cee1eb45759886.

This adds 512 contiguous comparisons and exactly 511 new unique comparisons after the independent n=14,209 milestone. The ledger is 9,888 contiguous n=4,501…14,388 plus only n=29,204 disjoint: 9,889 unique of 27,004. The source/audit fingerprints are pinned here, and the verified original V24 comparison is referenced by its separate full manifest. This is a local proof window, not an official stock result or complete H2.
