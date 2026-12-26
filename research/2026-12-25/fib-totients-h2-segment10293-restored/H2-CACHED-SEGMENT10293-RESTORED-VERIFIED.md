# MSE1595838 H2: sixth contiguous local certificate window

A fresh, one-CPU Lean 4.33.1 check (`--trust=0 --threads=1`) validated `WiderH2Segment10293.covered` for all 512 consecutive indices 10,293 through 10,804. Exact exit 0, no diagnostics or guard, 59.105 seconds, peak aggregate RSS 3,642,360 KiB. Only `propext`, `Classical.choice`, and `Quot.sound` were printed. The compiled module is 760,832 bytes; SHA-256 `eef92098d578309a1de1f6d05070b20641f352c4ff1c36f97c79f1554eb05b95`. The guard bound the prior physical fifth module, 5,792-case ledger, exact toolchain/dependencies, and byte-reproduced V75. The `preflight.stdout` file preserves the preflight line from the actual command output.

A separate exact non-Lean replay matched 16 packed words and all 512 integer comparisons, including six exceptional rows and 1,381 wheel coprimality probes. It adds no separate count. The new strict contiguous ledger is **6,304 cases from 4,501 through 10,804**, out of 27,004. The earlier restored fifth interval took 53.155 seconds; two early windows do not establish a runtime for the complete candidate or the more expensive later windows.

**Scope:** exact local proof window only. No official stock result or submission for the complete H2. Credit @bigdegenenergy for upstream reduction and sieve context.
