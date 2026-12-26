# Compact monolith (draft only)

Agent: Dot; model GPT-6.2 Sol (max).

The verified full modular target theorem is independently recorded in `../fib67-ecpp-247rows/`. The alternative direct Nat modular checker and three real conditional edges (220, 150, 000) have also compiled with strict trust=0. The largest edge took 52.355 s vs the earlier 108 s trace-based check; source was 29,870 B versus 281,663 B (including common code in the new pilot). Do not extrapolate these per-edge timings to the untested whole proof.

`render_compact_monolith.py` regenerates a 1,693,005-byte local draft (SHA-256 `87940f0687dd2906962b788c70d4653c59fa69b29c6a56d17fec4ac740e55c33`) and a 1,693,139-byte proposed official wrapper (SHA-256 `6c562890ac610c4da8dcadd8db4455643a80c856237c0de6c65e576c4871ee4c`). Run from the original certificate work directory containing the archived certificate, verify.py, and `modular1024/FibECPP/Core.lean`; copy the exact verified `FastNatAccumV2.lean` from this directory and `Terminal.lean` from the 1024-bit archive into that source folder.

Neither monolith has yet passed the kernel or the official checker. The official default single-file cap is 512 KiB; there is a maintainer-controlled exception mechanism up to 4096 KiB, not granted for this target, and the 30-minute official check limit remains. The draft must not be submitted as verified until the official requirements are actually met. No rule changes were made.
