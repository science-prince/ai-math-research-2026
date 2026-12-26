# V37 exact contiguous Lean extension, parts 2–4

These unchanged exact comparison intervals all passed Lean 4.33.1 trust-zero and warnings-as-errors in a single sequential slot. Each module passed a fresh 6 GiB available-memory/no-overlap preflight and no time or memory guard stopped it. All three public `covered` theorems have only `propext`, `Classical.choice`, and `Quot.sound`. The original receipts retain toolchain, full source/route hashes, logs, compiled artifact hashes and prerequisites.

| Part | Exact n range | New indices | Seconds | Peak RSS (KiB) |
|--:|--:|--:|--:|--:|
| 2 | 19573–19636 | 64 | 15.0804 | 2,769,160 |
| 3 | 19637–19700 | 64 | 12.3441 | 2,759,276 |
| 4 | 19701–20020 | 320 | 39.9200 | 3,244,152 |

The total added is 448; V37 part 1 was already counted. Coverage is now contiguous 4,501–20,020 (15,520) plus disjoint rows 23,869, 29,204, 30,428, and 31,310, for **15,524 / 27,004 (57.49%)**. The previously proven 23,869 retains its separate immutable receipt and is counted only once. No official H2 proof, verdict or submission is inferred from this run. The static successor reblocking is a separate planning artifact, not part of this credit.
