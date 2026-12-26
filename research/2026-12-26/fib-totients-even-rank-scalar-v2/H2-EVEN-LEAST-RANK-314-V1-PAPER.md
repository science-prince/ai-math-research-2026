# Fixed 314-row control for the 2-adic signed rank refinement

Only the candidate residue progressions changed in this replay. The 314 fixed rows, initial small-prime Euler factors, least-rank primitive budgets, exact cutoff role, and first-K remainder test against **F(r)** (not the new stripped-budget remainder rule) kept the earlier comparison. This isolates the extra congruence information. For each of 1,873 rank entries the direct AP indexing audit independently reproduced the heap search boundaries, tested prefix exclusions, and exact candidate products. No crossing found by the baseline was lost.

| Per-rank cap K | Baseline grouped crossings | Refined grouped crossings |
|---:|---:|---:|
| 0 | 246 | 257 |
| 8 | 294 | 304 |
| 16 | 303 | 307 |
| 32 | 308 | 309 |

At K=0 eleven new positive crossings use no early modular remainder probes. At K=8 ten further gains relative to that baseline include n=14791 and n=30428, already verified by different strict Lean proof paths; no double counting. At K=16 the hardest previously unverified heavy row n=23869 now crosses under this weaker sample policy as well. This is distinct from its fixed-known-factor optimal count 109 and from the earlier stronger multi-method numerical union at all 314. The full result replicated byte-for-byte; the compact receipts record exact hashes and every newly crossed row.

This is a controlled exact arithmetic comparison, not a Lean check, a proof of a child, or a real compiler speed measurement.
