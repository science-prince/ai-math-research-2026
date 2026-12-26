# V38 parts 2–4: 832 exact Fibonacci comparisons

Three further reblocked Lean modules passed local strict original-comparison verification. All use identical route bytes and residual records from the pinned V79 source data, now grouped into contiguous manageable modules. Lean 4.33.1 ran with trust zero and warnings-as-errors, with separate fresh memory and no-overlap gates. Each public `covered` theorem has only `propext`, `Classical.choice` and `Quot.sound`. No module raised a diagnostic or hit a guard.

| Part | Exact original n range | New cases | Actual seconds | Peak RSS (KiB) |
|--:|--:|--:|--:|--:|
| 2 | 20405–20916 | 512 | 68.8285 | 3,939,864 |
| 3 | 20917–20948 | 32 | 12.7326 | 2,797,684 |
| 4 | 20949–21236 | 288 | 47.2438 | 3,319,680 |

Part 3 independently proves n=20,929, the highest remaining single-row probe proxy in the static H3 reblock; the proof covers all 32 indices in that module, not just this one. Definitive unique ledger is **16,740/27,004 (61.99%)**: contiguous 4,501–21,236 plus disjoint n=23,869, 29,204, 30,428 and 31,310. V38 Part 1 and disjoint witnesses were already counted and are not recounted. These are new local exact comparisons, not an official hosted H2 proof or reward.
