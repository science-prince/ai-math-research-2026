# V38 parts 9–11: 288 newly verified exact comparisons

After pinning the accepted split-and-join proof for the preceding range, the next three unchanged original comparison modules passed strict local Lean 4.33.1, trust zero, warnings-as-errors, each with a fresh memory check and one local process. The only reported axioms for every public `covered` theorem are `propext`, `Classical.choice`, and `Quot.sound`.

| Part | Exact original n range | New cases | Actual seconds | Peak RSS (KiB) |
|--:|--:|--:|--:|--:|
| 9 | 22773–22868 | 96 | 21.5854 | 2,929,148 |
| 10 | 22869–23028 | 160 | 26.0014 | 2,960,360 |
| 11 | 23029–23060 | 32 | 12.7187 | 2,718,644 |

The exact unique total is **18,564/27,004 (68.75%)**: contiguous 4,501–23,060 (18,560), plus original standalone n=23,869, 29,204, 30,428 and 31,310. The old split join and the disjoint rows are not recounted. These are local Lean results, not a hosted official H2 verdict or a complete proof of the original challenge. The separate generic residue support modules have zero original case count.
