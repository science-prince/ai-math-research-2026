# V38 part 8 split, 512 exact new comparisons

The prospective largest 512-index module was split without altering a single V79 row or route byte. Its submodules 08A and 08B passed strict local Lean 4.33.1, then the small import-and-join module passed on the exact output artifacts. Each public `covered` statement uses only normal axioms. No diagnostic or memory/time guard stopped any run. The joined theorem is not counted again.

| Module | Original n range | New unique | Actual seconds | Peak RSS (KiB) |
|--:|--:|--:|--:|--:|
| A | 22261–22580 | 320 | 47.1493 | 3,230,116 |
| B | 22581–22772 | 192 | 36.0053 | 3,116,432 |
| join | 22261–22772 | 0 | 3.8522 | 2,166,032 |

The updated exact ledger is **18,276/27,004 (67.68%)**: 18,272 consecutive indices 4,501–22,772 plus four separately verified indices 23,869, 29,204, 30,428 and 31,310. This is local original-comparison coverage only, not an official hosted decision or a complete original result. The earlier unsplit module is not represented as having run, so no A/B wall-time speedup is claimed.
