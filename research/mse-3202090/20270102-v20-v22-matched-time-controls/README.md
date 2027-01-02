# Bounded matched time-reduction controls following V19's genuine stock timeout

The exact target is the finite cubic child `mse-3202090.R1.H2.R3.H1.R1.H2`. This archive is local Lean diagnostics and raw timing comparisons, not the original stock checker or an upstream submission. Every compared result below kernel-checked its precise scope, with only standard axioms.

| Exact matched group | Old wall s / peak sampled KiB | Alternative wall s / peak sampled KiB |
|---|---:|---:|
| V20: both late windows, 3,039 rows, 120 phases per window, inline proof otherwise unchanged | 56.437 / 4,965,456 | bound 18 instead of 24: 78.176 / 4,673,492 |
| V21: 32 exact folded atlas marks, 77,330 tested half-image cells | 43.533 / 4,528,172 | single-modulus direct residue: 40.744 / 4,165,808 |
| V22: 72 exact real modes, 9,524 marked cells | 14.577 / 2,955,968 | shared short-cycle residues: 23.441 / 2,795,448 |
| V18: exact window 29, 1,521 rows, all 120 phases, same indexed exceptional tails | 30.837 / 4,843,360 | scalar fine-first 59.774 / 6,116,556; factor-first 51.503 / 6,128,184 |

V21 and V22 also have independent exact equivalence/soundness Lean receipts. The V21 nominal type-check phase was 39.9 vs 32.5 s, but total CPU-user time was nearly identical and this is one pair, not a general full-file timing inference. V22 matched all 63,558 marked cells in an independent arithmetic operation-count audit (161,510 vs 127,116 unshared power calls), which correctly did not predict the actual time: its Lean control regressed. V18 is a genuine typed scalar proof, but both orders regressed in both wall time and memory in the matched comparison. V20 is useful evidence for memory only at this scope; it is not selected as a time fix. No new original stock run was made here.

The prior exact V19 complete original verification still ended in an unchanged 1,800 s Lean timeout (not exit 137), archived separately at `86e63909abd4d4470f938eef106cf6ec616b0ba5`. No claim of original H2 or whole MSE acceptance.
