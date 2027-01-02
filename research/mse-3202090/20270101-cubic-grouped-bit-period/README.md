# Grouped modular-period verification with compact forbidden sets

Research stage for `mse-3202090.R1.H2.R3.H1`, checked using released Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on one thread; no cloud credits or official submission. This archive does **not** extend the excluded (q) interval.

The earlier grouped store repeated the same modular-period test for each claim. The new verifier checks the positive stride/lift shape and the power period **once per group**, while checking every residue and lift. Mark membership may be a sparse list or a bit test. (x<\ell) makes the dense expansion logically equivalent, and the expansion does not happen in the fast verification check. `grouped_expands` transports positive verification to the previous `verify` proposition, then the existing projection and soundness applies; the two negative fixtures reject a mark overlapping the cubic image and a deficient period. The range, primality conditions, witness interpretation, and power checks are not weakened.

## Actual independent gates

The 46 previously accepted foundation audits replayed. Seven new audits in `GroupVerified.lean` (SHA-256 `86cfb211a5968c84231c6fccf00f38fa058a84a431fe6a16b25c47b2ee047c51`) are standard-only; compiled EXIT0 in 10.374989701 s, nonempty 1,238,656-byte object. An independent complete stdin acceptance was 8.061207675 s. Each timing below imports the same already compiled fixture data; both legacy and grouped checks use `decide +kernel` with the same 40-second process cap. Local concurrent work means these are observed timing results, not a platform-independent speed guarantee.

| Auxiliary prime | Modular claims / groups | Old list/repeated period | Group + bitset |
|---:|---:|---:|---:|
| 37 | 81 / 32 | 0.835240239 s, EXIT0 | 0.745337956 s, EXIT0 |
| 181 | 1,741 / 209 | 18.173699363 s, EXIT0 | 1.369237767 s, EXIT0 |
| 1,873 | 462 / 133 | 40.087654403 s, EXIT124, no accepted result | 5.519205037 s, EXIT0 |
| 2,521 | 6,693 / 478 | Unrun | Unrun: shared literal data compilation hit max recursion depth, preserved as EXIT1 |

The real 120/360 union fixtures exactly reproduce the prior archive's reported counts for their four periods. Full 139-period readiness is unrun. The 2,521 row is a data elaboration outcome, not a negative result about either verifier.

Reproduce: `LEAN_PATH=. lean --threads=1 -o GroupVerified.olean GroupVerified.lean`; for the chosen period `N`, compile `GroupPeriod${N}Data.lean` to the correspondingly named `.olean`, then run the Legacy and Grouped Lean sources under the same 40-second cap. All source and raw outputs (including failed diagnostics) are included.
