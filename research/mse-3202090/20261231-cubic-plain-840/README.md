# Plain 840 analytic route: paper and checked scalar companion

`Plain840CubicCutoff.md` proves the weaker analytic bound as a simpler paper alternative to the 675 and 750 routes. It reuses the same rank, chosen determinant and norm denominator. The attached paper does not claim a new sweep, a complete kernel proof, or an official result.

The exact standalone `CubicPlain840Constants.lean` ran on the same Lean 4.33.1 pin with `timeout --kill-after=2s 20s lean --stdin < CubicPlain840Constants.lean`. Actual exit 0 in 0.863090232 seconds; all six axiom audits are standard-only. Source SHA-256 `10e99a12f121f17e4aaee791953f433b5671ff409c1ea1b4c016225047a6226e`; the 606-byte log has SHA-256 `6a425e29c6de901bef519d5fcf38734a1170fc4b3fbc9353a0a2de4d259fe2d8`.

`python3 Plain840ExactVerify.py` independently checks the exact rational costs and grid endpoints. `CubicPlain840Poly.DRAFT.lean.txt` is a separate Mathlib adapter sketch, not run or asserted accepted by these checks.
