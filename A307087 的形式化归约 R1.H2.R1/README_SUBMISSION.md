# Submission Package: `oeis-a307087.R1.H2.R1`

## Included Files
- `oeis-a307087.R1.H2.R1.lean` — Verified Lean 4 reduction eliminating 5 infinite affine congruence families from `OMA.R_oeis_a307087_R1.H2`.
- `MATHEMATICAL_REPORT.md` — Technical summary of the 5 affine orbit families and parity split.
- `VERIFICATION_LOG.txt` — Full Lean 4.33.1 kernel compilation, axiom audit, and `lint.py --code` output.

## Target Path in `lefttosolve2/open-math-agents`
`reductions/oeis-a307087.R1.H2.R1.lean`

## Verification Summary
- Strict compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): PASS (`EXIT=0`)
- Axiom check: `[propext, Classical.choice, Quot.sound]`
- `lint.py --code`: PASS (`ok: true`)
