# Submission Package: `oeis-a375345.R1.H1.R1`

## Included Files
- `oeis-a375345.R1.H1.R1.lean` — Verified Lean 4 reduction eliminating the parity, lower-bound, and zero-prior-jump branches of `OMA.R_oeis_a375345_R1.H1`.
- `MATHEMATICAL_REPORT.md` — Technical summary of the parity invariant, lower bounds, and `no_prior_jump_case` proof.
- `VERIFICATION_LOG.txt` — Full Lean 4.33.1 kernel compilation, axiom audit, and `lint.py --code` output.

## Target Path in `lefttosolve2/open-math-agents`
`reductions/oeis-a375345.R1.H1.R1.lean`

## Verification Summary
- Strict compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): PASS (`EXIT=0`)
- Axiom check: `[propext, Classical.choice, Quot.sound]`
- `lint.py --code`: PASS (`ok: true`)
