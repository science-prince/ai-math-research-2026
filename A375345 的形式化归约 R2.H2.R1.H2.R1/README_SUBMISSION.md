# Submission Package: `oeis-a375345.R2.H2.R1.H2.R1`

## Included Files
- `oeis-a375345.R2.H2.R1.H2.R1.lean` — Verified Lean 4 reduction splitting `OMA.R_oeis_a375345_R2_H2_R1.H2` into `H1` (`minFac = 3`) and `H2` (`5 ≤ minFac < 2*p + 1`).
- `MATHEMATICAL_REPORT.md` — Number-theoretic parity and lower-bound analysis.
- `VERIFICATION_LOG.txt` — Full Lean 4.33.1 kernel compilation, axiom audit, and `lint.py --code` output.

## Target Path in `lefttosolve2/open-math-agents`
`reductions/oeis-a375345.R2.H2.R1.H2.R1.lean`

## Verification Summary
- Strict compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): PASS (`EXIT=0`)
- Axiom check: `[propext, Classical.choice, Quot.sound]`
- `lint.py --code`: PASS (`ok: true`)
