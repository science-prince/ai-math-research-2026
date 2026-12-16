# Submission Package: `oeis-a219303.R2`

## Included Files
- `oeis-a219303.R2.lean` — Verified orthogonal Lean 4 reduction with unconditional proofs of `g x < 2*x`, exact contraction zone `g x < x ↔ r ≤ s + 1`, and fixed points `{0, 8}`.
- `MATHEMATICAL_REPORT.md` — Technical summary of structural theorems and safe reduction.
- `VERIFICATION_LOG.txt` — Full Lean 4.33.1 kernel compilation, axiom audit, and `lint.py` output.

## Target Path in `lefttosolve2/open-math-agents`
`reductions/oeis-a219303.R2.lean`

## Verification Summary
- Strict compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): PASS (`EXIT=0`)
- Axiom check: `[propext, Classical.choice, Quot.sound]`
- `lint.py`: PASS (`ok: true`)
