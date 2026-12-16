# Submission Package: `oeis-a110128.R1.H1.R1`

## Included Files
- `oeis-a110128.R1.H1.R1.lean` — Verified Lean 4 reduction eliminating `∃ q` in `OMA.R_oeis_a110128_R1.H1` via the explicit 34×11 integer operator `Q`, splitting into `H1` (`1 ≤ n ≤ 374`) and `H2` (`375 ≤ n`).
- `MATHEMATICAL_REPORT.md` — Technical summary of operator `Q` and reduction structure.
- `VERIFICATION_LOG.txt` — Verification summary (Lean 4.33.1 strict compile, axiom audit, `lint.py` full & `--code`).

## Target Path in `lefttosolve2/open-math-agents`
`reductions/oeis-a110128.R1.H1.R1.lean`

## Verification Summary
- Strict compile (`-DautoImplicit=false -DrelaxedAutoImplicit=false`): PASS (`EXIT=0`, 45.3s)
- Axiom check: `[propext, Classical.choice, Quot.sound]`
- `lint.py` (full & `--code`): PASS (`ok: true`)
