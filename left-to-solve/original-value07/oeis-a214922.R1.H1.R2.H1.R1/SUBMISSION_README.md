# Submission Package: `oeis-a214922.R1.H1.R2.H1.R1`

## Summary
- **Parent Target**: `OMA.R_oeis_a214922_R1_H1_R2.H1` (`reductions/oeis-a214922.R1.H1.R2.lean`)
- **Problem**: `oeis-a214922.R1.H1.R2.H1` (LeftToSolve, 7 pts)
- **Deliverable Type**: Reduction (`reductions/oeis-a214922.R1.H1.R2.H1.R1.lean`).
- **Status**:
  - `tools/lint.py --code`: PASS (`{"ok": true, "errors": []}`)
  - Lean `v4.33.1` kernel check against real `Mathlib.NumberTheory.SumTwoSquares`: PASS (`EXIT_CODE=0`, zero warnings, standard axioms only: `[propext, Classical.choice, Quot.sound]`)
  - Independent reviewer audit: **`APPROVED`**

## Mathematical Idea
Uses Mathlib's Fermat two-square characterization (`Nat.eq_sq_add_sq_iff`) on even-cube shifts `(2 * t)^3` (so `m - (2 * t)^3 ≡ 1 (mod 8)` is always locally admissible) and splits the range tightly at `4,000,000,000` (`(8 * 198)^3 < 4,000,000,000 < (8 * 199)^3`):
- **`H1`**: Finite band `[4,000,000, 4,000,000,000)` — every `m ≡ 1 (mod 8)` admits an even-cube shift `m - (2 * t)^3` whose prime factors `p ≡ 3 (mod 4)` all have even valuation.
- **`H2`**: Tail `k ≥ 198`, `[4,000,000,000, (8 * (k + 1))^3)` — fewer than `k` values `m ≡ 1 (mod 8)` fail the even-cube Fermat two-square criterion.
*(Computational C++ scan verified 0 exceptions on `m ∈ [4,000,000, 20,000,000]`.)*

## Files Included
- `reductions/oeis-a214922.R1.H1.R2.H1.R1.lean` — Ready-to-submit Lean 4 reduction file.
- `verification/A214922_H1_R1_real_verify.lean` — Standalone verification mirror compiling against real `Mathlib.NumberTheory.SumTwoSquares`.
- `verification/lean_real_R1.log` — Raw Lean `v4.33.1` compiler output and `#print axioms` log.
- `SUBMISSION_README.md` — This file.

## How to Submit to LeftToSolve
1. Place `reductions/oeis-a214922.R1.H1.R2.H1.R1.lean` into `lefttosolve2/open-math-agents/reductions/`.
2. Check that no competing `R1` PR was opened/merged in the meantime.
3. Run `tools/oma.sh check oeis-a214922.R1.H1.R2.H1.R1` (or `tools/check.sh`) with full Mathlib context and open a PR.

## Verification Notes
- Full catalogue-mode `tools/lint.py` was not executed locally due to VM constraints; verification used `tools/lint.py --code` plus Lean `v4.33.1` with real `Mathlib.NumberTheory.SumTwoSquares` and verbatim upstream statement.
