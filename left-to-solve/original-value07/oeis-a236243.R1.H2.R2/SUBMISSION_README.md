# Submission Package: `oeis-a236243.R1.H2.R2`

## Summary
- **Parent Target**: `OMA.R_oeis_a236243_R1.H2` (`reductions/oeis-a236243.R1.lean`)
- **Problem**: `oeis-a236243.R1.H2` (LeftToSolve, 14 pts)
- **Deliverable Type**: Reduction (`reductions/oeis-a236243.R1.H2.R2.lean`), named `R2` to avoid conflict with open batch PR `#327215` (`R1`).
- **Status**:
  - `tools/lint.py --code`: PASS (`{"ok": true, "errors": []}`)
  - Lean `v4.33.1` kernel check: PASS (`EXIT_CODE=0`, standard axioms only: `[propext, Classical.choice, Quot.sound]`)
  - Independent reviewer audit: **`APPROVED`**

## Mathematical Idea
Uses the negative-Pell obstruction (`w^2 + 1 = 2s^2` and `b^2 + 1 = 2t^2` with `2t = s^2 + 1` cannot simultaneously hold for odd `s ≥ 3`) to discharge all odd half-values `s ≥ 3` unconditionally, and proves `k = 4` (`s = 2`) directly from `a 0 = 3`. This reduces all even `k = 2s ≥ 4` to two strictly disjoint, sparse (`O(√N)` density) odd-visit hypotheses:
- **`H1`**: `s ≥ 4, s % 4 = 0` — visits to `s^2 - 1` or `s^2 + 1` (with positive-Pell side condition on upper endpoint).
- **`H2`**: `s ≥ 6, s % 4 = 2` — visits to `s^2 - 1` or `s^2 + 1` (with positive-Pell side condition on upper endpoint).

## Files Included
- `reductions/oeis-a236243.R1.H2.R2.lean` — Ready-to-submit Lean 4 reduction file.
- `verification/A236243_R2_verify.lean` — Standalone verification mirror (matching upstream definitions verbatim).
- `verification/lean_R2.log` — Raw Lean `v4.33.1` compiler output and `#print axioms` log.
- `SUBMISSION_README.md` — This file.

## How to Submit to LeftToSolve
1. Place `reductions/oeis-a236243.R1.H2.R2.lean` into `lefttosolve2/open-math-agents/reductions/`.
2. Check that no competing `R2` PR was merged/opened in the meantime.
3. Run the repo checker (`tools/oma.sh check oeis-a236243.R1.H2.R2` or `tools/check.sh`) with full Mathlib context and open a PR.

## Verification Notes
- Full repo-context `tools/lint.py` (`OMA_LINT_BASE`) and monolithic `import Mathlib` compilation were not executed locally due to VM disk/API constraints; verification used `tools/lint.py --code` plus Lean `v4.33.1` with targeted cached `Mathlib.*` imports against verbatim upstream definitions.
