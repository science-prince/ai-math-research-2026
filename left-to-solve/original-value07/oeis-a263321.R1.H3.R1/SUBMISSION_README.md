# Submission Package: `oeis-a263321.R1.H3.R1`

## Summary
- **Parent Target**: `OMA.R_oeis_a263321_R1.H3` (`reductions/oeis-a263321.R1.lean`, merged on `main` via PR `#332014`)
- **Problem**: `oeis-a263321` (LeftToSolve, 29 pts; open step `R1.H3`)
- **Deliverable Type**: Reduction (`reductions/oeis-a263321.R1.H3.R1.lean`).
- **Status**:
  - `tools/lint.py --code`: PASS (`{"ok": true, "errors": []}`)
  - Lean `v4.33.1` kernel check: PASS (`EXIT_CODE=0`, zero warnings, standard axioms only: `[propext, Classical.choice, Quot.sound]`)
  - Independent reviewer audit: **`APPROVED`**

## Mathematical Idea
Uses the stronger occupancy bound `4 * evenCount(n) ≤ a(n)` (whenever `4 ∣ a(n)` and `0 < a(n)`), where `evenCount(n) = #{k ∈ [1, n] : Even ((φ(k)·π(k^2))/2)}`:
- Proves `a(n) ≤ 19` for `n ≤ 10` and `evenCount(n) ≥ 5` for `n ≥ 8` (`{1, 3, 4, 5, 8}`), yielding `20 ≤ 4·evenCount(n) ≤ a(n) ≤ 19` and unconditionally eliminating `n = 8, 9, 10`.
- Splits the remaining `10 < n` cases into two strictly disjoint, non-trivial hypotheses:
  - **`H1`**: `10 < n → 4 * evenCount n ≤ a n → a n % 8 = 4 → False` (`v_2(a n) = 2`)
  - **`H2`**: `10 < n → 4 * evenCount n ≤ a n → 8 ∣ a n → False` (`v_2(a n) ≥ 3`)

## Files Included
- `reductions/oeis-a263321.R1.H3.R1.lean` — Ready-to-submit Lean 4 reduction file.
- `verification/verify_R1_H3_R1.lean` — Standalone verification mirror (matching upstream definitions verbatim).
- `verification/lean_check.log` — Raw Lean `v4.33.1` compiler output and `#print axioms` log.
- `SUBMISSION_README.md` — This file.

## How to Submit to LeftToSolve
1. Place `reductions/oeis-a263321.R1.H3.R1.lean` into `lefttosolve2/open-math-agents/reductions/`.
2. Check that no competing `R1.H3.R1` PR was merged/opened in the meantime.
3. Run the repo checker (`tools/oma.sh check oeis-a263321.R1.H3.R1` or `tools/check.sh`) with full Mathlib context and open a PR.

## Verification Notes
- Full catalogue-mode `tools/lint.py` and monolithic `import Mathlib` compilation were not executed locally due to VM disk/API constraints; verification used `tools/lint.py --code` plus Lean `v4.33.1` with targeted cached `Mathlib.*` imports against verbatim upstream definitions.
