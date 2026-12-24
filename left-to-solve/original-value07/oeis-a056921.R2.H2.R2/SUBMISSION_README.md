# Submission Package: `oeis-a056921.R2.H2.R2`

## Summary
- **Parent Target**: `OMA.R_oeis_a056921_R2.H2` (`reductions/oeis-a056921.R2.lean`: `∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ^ 2 ∣ a (p ^ 2 - 1)`)
- **Problem**: `oeis-a056921.R2.H2` (LeftToSolve, 8 pts)
- **Deliverable Type**: Reduction (`reductions/oeis-a056921.R2.H2.R2.lean`), renamed `R2` to avoid conflict with open batch PR `#276923` (`R1`).
- **Status**:
  - `tools/lint.py --code`: PASS (`{"ok": true, "errors": []}`)
  - Lean `v4.33.1` kernel check: PASS (`EXIT_CODE=0`, zero warnings, standard axioms only: `[propext, Classical.choice, Quot.sound]`)
  - Independent reviewer audit: **`APPROVED`**

## Mathematical Idea
Introduces step matrix `M_k = !![1, k; 1, k + 1]` over `ZMod p` (`det M_k = 1`), full period product `A = M_p * ... * M_1`, and half-period product `B = M_q * ... * M_1` (`q = (p - 1) / 2 = 2m + 1` for `p = 4m + 3`):
- **`H1`**: For every prime `p ≡ 3 (mod 4)`, `A.trace = 0` over `ZMod p` (implying `A^2 = -I` via `det A = 1` and `sq_eq_neg_one`).
- **`H2`**: For every prime `p ≡ 3 (mod 4)`, `(B * A) 0 1 ≠ 0` over `ZMod p`.
- **`main`**: Proves `(a (p^2 - 1) : ZMod p) = (-1)^m * (B * A) 0 1`, so `p^2 ∣ a (p^2 - 1) → p ∣ a (p^2 - 1) → (B * A) 0 1 = 0`, contradicting `H2`.
*(Both hypotheses were computationally verified for all primes `p ≡ 3 (mod 4)` up to `20,000`.)*

## Files Included
- `reductions/oeis-a056921.R2.H2.R2.lean` — Ready-to-submit Lean 4 reduction file.
- `verification/A056921_R2_H2_R2_verify.lean` — Standalone verification mirror matching upstream definitions verbatim.
- `verification/lean_R2.log` — Raw Lean `v4.33.1` compiler output and `#print axioms` log.
- `SUBMISSION_README.md` — This file.

## How to Submit to LeftToSolve
1. Place `reductions/oeis-a056921.R2.H2.R2.lean` into `lefttosolve2/open-math-agents/reductions/`.
2. Check that no competing `R2` PR was opened/merged in the meantime.
3. Run `tools/oma.sh check oeis-a056921.R2.H2.R2` (or `tools/check.sh`) with full Mathlib context and open a PR.

## Verification Notes
- Full catalogue-mode `tools/lint.py` and monolithic `import Mathlib` compilation were not executed locally due to VM disk/API constraints; verification used `tools/lint.py --code` plus Lean `v4.33.1` with targeted cached `Mathlib.*` imports against verbatim upstream definitions.
