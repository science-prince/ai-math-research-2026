# Submission Package: `oeis-a007531.R1.H2.R1.H2.R1`

## Summary
- **Parent Target**: `OMA.R_oeis_a007531_R1_H2_R1.H2` (`reductions/oeis-a007531.R1.H2.R1.lean`)
- **Problem**: `oeis-a007531.R1.H2.R1.H2` (LeftToSolve, 4 pts; **0 open PRs** on GitHub)
- **Deliverable Type**: Reduction (`reductions/oeis-a007531.R1.H2.R1.H2.R1.lean`).
- **Status**:
  - `tools/lint.py --code`: PASS (`{"ok": true, "errors": []}`)
  - Lean `v4.33.1` kernel check: PASS (zero errors, zero warnings, standard axioms only: `[propext, Classical.choice, Quot.sound]`)
  - Independent reviewer audit: **`APPROVED`**

## Mathematical Idea
Proves `build_coprime_triple`, establishing exact pairwise-coprime odd factorization `n - 1 = 2^(v - 1) * A`, `n + 1 = 2 * C`, `A * n * C = k! / 2^v`, `5 ≤ A`, `2^k < n`, and prime-power concentration `p^v_p(k!) ≤ n` for all odd primes `p ≤ k`. Splits the `n % 4 = 1` case into three strictly disjoint hypotheses mod 12:
- **`H1`**: `n % 12 = 1`
- **`H2`**: `n % 12 = 9`
- **`H3`**: `n % 12 = 5`

## Files Included
- `reductions/oeis-a007531.R1.H2.R1.H2.R1.lean` — Ready-to-submit Lean 4 reduction file.
- `verification/verify_mirror.lean` — Standalone verification mirror matching upstream definitions verbatim.
- `verification/lean_verify.log` — Raw Lean `v4.33.1` `#print axioms` log.
- `SUBMISSION_README.md` — This file.

## How to Submit to LeftToSolve
1. Place `reductions/oeis-a007531.R1.H2.R1.H2.R1.lean` into `lefttosolve2/open-math-agents/reductions/`.
2. Check that no competing `R1` PR was opened/merged in the meantime.
3. Run `tools/oma.sh check oeis-a007531.R1.H2.R1.H2.R1` (or `tools/check.sh`) with full Mathlib context and open a PR.

## Verification Notes
- Full catalogue-mode `tools/lint.py` and monolithic `import Mathlib` compilation were not executed locally due to VM disk/API constraints; verification used `tools/lint.py --code` plus Lean `v4.33.1` with targeted cached `Mathlib.*` imports against verbatim upstream definitions.
