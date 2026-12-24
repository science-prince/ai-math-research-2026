# Submission Package: `oeis-a214625.R1.H2.R3`

## Summary
- **Parent Target**: `OMA.R_oeis_a214625_R1.H2` (`reductions/oeis-a214625.R1.lean`: `∀ n : ℕ, 100 < n → 2 ≤ n → ∃ i : ℕ, fdCount (g^[i] n) = 1`)
- **Problem**: `oeis-a214625.R1.H2` (LeftToSolve, 14 pts)
- **Deliverable Type**: Reduction (`reductions/oeis-a214625.R1.H2.R3.lean`), named `R3` to avoid conflicts with open PRs `#295015` (`R1`) and `#337122` (`R2`).
- **Status**:
  - `tools/lint.py --code`: PASS (`{"ok": true, "errors": []}`)
  - Lean `v4.33.1` kernel check: PASS (`EXIT_CODE=0`, standard axioms only: `[propext, Classical.choice, Quot.sound]`)
  - Independent reviewer audit: **`APPROVED`**

## Mathematical Idea
Proves `1 ≤ fdCount n` for all `2 ≤ n` (via `Nat.minFac n`), discharges `fdCount n = 1` immediately with `i = 0`, and partitions `n > 100` into three strictly disjoint hypotheses by initial Fermi-Dirac factor count `k = fdCount n`:
- **`H1`**: `fdCount n = 2` (initial step `+1`)
- **`H2`**: `fdCount n = 3` (initial step `+2`, parity-preserving)
- **`H3`**: `4 ≤ fdCount n` (initial step `≥ +3`)
*(Computational scan over `n = 2..200,000` found `0` unresolved orbits; max stopping time `a(103321) = 110`.)*

## Files Included
- `reductions/oeis-a214625.R1.H2.R3.lean` — Ready-to-submit Lean 4 reduction file.
- `verification/A214625_R1_H2_R3_standalone.lean` — Standalone verification mirror matching upstream definitions verbatim.
- `verification/lean_R3.log` — Raw Lean `v4.33.1` compiler output and `#print axioms` log.
- `SUBMISSION_README.md` — This file.

## How to Submit to LeftToSolve
1. Place `reductions/oeis-a214625.R1.H2.R3.lean` into `lefttosolve2/open-math-agents/reductions/`.
2. Check that no competing `R3` PR was opened/merged in the meantime.
3. Run `tools/oma.sh check oeis-a214625.R1.H2.R3` (or `tools/check.sh`) with full Mathlib context and open a PR.

## Verification Notes
- Full catalogue-mode `tools/lint.py` and monolithic `import Mathlib` compilation were not executed locally due to VM disk/API constraints; verification used `tools/lint.py --code` plus Lean `v4.33.1` with targeted cached `Mathlib.*` imports against verbatim upstream definitions.
