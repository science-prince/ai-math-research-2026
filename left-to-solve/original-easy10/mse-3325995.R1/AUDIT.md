# mse-3325995.R1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# MSE 3325995 — Reduction `mse-3325995.R1`

- **Problem**: `mse-3325995` (`https://lefttosolve.com/p/mse-3325995`, `https://math.stackexchange.com/questions/3325995/is-there-a-integer-that-makes-e-pi-sqrtn-closer-to-an-integer-than-163`)
- **Upstream Target**: `OMA.S_mse_3325995.main`
- **PR Collision Check**: `R1` slot is completely free.

## Mathematical Derivation & Reduction
Uses Mathlib's `round_le` to prove `distToInt_le_abs` and `distToInt_pos_of_not_int`, completely stripping `distToInt` and `round` from both child subgoals:
- `H1`: `∀ k : ℤ, Real.exp (Real.pi * Real.sqrt 163) ≠ (k : ℝ)` (non-integrality of Ramanujan's constant).
- `H2`: `∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ |Real.exp (Real.pi * Real.sqrt (n : ℝ)) - (k : ℝ)| < ε`.
Note from Independent Reviewer: `H2` is strictly stronger than needed (exhibiting a single `n > 0` beating `distToInt(e^(π√163)) ≈ 7.5e-13` would suffice).

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `mse-3325995`

Repository: `https://github.com/lefttosolve2/open-math-agents`

1. Fork/clone `lefttosolve2/open-math-agents` and create a feature branch from `main`.
2. Copy `reductions/mse-3325995.R1.lean` into `reductions/mse-3325995.R1.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/mse-3325995.R1.lean`
   - `lake build`
4. Open a PR targeting `main` titled: `Reduction: mse-3325995.R1 (eliminate distToInt and round)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_mse_3325995_R1.main: [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/mse-3325995.R1.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/mse-3325995.R1.lean"], "errors": []}

Independent Reviewer Audit: APPROVED

```
