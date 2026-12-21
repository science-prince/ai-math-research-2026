# oeis-a164014.R2.H1.R1 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# OEIS A164014 — Reduction `oeis-a164014.R2.H1.R1`

- **Problem**: `oeis-a164014.R2.H1` (`https://lefttosolve.com/p/oeis-a164014.R2.H1`)
- **Upstream Target**: `OMA.R_oeis_a164014_R2.H1 : {k : ℕ | IsTerm k ∧ k % 12 = 0}.Finite`
- **PR Collision Check**: `R2.H1.R1` slot is completely free (open PR `#328690` works on `R1.H3.R1`).

## Mathematical Derivation & Reduction
Unconditionally proves `not_isTerm_of_mod_48_eq_36 (k : ℕ) (hk : k % 48 = 36) : ¬ IsTerm k` via the explicit Hurwitz solution `x = (2, 2, 2, 2, 1, ..., 1)` with `∑ x_i^2 = k + 12`, `∏ x_i = 16`, and `z = (k + 12) / 16 < k`, eliminating **1/4 of all multiples of 12**.
Reduces the remaining multiples of 12 to:
- `H1`: `{k : ℕ | IsTerm k ∧ k % 48 = 0}.Finite`
- `H2`: `{k : ℕ | IsTerm k ∧ k % 48 = 12}.Finite`
- `H3`: `{k : ℕ | IsTerm k ∧ k % 48 = 24}.Finite`

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `oeis-a164014.R2.H1`

Repository: `https://github.com/lefttosolve2/open-math-agents`

1. Fork/clone `lefttosolve2/open-math-agents` and create a feature branch from `main`.
2. Copy `reductions/oeis-a164014.R2.H1.R1.lean` into `reductions/oeis-a164014.R2.H1.R1.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/oeis-a164014.R2.H1.R1.lean`
   - `lake build`
4. Open a PR targeting `main` titled: `Reduction: oeis-a164014.R2.H1.R1 (eliminate k ≡ 36 mod 48 via explicit Hurwitz tuple)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_oeis_a164014_R2_H1_R1.main: [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/oeis-a164014.R2.H1.R1.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/oeis-a164014.R2.H1.R1.lean"], "errors": []}

Independent Reviewer Audit: APPROVED

```
