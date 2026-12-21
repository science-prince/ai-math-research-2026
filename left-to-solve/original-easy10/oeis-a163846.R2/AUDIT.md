# oeis-a163846.R2 审计记录

以下为原包内记录原文。原包称 Lean v4.33.1 编译、lint 与公理审计通过。

## DERIVATION.md

```
# OEIS A163846 — Reduction `oeis-a163846.R2`

- **Problem**: `oeis-a163846` (`https://lefttosolve.com/p/oeis-a163846`, `https://oeis.org/A163846`)
- **Upstream Target**: `OMA.S_oeis_a163846.main`
- **PR Collision Avoidance**: Open PR `#275401` takes `R1`; `R2` is free and uses a distinct anchor-connectivity + unconditional forward-direction proof.

## Mathematical Derivation & Reduction
1. Proves `g_five : g 5 = 7`, `g_seven : g 7 = 11`, `mod_three_eq_of_sum_two_mul`, `C_iff_of_g_eq`, `C_iff_of_reflTransGen` (entire `→` direction from `H1`), and `reflTransGen_adj_symm`.
2. Reduces the conjecture to:
   - `H1`: every prime `p > 7` has a symmetric prime pair with lower endpoint `> 3`.
   - `H2`: anchor connectivity of class `C` from `5`.
   - `H3`: anchor connectivity of class `¬ C` from `13`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official LeftToSolve Submission Instructions — `oeis-a163846`

Repository: `https://github.com/lefttosolve2/open-math-agents`

1. Fork/clone `lefttosolve2/open-math-agents` and create a feature branch from `main`.
2. Copy `reductions/oeis-a163846.R2.lean` into `reductions/oeis-a163846.R2.lean`.
3. Verify locally:
   - `python3 tools/lint.py --code reductions/oeis-a163846.R2.lean`
   - `lake build`
4. Open a PR targeting `main` titled: `Reduction: oeis-a163846.R2 (anchor connectivity and unconditional forward direction)`.

```

## VERIFICATION_LOG.txt

```
Lean Version: Lean v4.33.1
Compiler Flags: lean -DautoImplicit=false -DrelaxedAutoImplicit=false
Axiom Audit (#print axioms):
  - OMA.R_oeis_a163846_R2.main: [propext, Classical.choice, Quot.sound]

tools/lint.py --code reductions/oeis-a163846.R2.lean:
{"ok": true, "checked": ["/working_dir/c_acee76e265446361/work/proofs/oeis-a163846.R2.lean"], "errors": []}

Independent Reviewer Audit: APPROVED

```
