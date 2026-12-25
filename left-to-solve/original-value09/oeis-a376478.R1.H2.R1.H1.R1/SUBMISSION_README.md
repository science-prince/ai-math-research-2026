# LeftToSolve Submission: `oeis-a376478.R1.H2.R1.H1.R1`

- **Target Problem**: `oeis-a376478.R1.H2.R1.H1` (step, 5 pts)
- **Reduction File**: `reductions/oeis-a376478.R1.H2.R1.H1.R1.lean`
- **Lean Toolchain**: `v4.33.1` (0 errors, 0 warnings)
- **Axioms Audit**: `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Official Linter (`tools/lint.py --code`)**: `{"ok": true, "errors": []}`
- **Independent Reviewer Audit**: APPROVED

## Summary of Unconditional Progress
- Proved `not_three_dvd_sigma` (`3 ∤ σ 1 m`) and `even_factorization_of_mod_three_eq_two` (every prime `p ∣ m` with `p % 3 = 2` has even exponent in `m`).
- Proved `prod_pred_mul_sigma_lt` and `omega_three_structure`: for `ω(m) = 3`, forces `5 ∈ m.primeFactors`, `7 ∈ m.primeFactors`, and `∀ r ∈ m.primeFactors, r ≤ 31`.
- Split cleanly into `H1` (sharply constrained `ω(m) = 3`) and `H2` (`4 ≤ ω(m)`), both carrying the mod-3 even-exponent invariant.

## Official Submission Instructions
1. Fork/clone `https://github.com/lefttosolve2/open-math-agents`.
2. Place `oeis-a376478.R1.H2.R1.H1.R1.lean` at `reductions/oeis-a376478.R1.H2.R1.H1.R1.lean`.
3. Run `python3 tools/lint.py --code reductions/oeis-a376478.R1.H2.R1.H1.R1.lean` and `./tools/check.sh`.
4. Open a PR to `main` following the repository template.
