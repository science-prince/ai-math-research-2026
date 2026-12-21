# oeis-a007497.R1.H1.R1.H2.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过、独立审计完成，但 live Lean 编译未执行。

## DERIVATION.md

```
# Mathematical Derivation — `oeis-a007497.R1.H1.R1.H2.R1`

## Target
Prove `OMA.R_oeis_a007497_R1_H1_R1.H2`: for every `n > 55` with `¬ 2 ∣ a n`,
`(1 / 2) * Real.log n < ∏ p ∈ (a n).primeFactors, (1 + (p : ℝ)⁻¹)`.

## Reduction Strategy (Two Mutually Independent Structural Cases)
For `n ≥ 2`, `a n = σ₁(a (n - 1))` where `a (n - 1) > 0`. By multiplicativity of the sum-of-divisors function `σ₁`,
`σ₁(m) = ∏_{p ∈ m.primeFactors} σ₁(p^{v_p(m)})`.
For `p = 2`, `σ₁(2^e) = 2^{e+1} - 1` is always odd. For an odd prime `p`, `σ₁(p^e) = ∑_{i=0}^e p^i ≡ e + 1 (mod 2)`, which is odd if and only if `e = v_p(m)` is even.
Therefore, `¬ 2 ∣ σ₁(m)` holds if and only if every odd prime exponent `v_p(m)` is even, which is equivalent to:
- **Case 1 (`H1`)**: `v_2(a (n - 1))` is even, so `a (n - 1) = k^2` for some `k > 0`.
- **Case 2 (`H2`)**: `v_2(a (n - 1))` is odd, so `a (n - 1) = 2 * k^2` for some `k > 0`.

## Soundness & Mutual Independence
- The Lean file proves `odd_sigma_imp_sq_or_two_mul_sq` in full generality using Mathlib's `ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul` and `Nat.prod_factorization_pow_eq_self`.
- The sets `{k^2 : k > 0}` and `{2 * k^2 : k > 0}` are strictly disjoint (`v_2` even vs. odd), so `H1` and `H2` partition the odd-`a n` indices into two genuinely independent structural subproblems.

```

## REVIEW_AUDIT.md

```
# Independent Review Audit — `oeis-a007497.R1.H1.R1.H2.R1.lean`

- **Verdict**: **PASS**
- **Mathematical Soundness & Independence**: Verified. `{k^2 : k > 0}` and `{2k^2 : k > 0}` are strictly disjoint; `odd_sigma_imp_sq_or_two_mul_sq` cleanly discharges the parity characterization of `σ₁(m)`.
- **Mathlib v4.33.1 API Audit**: All Mathlib lemmas (`ArithmeticFunction.sigma_apply`, `ArithmeticFunction.sigma_one_apply_prime_pow`, `ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul`, `Nat.support_factorization`, `Nat.prod_factorization_pow_eq_self`, `Finset.mul_prod_erase`, etc.) verified directly against the local Mathlib v4.33.1 source tree. Zero issues found.
- **`tools/lint.py`**: `ok: true`, `errors: []`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents` (branch `main`).
2. Copy `reductions/oeis-a007497.R1.H1.R1.H2.R1.lean` from this archive into the exact matching path `reductions/oeis-a007497.R1.H1.R1.H2.R1.lean` inside the repository.
3. Run the official verification suite from the repository root:
   ```bash
   python3 -I tools/lint.py reductions/oeis-a007497.R1.H1.R1.H2.R1.lean data/catalog.json
   bash tools/check.sh reductions/oeis-a007497.R1.H1.R1.H2.R1.lean
   ```
4. Confirm `tools/check.sh` exits `0` with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) and prints only standard axioms (`[propext, Classical.choice, Quot.sound]`).
5. Commit `reductions/oeis-a007497.R1.H1.R1.H2.R1.lean` on a new branch and open a Pull Request against `lefttosolve2/open-math-agents:main`.

```

## VERIFICATION_STATUS.md

```
# Verification Status — `reductions/oeis-a007497.R1.H1.R1.H2.R1.lean`

| Check | Status | Notes |
|---|---|---|
| Official Linter (`python3 -I tools/lint.py reductions/oeis-a007497.R1.H1.R1.H2.R1.lean data/catalog.json`) | **PASS** | `ok: true`, `errors: []`, exit code `0` |
| Static Compliance (`sorry`, `native_decide`, `"`, size `≤ 524,288` B) | **PASS** | Zero `sorry`, zero `native_decide`, zero `"`, size `5188` bytes |
| Independent Reviewer Audit (Math + Mathlib v4.33.1 API) | **PASS** | Audited line-by-line against Mathlib v4.33.1 source; all flagged issues fixed and re-linted |
| Live Lean 4 (`v4.33.1`) Kernel Compilation (`tools/check.sh`) | **NOT RUN (VM Resource Timeout)** | Shared VM load (`19.9–24.5`, `1.4 GiB` free RAM) caused `import Mathlib` `.olean` loading to time out at `9m59s`. Run `tools/check.sh` locally or in GitHub Actions before submitting the PR. |

```

## lint_output.json

```
{"file": "reductions/oeis-a007497.R1.H1.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a007497.R1.H1.R1.H2.R1", "hypotheses": ["∀ n k : ℕ, 55 < n → 0 < k → a (n - 1) = k ^ 2 →\n    (1 / 2 : ℝ) * Real.log n <\n      ∏ p ∈ (ArithmeticFunction.sigma 1 (k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)", "∀ n k : ℕ, 55 < n → 0 < k → a (n - 1) = 2 * k ^ 2 →\n    (1 / 2 : ℝ) * Real.log n <\n      ∏ p ∈ (ArithmeticFunction.sigma 1 (2 * k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)"], "module": "OMAReductions.R_oeis_a007497_R1_H1_R1_H2_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a007497_R1_H1_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a007497_R1_H1_R1", "errors": [], "target": "OMA.R_oeis_a007497_R1_H1_R1.H2", "prerequisite": "reductions/oeis-a007497.R1.H1.R1.lean", "needsReduction": "oeis-a007497.R1.H1.R1"}

```
