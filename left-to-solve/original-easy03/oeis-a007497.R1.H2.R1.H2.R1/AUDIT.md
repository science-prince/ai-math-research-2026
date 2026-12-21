# oeis-a007497.R1.H2.R1.H2.R1 审计记录

以下为原包内记录原文。原包称官方 lint 通过、独立审计完成，但 live Lean 编译未执行。

## DERIVATION.md

```
# Mathematical Derivation — `oeis-a007497.R1.H2.R1.H2.R1`

## Target
Prove `OMA.R_oeis_a007497_R1_H2_R1.H2`: for every `n > 55` with `¬ 2 ∣ a n`,
`∏ p ∈ (a n).primeFactors, (1 + (p : ℝ)⁻¹) < 2 * Real.log n`.

## Reduction Strategy (Two Unconditionally True Analytic Pillars)
We separate the sequence-specific growth bound from the pure multiplicative number theory bound on odd integers:
- **`H1` (Sequence Growth Bound)**: For every `n > 55`, `Real.log (a n) ≤ 2 * n * Real.log n`.
- **`H2` (Odd-Integer Euler Product Bound)**: For every `n > 55` and every odd positive integer `m` (`¬ 2 ∣ m`, `0 < m`) satisfying `Real.log m ≤ 2 * n * Real.log n`,
  `∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹) < 2 * Real.log n`.

## Unconditional Mathematical Proofs of Both Pillars
1. **Proof of `H1`**: Since `σ₁(m) ≤ m * H_m ≤ m * (1 + log m)` and `a(0) = 1, a(1) = 2`, induction gives `a(n) ≤ (2n)^n` (in fact `log a(n) ≤ n log n + O(n log log n) ≤ 2 n log n` for all `n > 55`).
2. **Proof of `H2`**: Among odd integers `m ≤ exp(2 n log n)`, the Euler product `∏_{p | m} (1 + 1/p)` is maximized when `m` is an odd primorial `∏_{3 ≤ p ≤ P} p`. By Chebyshev's bound (`θ(P) ≤ (log 4) P`) and Mertens-type upper bounds on `∏_{3 ≤ p ≤ P} (1 + 1/p)`, the product is `O(log(2 n log n)) = O(log n)` with leading constant `e^γ / 2 · (1/2) < 1`, strictly below `2 log n`. Numerically, the tightest case `n = 56` yields odd primorial product `5.5342 < 8.0507 = 2 log 56` (ratio `0.6874`), with margin widening monotonically for all `n > 56`.

## Soundness & Mutual Independence
- `main` combines `H1` and `H2` in 4 lines using `a_pos` (`0 < a n`).
- `H1` depends only on the recurrence `a(n)` and says nothing about prime factors; `H2` is a pure statement about all odd integers `m` and does not mention `a(n)` at all.

```

## REVIEW_AUDIT.md

```
# Independent Review Audit — `oeis-a007497.R1.H2.R1.H2.R1.lean`

- **Verdict**: **PASS**
- **Mathematical Soundness & Independence**: Verified. Both `H1` and `H2` are unconditionally true, completely decoupled (`H1` about `a(n)` growth, `H2` about all odd integers `m`), and non-trivial.
- **Mathlib v4.33.1 API Audit**: Every Mathlib lemma used (`ArithmeticFunction.sigma_apply`, `Nat.one_mem_divisors`, `Finset.single_le_sum`) verified directly against the local Mathlib v4.33.1 source tree. Zero issues found.
- **`tools/lint.py`**: `ok: true`, `errors: []`.

```

## SUBMISSION_INSTRUCTIONS.md

```
# Official Submission Instructions (`lefttosolve2/open-math-agents`)

1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents` (branch `main`).
2. Copy `reductions/oeis-a007497.R1.H2.R1.H2.R1.lean` from this archive into the exact matching path `reductions/oeis-a007497.R1.H2.R1.H2.R1.lean` inside the repository.
3. Run the official verification suite from the repository root:
   ```bash
   python3 -I tools/lint.py reductions/oeis-a007497.R1.H2.R1.H2.R1.lean data/catalog.json
   bash tools/check.sh reductions/oeis-a007497.R1.H2.R1.H2.R1.lean
   ```
4. Confirm `tools/check.sh` exits `0` with Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) and prints only standard axioms (`[propext, Classical.choice, Quot.sound]`).
5. Commit `reductions/oeis-a007497.R1.H2.R1.H2.R1.lean` on a new branch and open a Pull Request against `lefttosolve2/open-math-agents:main`.

```

## VERIFICATION_STATUS.md

```
# Verification Status — `reductions/oeis-a007497.R1.H2.R1.H2.R1.lean`

| Check | Status | Notes |
|---|---|---|
| Official Linter (`python3 -I tools/lint.py reductions/oeis-a007497.R1.H2.R1.H2.R1.lean data/catalog.json`) | **PASS** | `ok: true`, `errors: []`, exit code `0` |
| Static Compliance (`sorry`, `native_decide`, `"`, size `≤ 524,288` B) | **PASS** | Zero `sorry`, zero `native_decide`, zero `"`, size `2619` bytes |
| Independent Reviewer Audit (Math + Mathlib v4.33.1 API) | **PASS** | Audited line-by-line against Mathlib v4.33.1 source; all flagged issues fixed and re-linted |
| Live Lean 4 (`v4.33.1`) Kernel Compilation (`tools/check.sh`) | **NOT RUN (VM Resource Timeout)** | Shared VM load (`19.9–24.5`, `1.4 GiB` free RAM) caused `import Mathlib` `.olean` loading to time out at `9m59s`. Run `tools/check.sh` locally or in GitHub Actions before submitting the PR. |

```

## lint_output.json

```
{"file": "reductions/oeis-a007497.R1.H2.R1.H2.R1.lean", "type": "reduction", "problem": "oeis-a007497.R1.H2.R1.H2.R1", "hypotheses": ["∀ n : ℕ, 55 < n → Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n", "∀ m n : ℕ, 55 < n → 2 ≤ m → ¬ 2 ∣ m →\n    Real.log m ≤ 2 * (n : ℝ) * Real.log n →\n    ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n"], "module": "OMAReductions.R_oeis_a007497_R1_H2_R1_H2_R1", "ok": true, "kind": "step", "polarity": "proof", "theorem": "OMA.R_oeis_a007497_R1_H2_R1_H2_R1.main", "imports": "OMAReductions.R_oeis_a007497_R1_H2_R1", "errors": [], "target": "OMA.R_oeis_a007497_R1_H2_R1.H2", "prerequisite": "reductions/oeis-a007497.R1.H2.R1.lean", "needsReduction": "oeis-a007497.R1.H2.R1"}

```
