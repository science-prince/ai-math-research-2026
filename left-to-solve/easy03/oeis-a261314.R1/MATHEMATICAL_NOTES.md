# Mathematical Derivation & Audit Report: `oeis-a261314`

## 1. Statement & Fidelity Audit
- `f(2m) = p_m` (m-th prime, 1-indexed) and `f(2m-1) = c_m` (m-th positive nonprime, A018252).
- `a(n) = f^[n] 34`. Target: `(Set.range a).Infinite`.
- Audited against OEIS A261314, A073846, A018252, Palomar Registry, Zenodo, arXiv, and GitHub: **Faithful**, **Unsolved elsewhere**, **No competing open PRs**.

## 2. Reduction (`R1`) & Proof of `H1`
- Since `f` maps even positive integers injectively to primes and odd positive integers injectively to positive nonprimes, `f` is injective on `{n : ℕ | 1 ≤ n}` and preserves `≥ 1`.
- By induction, `a(n) ≥ 1` for all `n`.
- If `a(i) = a(j)` with `i < j`, cancelling `f` iteratively `i` times via injectivity on `ℕ⁺` yields `a(0) = a(j - i)`, i.e. `a(j - i) = 34` with `j - i > 0`.
- Contrapositively, `H1` (injectivity + positivity) and `H2` (`∀ n > 0, a n ≠ 34`) imply `Function.Injective a`, hence `(Set.range a).Infinite`.
- `H1` is completely proved in `proofs/oeis-a261314.R1.H1.lean`; `H2` isolates the exact open non-return conjecture.

## 3. Computational Exploration Summary
- Independently verified `f` and exact inverse `f⁻¹` (`2π(y)` for prime `y`, `2(y-π(y))-1` for positive nonprime `y`).
- Extended the orbit of 34 to **229 consecutive distinct terms**, from `a(-135) = 162,808,625,212,787` to `a(93) = 8,657,519,881,308` (surpassing OEIS `a(86)` and prior desk note `a(-130)..a(88)`), ruling out any period `< 231`.
- Classified all finite cycles starting in `[1, 2000]`: 14 cycles containing 52 elements (all `≤ 317`). Every open orbit minimum is even (`f⁻¹(x) > x < f(x)` for even `x ≥ 10`).

## 4. Official Verification & Independent Audit
- `tools/check.sh reductions/oeis-a261314.R1.lean`: **ACCEPTED**, axioms `[propext, Classical.choice, Quot.sound]`.
- `tools/check.sh proofs/oeis-a261314.R1.H1.lean`: **ACCEPTED**, axioms `[propext, Classical.choice, Quot.sound]`.
- Independent Reviewer Subagent Audit: **PASS** on both files (zero loopholes, zero forbidden tokens, zero double-quote characters).
