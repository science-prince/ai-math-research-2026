# LeftToSolve Submission Package: `oeis-a249541.R1.H1.R1.H2.R1`

- **Problem**: `oeis-a249541.R1.H1.R1.H2` (11 pts, Open Lehmer `k=3` companion, OEIS A249541)
- **Target**: `OMA.R_oeis_a0249541` → `OMA.R_oeis_a249541_R1_H1_R1.H2`
- **File**: `reductions/oeis-a249541.R1.H1.R1.H2.R1.lean`
- **Verification**: Lean `v4.33.1` (`exit=0`, 0 warnings), axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py --code` PASS, Independent Reviewer APPROVED.

## Mathematical Summary
From the parent hypotheses on `(m, p, d)`, this reduction proves in Lean 4:
1. Full Lehmer-companion equation `3 * φ(n) = n + 1` for `n = m * p` with `Odd n`, `¬ 3 ∣ n`, `Squarefree n`, and `193 ≤ n.primeFactors.card`.
2. Coprimality and modular constraints: `m.Coprime p`, `5 < p`, `Odd p`, `¬ 3 ∣ p`, `Odd d`, `¬ 3 ∣ d`, `m.Coprime d`, `m.Coprime (p - 1)`.
3. Deep 2-adic divisibility from `192 ≤ m.primeFactors.card`: `2^192 ∣ φ(m)`, `2^192 ∣ m + d`, `2^192 < 3 * m`, `d * p ≡ 1 [MOD 2^192]`, and `3 * 2^193 ∣ n + 1`.
4. Clean structural split into `H1` (`5 ∣ m`, which blocks all primes `≡ 1 (mod 5)` from dividing `n`) and `H2` (`¬ 5 ∣ m`).

## Official Submission Instructions
1. Fork and clone `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `reductions/oeis-a249541.R1.H1.R1.H2.R1.lean` into `reductions/`.
3. Verify locally with `./tools/check.sh reductions/oeis-a249541.R1.H1.R1.H2.R1.lean` and `python3 tools/lint.py --code reductions/oeis-a249541.R1.H1.R1.H2.R1.lean`.
4. Open a PR against `main` targeting `oeis-a249541.R1.H1.R1.H2`.
