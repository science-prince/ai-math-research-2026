# LeftToSolve Complete Proof Package: `oeis-a070931.R1.H1.R2.H2`

- **Problem**: `oeis-a070931.R1.H1.R2.H2` (2 pts, Open step of `R_oeis_a070931_R1_H1_R2`)
- **Type**: **Complete Proof** (`proofs/oeis-a070931.R1.H1.R2.H2.lean`)
- **Target**: `OMA.R_oeis_a070931_R1_H1_R2.H2`
- **Verification**: Lean `v4.33.1` (`exit=0`, 0 warnings), axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py --code` PASS, Independent Reviewer APPROVED.

## Mathematical Summary
For any odd `u ≥ 11`, we factor `u^3 + 8 = (u + 2) * q` where `q = (u - 1)^2 + 3`.
Since `u` is odd, `u - 1 = 2t` is even, so `q = 4t^2 + 3 ≡ 3 (mod 4)`.
By strong induction (`exists_prime_dvd_mod4_eq_three`), every natural number `n ≡ 3 (mod 4)` has a prime divisor `p ≡ 3 (mod 4)`.
Applying this to `q ∣ u^3 + 8` produces a prime `p ∣ u^3 + 8` with `p % 4 = 3`, directly contradicting the hypothesis `p = 2 ∨ p % 4 = 1`.

## Official Submission Instructions
1. Fork and clone `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `proofs/oeis-a070931.R1.H1.R2.H2.lean` into `proofs/`.
3. Verify locally with `./tools/check.sh proofs/oeis-a070931.R1.H1.R2.H2.lean` and `python3 tools/lint.py proofs/oeis-a070931.R1.H1.R2.H2.lean`.
4. Open a PR against `main` proving `oeis-a070931.R1.H1.R2.H2`.
