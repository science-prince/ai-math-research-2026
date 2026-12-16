# Mathematical Derivation: `oeis-a349576.R2` and `oeis-a349576.R2.H1`

## Problem Statement
Prove that `a(1) = 1, a(2) = 5, a(n) = (a(n-1) + a(n-2)) / gcd(a(n-1), a(n-2)) + 1` is not eventually periodic (`OMA.S_oeis_a349576.main`).

## Verified Results
1. **Reduction `reductions/oeis-a349576.R2.lean`**:
   - Proves the exact unconditional `mod 4` 3-cycle invariant on `pair n`: `(1, 1) -> (1, 3) -> (3, 1) -> (1, 1) (mod 4)` for all `n : ℕ` (since every `gcd` is odd, division preserves `0 mod 4` and `2 mod 4`).
   - Proves `a n % 4 = if (n - 1) % 3 = 2 then 3 else 1` for `n ≥ 1`, unconditionally forcing `3 ∣ p` for any eventual period `p > 0`.
   - Decomposes `OMA.S_oeis_a349576.main` into:
     - `H1`: no eventual multiple-of-3 period with eventually coprime tail (`∀ n ≥ N, gcd = 1`).
     - `H2`: no eventual multiple-of-3 period with infinitely many nontrivial gcds (`∀ M, ∃ n ≥ M, 1 < gcd`).
2. **Proof `proofs/oeis-a349576.R2.H1.lean`**:
   - Proves `H1` unconditionally: if `gcd = 1` for all `n ≥ N`, then `a` is strictly increasing on `k ≥ N + 2`, contradicting `a (N + 2 + p) = a (N + 2)` for `p > 0`.
3. **Computational Verification**:
   - Verified in C++ + GMP through `n = 100,000` (20,756 decimal digits): 0 cycles, 356 total nontrivial gcds, last nontrivial gcd at `n = 1788` (`g = 5`).

## Verification & Audit
- Official `tools/check.sh`: BOTH `R2` and `R2.H1` returned `verdict: "accepted"`, axioms `[propext, Classical.choice, Quot.sound]`.
- Independent Reviewer Audit: **PASS** for both files (0 competing open PRs).
