# LeftToSolve Submission Package — `oeis-a246052.R1.H2.R1`

## 1. Official Submission Instructions (`lefttosolve2/open-math-agents`)
- **Problem ID**: `oeis-a246052.R1.H2` (14 points, Open)
- **Official Problem Page**: https://lefttosolve.com/p/oeis-a246052.R1.H2
- **Target Path in Repository**: `reductions/oeis-a246052.R1.H2.R1.lean`
- **Target Theorem**: `OMA.R_oeis_a246052_R1_H2_R1.main : H1 → H2 → OMA.R_oeis_a246052_R1.H2`
- **PR Title (if submitting via GitHub PR)**: `Reduction: oeis-a246052.R1.H2.R1 (von Staudt-Clausen + FLT p > 2n+1 & Mersenne vs irregular-Bernoulli split)`
- **Verification Checklist**:
  - Lean 4 version: `v4.33.1` (Mathlib precompiled environment)
  - Kernel compilation: `EXIT=0` (0 errors, 0 warnings)
  - Axiom audit: `'OMA.R_oeis_a246052_R1_H2_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - Official linter (`python3 tools/lint.py --code reductions/oeis-a246052.R1.H2.R1.lean`): `{"ok": true, "errors": []}`
  - Forbidden tokens (`sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`): None.
  - Independent Reviewer Audit: **APPROVED** (0 defects; exact character-for-character match against upstream `R_oeis_a246052_R1.H2` confirmed).

## 2. Mathematical Derivation & Reduction Architecture
In `OMA.R_oeis_a246052_R1.H2`, we are given `n ≥ 2`, `0 < k < n`, and `2*n < p` where `p = A240978 n` is the largest prime factor of `A246053 n = (r((n+1)/2) * r(n/2) / r(n)).den`, and must prove:
  `|B_{2n} * (4^n - 2)|_p < |B_{2(n-k)} * (4^{n-k} - 2)|_p * |B_{2k} * (4^k - 2)|_p`.

In `reductions/oeis-a246052.R1.H2.R1.lean`, we prove unconditionally in Lean 4:
1. **`A240978_prime_and_dvd`**: Since `0 < 2*n < p`, `(A246053 n).primeFactors` is nonempty and attains its supremum at `p`, so `p.Prime` and `p ∣ A246053 n`.
2. **`A240978_ne_two_n_add_one` (Strict Boundary Exclusion `p ≠ 2n + 1`, hence `2n + 1 < p`)**:
   - If `p = 2n + 1`, then by **von Staudt–Clausen** (`Bernoulli.vonStaudt_clausen`), `|B_{2n}|_p = p`, while for `i = (n+1)/2` and `i = n/2` we have `2i < p - 1`, so `|B_{2i}|_p ≤ 1` and `|r(i)|_p ≤ 1`.
   - By **Fermat's Little Theorem** (`ZMod.pow_card_sub_one_eq_one`), `2^(p-1) = 2^(2n) ≡ 1 (mod p)` forces `p ∤ 2^(2n-1) - 1`, so `|4^n - 2|_p = |2^(2n-1) - 1|_p = 1`, giving `|r(n)|_p = p`.
   - Hence `|r((n+1)/2) * r(n/2) / r(n)|_p ≤ 1/p < 1`, contradicting `p ∣ A246053 n` (which forces `|q|_p > 1`).
   - Therefore `2n + 1 < p` holds strictly!
3. **`padicNorm_four_pow_sub_two_eq`**: Since `p` is odd, `|4^i - 2|_p = |2 * (2^(2i-1) - 1)|_p = |2^(2i-1) - 1|_p`.
4. **Clean Arithmetic Decomposition (`H1` vs `H2`)**:
   - **`H1` (Mersenne-factor branch)**: `2n + 1 < p`, `p.Prime`, and `p ∣ 2^(2n-1) - 1`.
   - **`H2` (Irregular-Bernoulli branch)**: `2n + 1 < p`, `p.Prime`, and `¬ (p ∣ 2^(2n-1) - 1)` — here `|2^(2n-1) - 1|_p = 1` cancels completely from the LHS, leaving `|B_{2n}|_p < |B_{2(n-k)}|_p * |2^(2(n-k)-1)-1|_p * |B_{2k}|_p * |2^(2k-1)-1|_p`.

## 3. Contents of This Package
- `reductions/oeis-a246052.R1.H2.R1.lean` — Verified Lean 4 reduction file
- `SUBMISSION_README.md` — Official submission instructions & mathematical derivation
- `VERIFICATION_LOG.txt` — Raw Lean 4.33.1 compile, `#print axioms`, `lint.py`, and Independent Reviewer audit report
