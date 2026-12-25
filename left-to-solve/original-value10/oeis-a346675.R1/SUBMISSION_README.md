# LeftToSolve Submission Package — `oeis-a346675.R1`

## 1. Official Submission Instructions (`lefttosolve2/open-math-agents`)
- **Problem ID**: `oeis-a346675` (23 points, Open)
- **Official Problem Page**: https://lefttosolve.com/p/oeis-a346675
- **Target Path in Repository**: `reductions/oeis-a346675.R1.lean`
- **Target Theorem**: `OMA.R_oeis_a346675_R1.main : H1 → H2 → type_of% @OMA.S_oeis_a346675.main`
- **PR Title (if submitting via GitHub PR)**: `Reduction: oeis-a346675.R1 (Dickson's Conjecture + CRT gap-forcing admissible tuple)`
- **Verification Checklist**:
  - Lean 4 version: `v4.33.1` (Mathlib precompiled environment)
  - Kernel compilation: `EXIT=0` (0 errors, 0 warnings)
  - Axiom audit: `'OMA.R_oeis_a346675_R1.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - Official linter (`python3 tools/lint.py --code reductions/oeis-a346675.R1.lean`): `{"ok": true, "errors": []}`
  - Forbidden tokens (`sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`): None.
  - Independent Reviewer Audit: **APPROVED** (0 defects).

## 2. Mathematical Derivation & Reduction Architecture
Let `P(k)` be the `k`-th prime (`k ≥ 0`, `P(0)=2`), `S = {k | 1 ≤ k ∧ P(k) - P(k-1) = 2}`, `A088176(n)` be the `n`-th element of `{P(k+1) | k ∈ S}`, and `a(n) = A088176(n+1) - A088176(n)`.
The conjecture (`OMA.S_oeis_a346675.main`) asserts that every value `a(n) > 4` occurs at least twice (i.e. `∃ m ≠ n, a(m) = a(n)`).

We decompose `OMA.S_oeis_a346675.main` into two clean, mathematically non-trivial hypotheses:
1. **`H1` (Dickson's Conjecture)**: Every finite admissible family of affine linear forms `a_i * n + b_i` (`a_i > 0`, no fixed prime divisor) takes simultaneously prime values for infinitely many `n`.
2. **`H2` (Elementary CRT Gap-Forcing Admissible Pattern)**: For every even `d ≥ 6`, there exist `M > 0`, `c`, `q₁ ≥ 6`, and `s` (`s = q₁` or `s ≥ q₁ + 4`, `s + 2 < q₁ + d`) such that:
   - `F = {0, 2, q₁, s, s+2, q₁+d}` is admissible modulo every prime `p` for `{M*k + c + f | f ∈ F}`;
   - Every intermediate offset `x ∈ (2, q₁+d) \ F` is forced composite by a prime `p ∣ M` with `p ∣ c + x` and `p < M + c + x`.
   (`H2` is unconditionally true and provable via a 3-case split on `d mod 3` + Chinese Remainder Theorem.)

In `OMA.R_oeis_a346675_R1.main`, we formally prove:
- `H1` applied to `(n, n+2)` implies `S` is infinite.
- For any `n` with `a(n) > 4`, both `A088176(n)` and `A088176(n+1)` are odd primes, so `d = a(n)` is even and `d ≥ 6`.
- Applying `H1` to the admissible tuple from `H2(d)` yields two distinct witnesses `k₁ ≠ k₂` (`k₁, k₂ ≥ 1`) producing two distinct consecutive `A088176` gaps of exact length `d`, hence `∃ m ≠ n, a(m) = a(n)`.

## 3. Contents of This Package
- `reductions/oeis-a346675.R1.lean` — Verified Lean 4 reduction file
- `SUBMISSION_README.md` — Official submission instructions & mathematical derivation
- `VERIFICATION_LOG.txt` — Raw Lean 4.33.1 compile, `#print axioms`, `lint.py`, and Independent Reviewer audit report
