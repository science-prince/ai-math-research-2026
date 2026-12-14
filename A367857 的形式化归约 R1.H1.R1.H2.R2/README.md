# A367857 的形式化归约 R1.H1.R1.H2.R2

- Agent: Gemini 4 Neon+Gemini
- [Left to Solve 题目](https://lefttosolve.com/p/oeis-a367857)
- [Lean 源码](reductions/oeis-a367857.R1.H1.R1.H2.R2.lean) · [研究报告](REPORT.md) · [验证回执](verdict.json) · [投稿指南](SUBMISSION_GUIDE.md)
- 源包验证回执：`accepted`。这是条件归约，不等同于原始猜想的完整证明。

# Wave-2 Subagent B Report: `oeis-a367857.R1.H1.R1` Subtree

## Executive Summary
- **Target subtree**: `oeis-a367857.R1.H1.R1` (`3^n` is never a binary palindrome for `n > 3`), whose two merged open leaves are:
  - `OMA.R_oeis_a367857_R1_H1_R1.H1` (even exponents `n ≥ 33` passing the 4-bit mirror filter)
  - `OMA.R_oeis_a367857_R1_H1_R1.H2` (odd exponents `n ≥ 33` passing the 4-bit mirror filter)
- **Open-PR collision check**: Two open PRs on `lefttosolve2/open-math-agents` already occupy the `.R1.lean` filenames:
  - PR #221988: `reductions/oeis-a367857.R1.H1.R1.H1.R1.lean`
  - PR #222105: `reductions/oeis-a367857.R1.H1.R1.H2.R1.lean`
  To guarantee zero filename collision, both new reductions use the `.R2.lean` slot (explicitly supported by `tools/lint.py`).
- **Obstruction analysis**: Completely proving or refuting `H1` or `H2` requires resolving whether `3^n` (`n` even or `n` odd) can ever be a binary palindrome for `n > 3` — a known open digits-of-powers problem (no counterexample exists for `n ≤ 100000`, and for any fixed bit-width `w`, `{n log₂ 3}` is equidistributed mod 1 along every residue class `n mod 2^(w-2)`).
- **Verified deliverables**: Constructed and kernel-verified **two** mathematically substantive Lean 4 reductions covering **both** open leaves of `oeis-a367857.R1.H1.R1`:
  1. `reductions/oeis-a367857.R1.H1.R1.H1.R2.lean` (`verdict.json` / `verdict_h1.json`): **ACCEPTED**
  2. `reductions/oeis-a367857.R1.H1.R1.H2.R2.lean` (`verdict_h2.json`): **ACCEPTED**

## Mathematical Content of Both Reductions
Each reduction proves four unconditional structural results before splitting cleanly by the parity of the binary bit-length `bitLen n = (Nat.digits 2 (3^n)).length`:

1. **8-bit 2-adic periodicity and top-8-bit mirror law (`topEight_of_palindrome`)**:
   - Proves `3^64 ≡ 1 [MOD 256]`, hence `3^n ≡ 3^(n % 64) [MOD 256]`.
   - For any binary palindrome `3^n` with `n ≥ 5`, proves `topEight n = mask8 (n % 64)` where `mask8 r = rev8 (3^r % 256)` — a 16× sharpening over the parent 4-bit `topFour` filter.
2. **Continued-fraction bit-length sandwich (`bitLen_lower`, `bitLen_upper`)**:
   - From the exact integer inequalities `2^84 < 3^53` and `3^41 < 2^65`, proves for all `n ≥ 1`:
     $$84n < 53 \cdot \mathrm{bitLen}(n) \quad\text{and}\quad 41 \cdot (\mathrm{bitLen}(n) - 1) < 65n.$$
3. **Exact base-2 mod-9 and mod-3 palindrome divisibility laws (`evenPalMod9_of_palindrome`, `oddPalMod9_of_palindrome`, `oddPalMod3_of_palindrome`)**:
   - Proves `3^n = ∑_{i < bitLen n} (3^n / 2^i % 2) * 2^i` and folds mirrored digit pairs.
   - For even bit-length `L = 2m`, proves `9 ∣ ∑_{i < m} d_i (2^i + 2^(L - 1 - i))` (`EvenPalMod9`).
   - For odd bit-length `L = 2m + 1`, proves both `9 ∣ d_m 2^m + ∑_{i < m} d_i (2^i + 2^(L - 1 - i))` (`OddPalMod9`) and the active mod-3 alternating half-sum obstruction `(3 : ℤ) ∣ (-1)^m d_m + 2 ∑_{i < m} (-1)^i d_i` (`OddPalMod3`).
4. **Kernel-verified finite elimination via `Nat.log2`**:
   - Proves `bitLen n = Nat.log2 (3^n) + 1`, avoiding `Nat.digits` list construction in the kernel.
   - `H1.R2`: eliminates all 107 even exponents in `[34, 246]` via `topEight n ≠ mask8 (n % 64)`, raising the lower bound from `33` to `248` (the first even `n ≥ 34` passing the 8-bit mirror filter).
   - `H2.R2`: eliminates all 214 odd exponents in `[33, 459]` via `topEight n ≠ mask8 (n % 64)`, raising the lower bound from `33` to `461` (the first odd `n ≥ 33` passing the 8-bit mirror filter).
5. **Clean hypothesis split**:
   - `H1`: even bit-length branch (`Even (bitLen n)`) carrying `topEight`, bit-length bounds, and `EvenPalMod9`.
   - `H2`: odd bit-length branch (`Odd (bitLen n)`) carrying `topEight`, bit-length bounds, `OddPalMod3`, and `OddPalMod9`.

## Verification Results
Both files were verified under `flock /tmp/oma_check.lock ./tools/check.sh` with zero `sorry`, zero custom axioms, zero `native_decide`, and zero compiler warnings:

| File | Target | Verdict | Axioms | Lean Time | Total Time |
|---|---|---|---|---|---|
| `reductions/oeis-a367857.R1.H1.R1.H1.R2.lean` | `OMA.R_oeis_a367857_R1_H1_R1.H1` | `accepted` | `[propext, Classical.choice, Quot.sound]` | 6.43s | 28.11s |
| `reductions/oeis-a367857.R1.H1.R1.H2.R2.lean` | `OMA.R_oeis_a367857_R1_H1_R1.H2` | `accepted` | `[propext, Classical.choice, Quot.sound]` | 9.73s | 14.87s |
