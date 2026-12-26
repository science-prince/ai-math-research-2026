# LeftToSolve Submission Package — `OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.R2`

## 1. Official Submission Instructions (`lefttosolve2/open-math-agents`)
- **Problem ID**: `OeisA135508.conjecture.R1.H2.R2.H1.R2.H1` (7 points, Open; `.R1` exists on `main`, so this is `.R2`)
- **Official Problem Page**: https://lefttosolve.com/p/OeisA135508.conjecture.R1.H2.R2.H1.R2.H1
- **Target Path in Repository**: `reductions/OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.R2.lean`
- **Target Theorem**: `OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2.main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2.H1`
- **PR Title (if submitting via GitHub PR)**: `Reduction: OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.R2 (Verified wheel certificate to q<=2048 + mod-6 AP split)`
- **Verification Checklist**:
  - Lean 4 version: `v4.33.1`
  - Kernel compilation: `EXIT=0` (0 errors, 0 warnings)
  - Axiom audit: `'OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R2.main' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - Official linter (`python3 tools/lint.py --code reductions/OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.R2.lean`): `{"ok": true, "errors": []}`
  - Upstream `H1` character-for-character match: `True`
  - Independent Reviewer Audit: **APPROVED** (0 defects).

## 2. Mathematical Derivation & Reduction Architecture
Compared to the existing `.R1.lean` on `main` (which only split the finite range at `q = 656` with 87 KB of `interval_cases` and no algebraic simplification), this `.R2.lean` reduction:
1. Proves the exact algebraic characterization `witness_of_mult`: for any prime `q > 256` and multiplier `1 ≤ m ≤ q` with `m % 6 = q % 6`, `r = m * q - 2` automatically satisfies `7 ≤ r`, `3 ∣ r - 2`, `q ∣ r + 2`, and `r < q^2`.
2. Implements a formally verified `6k ± 1` wheel primality checker (`isPrimeB_sound` and `isPrimeB_complete`) plus range verifier `checkRange_sound`, extending the kernel-verified witness certificate from `q ≤ 256` to **`q ≤ 2048`** (all **255 primes** in `(256, 2048]`, >3× beyond `.R1`'s `656`) using pure kernel `decide` (zero `native_decide`).
3. Splits the remaining range `2048 < q ≤ 100000000` cleanly by `q % 6 ∈ {1, 5}` into two pure arithmetic-progression prime-existence hypotheses:
   - **`H1` (`q ≡ 1 (mod 6)`)**: `∃ k, 6 * k + 1 ≤ q ∧ (6 * q * k + (q - 2)).Prime`
   - **`H2` (`q ≡ 5 (mod 6)`)**: `∃ k, 6 * k + 5 ≤ q ∧ (6 * q * k + (5 * q - 2)).Prime`

## 3. Contents of This Package
- `reductions/OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.R2.lean` — Verified Lean 4 reduction file
- `SUBMISSION_README.md` — Official submission instructions & mathematical derivation
- `VERIFICATION_LOG.txt` — Raw Lean 4.33.1 compile, `#print axioms`, `lint.py`, and Independent Reviewer audit report
