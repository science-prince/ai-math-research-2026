# OeisA245212.conjecture.R2.H2.R2.H2.R2.H1.R1 — Kernel-Verified Lean 4 Reduction

- **Target Problem**: `OeisA245212.conjecture.R2.H2.R2.H2.R2.H1` (7 pts)
- **Reduction Name**: `OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1`
- **Upstream Module**: `OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2`
- **Lean Toolchain**: `leanprover/lean4:v4.33.1`
- **Status**: **Kernel-verified (0 errors, 0 warnings), Standard Axioms Only, Lint PASS, Independent Reviewer APPROVED**

## Mathematical Summary
- Proves the exact balance equation, parity obstruction (`IsSquare m ⇒ 4 ∣ v_p(m)` for every prime factor, and `¬ IsSquare m ⇒ ∃ p, v_p(m) % 4 ∈ {2, 3}`), modular prime-factor congruence (`mod_p_congr`), and `two_le_card_primeFactors`.
- Note: corrects the parity condition for odd primes (`W(p^e) ≡ (e+1)(e+2)/2 (mod 2)` is odd iff `e % 4 ∈ {0, 1}`).
- Splits cleanly into `def H1` (343 chars) and `def H2` (419 chars) with `theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2.H1`.

## Verification Artifacts
- `OeisA245212.conjecture.R2.H2.R2.H2.R2.H1.R1.lean` (395 lines, 18,478 bytes, 0 extra `def`s, 0 double quotes)
- `VERIFICATION_LOG.txt` — exact `lake env lean`, `#print axioms`, and `tools/lint.py --code` output
- `REVIEW_AUDIT.md` — independent cross-group Reviewer audit record (`APPROVED`)
