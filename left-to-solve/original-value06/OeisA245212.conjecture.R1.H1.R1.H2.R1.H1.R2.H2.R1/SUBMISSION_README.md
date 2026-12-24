# OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1 — Kernel-Verified Lean 4 Reduction

- **Target Problem**: `OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2` (1 pt)
- **Reduction Name**: `OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2_H2_R1`
- **Upstream Module**: `OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2`
- **Lean Toolchain**: `leanprover/lean4:v4.33.1`
- **Status**: **Kernel-verified (0 errors, 0 warnings), Standard Axioms Only, Lint PASS, Independent Reviewer APPROVED**

## Mathematical Summary
- Proves the parity obstruction (`sigma_one_odd_iff_even_exp`, `isSquare_iff_even_factorization`, `fourth_pow_of_four_dvd_factorization`, `dtau_odd_iff`), modular prime-factor obstruction (`mod_p_obstruction`), and stronger totient-divisor bound (`stronger_totient_bound`: `2 * σ 0 n * n.totient < (σ 0 n + 1) * n`).
- Splits cleanly into `def H1` (320 chars) and `def H2` (394 chars) with `theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H1_R2.H2`.

## Verification Artifacts
- `OeisA245212.conjecture.R1.H1.R1.H2.R1.H1.R2.H2.R1.lean` (505 lines, 24,991 bytes, 0 extra `def`s, 0 double quotes)
- `VERIFICATION_LOG.txt` — exact `lake env lean`, `#print axioms`, and `tools/lint.py --code` output
- `REVIEW_AUDIT.md` — independent cross-group Reviewer audit record (`APPROVED`)
