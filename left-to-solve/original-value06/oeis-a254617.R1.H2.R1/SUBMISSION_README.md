# oeis-a254617.R1.H2.R1 — Kernel-Verified Lean 4 Reduction

- **Target Problem**: `oeis-a254617.R1.H2` (14 pts)
- **Reduction Name**: `OMA.R_oeis_a254617_R1_H2_R1`
- **Upstream Module**: `OMAReductions.R_oeis_a254617_R1`
- **Lean Toolchain**: `leanprover/lean4:v4.33.1`
- **Status**: **Kernel-verified (0 errors, 0 warnings), Standard Axioms Only, Lint PASS, Independent Reviewer APPROVED**

## Mathematical Summary
Establishes exact ternary characterization (`r_eq_ternary`) and automaton invariants (`ternary_auto_invariants`) for `oeis-a254617.R1.H2`, cleanly splitting the remaining target into two concise sub-hypotheses:
- `def H1` (399 chars)
- `def H2` (398 chars)
- `theorem main : H1 → H2 → OMA.R_oeis_a254617_R1.H2`

## Verification Artifacts
- `oeis-a254617.R1.H2.R1.lean` (251 lines, 10,336 bytes, 0 extra `def`s, 0 double quotes)
- `VERIFICATION_LOG.txt` — exact `lake env lean`, `#print axioms`, and `tools/lint.py --code` output
- `REVIEW_AUDIT.md` — independent cross-group Reviewer audit record (`APPROVED`)
