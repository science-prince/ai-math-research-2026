# oeis-a007531.R1.H2.R1.H1.R1 — Kernel-Verified Lean 4 Reduction

- **Target Problem**: `oeis-a007531.R1.H2.R1.H1` (4 pts)
- **Reduction Name**: `OMA.R_oeis_a007531_R1_H2_R1_H1_R1`
- **Upstream Module**: `OMAReductions.R_oeis_a007531_R1_H2_R1`
- **Lean Toolchain**: `leanprover/lean4:v4.33.1`
- **Status**: **Kernel-verified (0 errors, 0 warnings), Standard Axioms Only, Lint PASS, Independent Reviewer APPROVED**

## Structure
- `def H1` (523 chars)
- `def H2` (535 chars)
- `def H3` (535 chars)
- `theorem main : H1 → H2 → H3 → OMA.R_oeis_a007531_R1_H2_R1.H1`

## Verification Artifacts
- `oeis-a007531.R1.H2.R1.H1.R1.lean` (181 lines, 8684 bytes, 0 extra `def`s, 0 double quotes)
- `VERIFICATION_LOG.txt` — exact `lake env lean`, `#print axioms`, and `tools/lint.py --code` output
- `REVIEW_AUDIT.md` — independent cross-group Reviewer audit record (`APPROVED`)
