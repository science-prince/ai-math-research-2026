# LeftToSolve Official Submission Guide (`mo-330240.R2.H1.R2`)

- **File**: `reductions/mo-330240.R2.H1.R2.lean` (or rename to `R1` if submitting as the sole reduction of `mo-330240.R2.H1`, updating namespace `R_mo_330240_R2_H1_R2` -> `R_mo_330240_R2_H1_R1`).
- **Target**: `OMA.R_mo_330240_R2.H1` (prerequisite: `reductions/mo-330240.R2.lean`, already on `main`).
- **Verification**: `python3 tools/lint.py reductions/mo-330240.R2.H1.R2.lean data/catalog.json` and `tools/check.sh reductions/mo-330240.R2.H1.R2.lean`.
