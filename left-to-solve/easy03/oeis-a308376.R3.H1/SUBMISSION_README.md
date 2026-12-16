# Official Submission Guide: `oeis-a308376.R3` + `oeis-a308376.R3.H1`

- **Problem**: `oeis-a308376` (https://lefttosolve.com/p/oeis-a308376)
- **Files**:
  - `reductions/oeis-a308376.R3.lean`
  - `proofs/oeis-a308376.R3.H1.lean`
- **PR Conflict Status**: `R2` is on `main`, `R1` is in open PR #243756; `R3` has 0 competing PRs and is within the 3-reduction limit.
- **IMPORTANT Batch Rule**: Submit BOTH files together in the **same `[batch]` PR** (or wait until `R3` merges to `main` before submitting `R3.H1`).

## Verification Commands
```bash
bash tools/check.sh reductions/oeis-a308376.R3.lean out/verdict_R3.json
bash tools/check.sh proofs/oeis-a308376.R3.H1.lean out/verdict_R3_H1.json
```
