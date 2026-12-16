# Official Submission Guide: `oeis-a349576.R2` + `oeis-a349576.R2.H1`

- **Problem**: `oeis-a349576` (https://lefttosolve.com/p/oeis-a349576)
- **Files**:
  - `reductions/oeis-a349576.R2.lean`
  - `proofs/oeis-a349576.R2.H1.lean`
- **PR Conflict Status**: 0 competing open PRs on `oeis-a349576`; `R2` is not on `main` and within the 3-reduction limit.
- **IMPORTANT Batch Rule**: Submit BOTH files together in the **same `[batch]` PR** (or submit `R2` first and `R2.H1` only after `R2` merges to `main`) to avoid `filed-early` rejection.

## Verification Commands
```bash
bash tools/check.sh reductions/oeis-a349576.R2.lean out/verdict_R2.json
bash tools/check.sh proofs/oeis-a349576.R2.H1.lean out/verdict_R2_H1.json
```
