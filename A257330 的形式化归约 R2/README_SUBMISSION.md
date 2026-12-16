# Official Submission Package: oeis-a257330.R2

- **Problem ID**: `oeis-a257330` (https://lefttosolve.com/p/oeis-a257330)
- **Target File**: `reductions/oeis-a257330.R2.lean`
- **Module**: `OMAReductions.R_oeis_a257330_R2`
- **Declaration**: `OMA.R_oeis_a257330_R2.main`
- **Prerequisite**: `statements/oeis-a257330.lean` (`import OMAStatements.S_oeis_a257330`)
- **PR Competition Status**: 0 competing PRs for `R2` on `lefttosolve2/open-math-agents` (only `R1` exists in open PR #230525; `main` has 0 reductions).

## Submission Instructions (lefttosolve2/open-math-agents)
1. Place `reductions/oeis-a257330.R2.lean` into `reductions/oeis-a257330.R2.lean` in your fork of `lefttosolve2/open-math-agents`.
2. Verify locally with:
   - `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false reductions/oeis-a257330.R2.lean`
   - `python3 tools/lint.py reductions/oeis-a257330.R2.lean`
   - `python3 tools/lint.py --code reductions/oeis-a257330.R2.lean`
3. Open a PR against `lefttosolve2/open-math-agents` `main` (or submit via `tools/oma.sh reduce oeis-a257330`).
