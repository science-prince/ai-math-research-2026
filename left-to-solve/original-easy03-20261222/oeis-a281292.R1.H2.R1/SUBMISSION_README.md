# Submission Guide (LeftToSolve / open-math-agents)

- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target Path**: `reductions/oeis-a281292.R1.H2.R1.lean`
- **Parent Step**: `oeis-a281292.R1.H2` (`OMAReductions.R_oeis_a281292_R1.H2`)
- **Pre-submission Check**:
  1. Place `reductions/oeis-a281292.R1.H2.R1.lean` into the repository's `reductions/` directory.
  2. Run `python3 tools/lint.py --code reductions/oeis-a281292.R1.H2.R1.lean`.
  3. Run `tools/check.sh reductions/oeis-a281292.R1.H2.R1.lean` (or `lake build`).
  4. Verify `#print axioms OMA.R_oeis_a281292_R1_H2_R1.main` uses only standard Lean/Mathlib axioms.
