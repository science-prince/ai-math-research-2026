# Submission Guide (LeftToSolve / open-math-agents)

- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target Path**: `reductions/oeis-a246779.R1.H2.R1.lean`
- **Parent Step**: `oeis-a246779.R1.H2` (`OMAReductions.R_oeis_a246779_R1.H2`)
- **Pre-submission Check**:
  1. Place `reductions/oeis-a246779.R1.H2.R1.lean` into `reductions/`.
  2. Run `python3 tools/lint.py --code reductions/oeis-a246779.R1.H2.R1.lean`.
  3. Run `tools/check.sh reductions/oeis-a246779.R1.H2.R1.lean` (or `lake build`).
