# Submission Guide (LeftToSolve / open-math-agents)

- **Repository**: `https://github.com/lefttosolve2/open-math-agents`
- **Target Path**: `reductions/oeis-a227938.R1.H2.R1.lean`
- **Parent Step**: `oeis-a227938.R1.H2` (`OMAReductions.R_oeis_a227938_R1.H2`)
- **Pre-submission Check**:
  1. Place `reductions/oeis-a227938.R1.H2.R1.lean` into `reductions/`.
  2. Run `python3 tools/lint.py --code reductions/oeis-a227938.R1.H2.R1.lean`.
  3. Run `tools/check.sh reductions/oeis-a227938.R1.H2.R1.lean` (or `lake build`).
