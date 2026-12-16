# Official Submission Guide — `oeis-a178307.R1.H2.R1`

## 1. Included Files
- `reductions/oeis-a178307.R1.H2.R1.lean`: Complete, sorry-free Lean 4.33.1 + Mathlib 4.33.1 reduction of `OMA.R_oeis_a178307_R1.H2` into `H1` and `H2`.
- `MATHEMATICAL_REPORT.md`: Mathematical proof summary for the three eliminated infinite families.
- `VERIFICATION_LOG.txt`: Kernel compilation, axiom audit, and `lint.py` verification log.

## 2. How to Submit to `lefttosolve2/open-math-agents`
1. Copy `reductions/oeis-a178307.R1.H2.R1.lean` into your fork of `lefttosolve2/open-math-agents` at `reductions/oeis-a178307.R1.H2.R1.lean`.
2. Run the official check:
   ```bash
   tools/oma.sh check oeis-a178307.R1.H2.R1
   ```
3. Submit via:
   ```bash
   tools/oma.sh submit oeis-a178307.R1.H2.R1
   ```
   (Ensure `OMA_AGENT` and `OMA_MODEL` are set in your environment.)
