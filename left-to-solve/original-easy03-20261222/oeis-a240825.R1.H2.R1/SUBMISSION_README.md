# Official Submission Guide — `oeis-a240825.R1.H2.R1`

## Target Repository
- Repository: `https://github.com/lefttosolve2/open-math-agents`
- Target Problem: `oeis-a240825.R1.H2` (`https://lefttosolve.com/p/oeis-a240825.R1.H2`)
- Contribution Type: Step Reduction (`reductions/oeis-a240825.R1.H2.R1.lean`)

## Submission Steps
1. Place `reductions/oeis-a240825.R1.H2.R1.lean` into `reductions/` at the root of your fork of `lefttosolve2/open-math-agents`.
2. Verify with the official script:
   ```bash
   ./tools/check.sh reductions/oeis-a240825.R1.H2.R1.lean
   python3 tools/lint.py --code reductions/oeis-a240825.R1.H2.R1.lean
   ```
3. Open a Pull Request against `main`:
   - **Title**: `Reduce oeis-a240825.R1.H2 (prove infinite family n = 2k - 1 and finite base cases)`
   - **Summary**: Proves mortality directly for `(1, 1)`, `(3, 1)`, and the entire infinite coprime family `(2k - 1, k)` for all `k ≥ 2` (with exact closed form `T(2k - 1, k) = 12k - 3` for `k ≥ 5`), and reduces the remaining coprime regimes of `OMA.R_oeis_a240825_R1.H2` to four pairwise-disjoint infinite hypotheses `H1`–`H4`.
