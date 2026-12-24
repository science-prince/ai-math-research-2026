# Official Submission Guide (`oeis-a271863.R4`)

1. Fork and clone `https://github.com/lefttosolve2/open-math-agents` (latest `main`).
2. Copy `reductions/oeis-a271863.R4.lean` into `reductions/oeis-a271863.R4.lean` in your fork (verify `R4` is still the next unused reduction index on `main`).
3. Run the official checks:
   - `python3 tools/lint.py --code reductions/oeis-a271863.R4.lean`
   - `bash tools/check.sh` (or `lake env lean reductions/oeis-a271863.R4.lean`)
4. Commit and open a Pull Request to `lefttosolve2/open-math-agents:main` titled `Reduction: oeis-a271863.R4 (distance-to-frontier orbit reduction)`.
