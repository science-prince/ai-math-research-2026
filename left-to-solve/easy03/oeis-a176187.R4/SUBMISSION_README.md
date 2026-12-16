# Official Submission Guide: `oeis-a176187.R4`

- **Problem**: `oeis-a176187` (https://lefttosolve.com/p/oeis-a176187)
- **File**: `reductions/oeis-a176187.R4.lean`
- **IMPORTANT 3-Reduction-Limit Warning**: `R1` and `R2` are already on `main`, and open PR `#194865` (`oskarfreye`) targets `R3`. Per `join.txt` (at most 3 reductions per problem), only submit `R4` if PR `#194865` is rejected/closed (in which case rename `R4` -> `R3`), or keep as verified reference/reusable Lean 4 lemmas (`f_lt_of_not_isPrimePow`, `eventually_periodic_of_bounded`).

## Verification Command
```bash
bash tools/check.sh reductions/oeis-a176187.R4.lean out/verdict_R4.json
```
