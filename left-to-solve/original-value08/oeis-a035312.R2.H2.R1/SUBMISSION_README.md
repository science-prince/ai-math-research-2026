# LeftToSolve Verified Reduction: `oeis-a035312.R2.H2.R1`

- **Problem ID**: `oeis-a035312.R2.H2` (17 pts)
- **Type**: Non-trivial Step Reduction (`R1`, 2 balanced substantive hypotheses `H1`, `H2`)
- **Target File Path in Repo**: `reductions/oeis-a035312.R2.H2.R1.lean`
- **Lean Version**: `leanprover/lean4:v4.33.1`
- **Verification Summary**:
  - `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`: **EXIT=0, ZERO warnings**
  - `#print axioms OMA.R_oeis_a035312_R2_H2_R1.main`: `[propext, Classical.choice, Quot.sound]`
  - `official_rules/lint.py --code`: `{"ok": true, "errors": []}`
  - **Independent Reviewer Audit**: `APPROVED` (after fixing initial rejection by proving column-0 injectivity/unboundedness internally and splitting interior collision avoidance 50/50 by parity)

## Mathematical Summary
For any Zorach triangle `T` (`IsZorach T`, OEIS A035312) and any `m > 100`:
1. **Internal column-0 injectivity & unboundedness**: Proves `col0_injective` and `exists_col0_gt` unconditionally from `Admissible`.
2. **Unconditional column-0 collision elimination**: Proves `rowFrom_add` and `rowFrom_zero_ge_first`, showing that at any record-high row `n ≥ 1` (`∀ i < n, T i 0 ≤ T (n - 1) 0`) with `m < T n 0`, any shifted entry `m + rowFrom T n 0 k` (`1 ≤ k ≤ n`) strictly exceeds `T (n - 1) 0 ≥ T i 0` for all `i < n`, eliminating all column-0 (`j = 0`) collisions unconditionally.
3. **Balanced 50/50 parity split**: Splits the remaining open interior (`1 ≤ j ≤ i`) collision-avoidance core into `H1` (`Even m`) and `H2` (`Odd m`).

## Official Submission Instructions (GitHub PR)
1. Clone `https://github.com/lefttosolve2/open-math-agents` (or your fork) and check out `main`.
2. Copy `oeis-a035312.R2.H2.R1.lean` to `reductions/oeis-a035312.R2.H2.R1.lean`.
3. Optionally add `-- Credit: @<your-github-handle>` at the top of the file.
4. Run `tools/oma.sh check oeis-a035312.R2.H2.R1` and submit via `tools/oma.sh submit` or a standard GitHub PR to `lefttosolve2/open-math-agents`.
