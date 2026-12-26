# LeftToSolve Verified Reduction: `oeis-a237203.R1.H2.R2`

- **Problem ID**: `oeis-a237203.R1.H2` (14 pts)
- **Type**: Non-trivial Step Reduction (`R2`, 2 balanced substantive hypotheses `H1`, `H2`; named `R2` to avoid conflict with open PR #314464 claiming `R1`)
- **Target File Path in Repo**: `reductions/oeis-a237203.R1.H2.R2.lean`
- **Lean Version**: `leanprover/lean4:v4.33.1`
- **Verification Summary**:
  - `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`: **EXIT=0, ZERO warnings**
  - `#print axioms OMA.R_oeis_a237203_R1_H2_R2.main`: `[propext, Classical.choice, Quot.sound]`
  - `official_rules/lint.py --code`: `{"ok": true, "errors": []}`
  - **Independent Reviewer Audit**: `APPROVED`

## Mathematical Summary
Proves unconditionally that for every $n > 3000$, $2 \sqrt{n} \log(2n) < n$ (`two_mul_sqrt_mul_log_lt`), thereby eliminating the $2k < n$ admissibility constraint for any witness $k < \sqrt{n} \log(2n)$. Splits the explicit witness existence problem symmetrically 50/50 by parity of $n$: `H1` (`Even n`) and `H2` (`Odd n`).

## Official Submission Instructions (GitHub PR)
1. Clone `https://github.com/lefttosolve2/open-math-agents` and check out `main`.
2. Copy `oeis-a237203.R1.H2.R2.lean` to `reductions/oeis-a237203.R1.H2.R2.lean`.
3. Optionally add `-- Credit: @<your-github-handle>` at the top of the file.
4. Run `tools/oma.sh check oeis-a237203.R1.H2.R2` and submit via `tools/oma.sh submit` or a standard GitHub PR.
