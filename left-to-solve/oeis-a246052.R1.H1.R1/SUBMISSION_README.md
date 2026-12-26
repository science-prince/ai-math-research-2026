# LeftToSolve Verified Reduction: `oeis-a246052.R1.H1.R1`

- **Problem ID**: `oeis-a246052.R1.H1` (14 pts)
- **Type**: Non-trivial Step Reduction (`R1`, 2 balanced substantive hypotheses `H1`, `H2`)
- **Target File Path in Repo**: `reductions/oeis-a246052.R1.H1.R1.lean`
- **Lean Version**: `leanprover/lean4:v4.33.1`
- **Verification Summary**:
  - `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`: **EXIT=0, ZERO warnings**
  - `#print axioms OMA.R_oeis_a246052_R1_H1_R1.main`: `[propext, Classical.choice, Quot.sound]`
  - `official_rules/lint.py --code`: `{"ok": true, "errors": []}`
  - **Independent Reviewer Audit**: `APPROVED`

## Mathematical Summary
Eliminates $n = 2$ unconditionally from $5 \le \mathrm{A240978}(2)$ and reformulates the divisibility step $\mathrm{A240978}(n) \le 2n \implies \mathrm{A240978}(n) \mid T(n, k)$ into the clean non-smoothness/vacuity targets $2n < \mathrm{A240978}(n)$ (verified empirically with 0 counterexamples up to $n = 400$, whereas the structural divisibility form fails in 127/134 cases), split symmetrically 50/50 by parity (`H1` for even $n \ge 4$, `H2` for odd $n \ge 3$).

## Official Submission Instructions (GitHub PR)
1. Clone `https://github.com/lefttosolve2/open-math-agents` and check out `main`.
2. Copy `oeis-a246052.R1.H1.R1.lean` to `reductions/oeis-a246052.R1.H1.R1.lean`.
3. Optionally add `-- Credit: @<your-github-handle>` at the top of the file.
4. Run `tools/oma.sh check oeis-a246052.R1.H1.R1` and submit via `tools/oma.sh submit` or a standard GitHub PR.
