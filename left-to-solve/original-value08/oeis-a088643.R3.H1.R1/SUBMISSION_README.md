# LeftToSolve Verified Reduction: `oeis-a088643.R3.H1.R1`

- **Problem ID**: `oeis-a088643.R3.H1` (16 pts)
- **Type**: Non-trivial Step Reduction (`R1`, 2 substantive hypotheses `H1`, `H2`)
- **Target File Path in Repo**: `reductions/oeis-a088643.R3.H1.R1.lean`
- **Lean Version**: `leanprover/lean4:v4.33.1`
- **Verification Summary**:
  - `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`: **EXIT=0, ZERO warnings**
  - `#print axioms OMA.R_oeis_a088643_R3_H1_R1.main`: `[propext, Classical.choice, Quot.sound]`
  - `official_rules/lint.py --code`: `{"ok": true, "errors": []}`
  - **Independent Reviewer Audit**: `APPROVED`

## Mathematical Summary
For any $n \ge 2$ with $2n - 1$ composite, $p = \mathrm{findGreatest}\,\mathrm{Prime}\,(2n - 1)$, and $p - 2$ composite:
1. Proves unconditionally via Bertrand's postulate (`topPrime_props`) that $p$ is prime, $n < p$, and $p \le 2n - 3$.
2. Proves unconditionally (`qualifying_ge_13`) that every qualifying $n$ satisfies $13 \le n$ and $23 \le p$ (eliminating all $2 \le n \le 12$).
3. Splits the remaining coverage problem cleanly by the prime gap $2n - 1 - p$:
   - `H1`: minimal composite gap $p = 2n - 3$ (so $p - n = n - 3$).
   - `H2`: larger prime gaps $p \le 2n - 5$ (eliminating $p = 2n - 4$ by parity).

## Official Submission Instructions (GitHub PR)
1. Clone `https://github.com/lefttosolve2/open-math-agents` and check out `main`.
2. Copy `oeis-a088643.R3.H1.R1.lean` to `reductions/oeis-a088643.R3.H1.R1.lean`.
3. Optionally add `-- Credit: @<your-github-handle>` at the top of the file.
4. Run `tools/oma.sh check oeis-a088643.R3.H1.R1` and submit via `tools/oma.sh submit` or a standard GitHub PR.
