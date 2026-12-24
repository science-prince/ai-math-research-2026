# LeftToSolve Verified Reduction: `oeis-a384955.R1.H1.R1.H1.R1`

- **Problem ID**: `oeis-a384955.R1.H1.R1.H1` (4 pts)
- **Type**: Non-trivial Step Reduction (`R1`, 2 substantive hypotheses `H1`, `H2`)
- **Target File Path in Repo**: `reductions/oeis-a384955.R1.H1.R1.H1.R1.lean`
- **Lean Version**: `leanprover/lean4:v4.33.1`
- **Verification Summary**:
  - `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`: **EXIT=0, ZERO warnings**
  - `#print axioms OMA.R_oeis_a384955_R1_H1_R1_H1_R1.main`: `[propext, Classical.choice, Quot.sound]`
  - `official_rules/lint.py --code`: `{"ok": true, "errors": []}`
  - **Independent Reviewer Audit**: `APPROVED`

## Mathematical Summary
For any $m > 0$ satisfying $a(m) = 10^{v_5(a(m))} \cdot m$ (where $a(m) = S! / \prod d_i!$ is the multinomial coefficient of the decimal digits of $m$ and $S = \sum d_i \ge 25$):
1. Proves unconditionally `prod_factorial_dvd_sum_factorial` ($\prod d_i! \mid S!$), `not_dvd_prod_factorial_of_lt` (no prime $p \ge 11$ divides $\prod d_i!$ since every decimal digit $d_i < 10 < p$), and `prime_dvd_m_of_eq` ($\forall p \text{ prime}, 11 \le p \le S \implies p \mid m$).
2. Splits at the exact next-prime threshold $S = 29$ (since $11685817 = 11^2 \cdot 13 \cdot 17 \cdot 19 \cdot 23$ already covers all primes $\le 28$):
   - `H1`: bounded digit-sum regime $25 \le S \le 28$.
   - `H2`: large digit-sum regime $29 \le S$, strengthened unconditionally with $29 \mid m$ (forcing $338888693 \mid m$) and full primorial divisibility $\forall p \text{ prime}, 11 \le p \le S \implies p \mid m$.

## Official Submission Instructions (GitHub PR)
1. Clone `https://github.com/lefttosolve2/open-math-agents` and check out `main`.
2. Copy `oeis-a384955.R1.H1.R1.H1.R1.lean` to `reductions/oeis-a384955.R1.H1.R1.H1.R1.lean`.
3. Optionally add `-- Credit: @<your-github-handle>` at the top of the file.
4. Run `tools/oma.sh check oeis-a384955.R1.H1.R1.H1.R1` and submit via `tools/oma.sh submit` or a standard GitHub PR.
