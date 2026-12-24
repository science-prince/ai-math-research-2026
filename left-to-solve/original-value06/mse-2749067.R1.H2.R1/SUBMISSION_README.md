# LeftToSolve Verified Reduction: `mse-2749067.R1.H2.R1`

- **Target Problem**: `mse-2749067.R1.H2` (21 pts, open on `main`, no prior `R1` on `main`; PR #176387 was closed unmerged)
- **Parent Module**: `OMAReductions.R_mse_2749067_R1` (`reductions/mse-2749067.R1.lean`)
- **Submission File**: `reductions/mse-2749067.R1.H2.R1.lean`
- **Namespace**: `OMA.R_mse_2749067_R1_H2_R1`
- **Main Theorem**: `theorem main : H1 → H2 → OMA.R_mse_2749067_R1.H2`
- **Verification Status**: Lean `v4.33.1` kernel compiled (EXIT_CODE=0, 0 warnings), standard axioms only (`[propext, Classical.choice, Quot.sound]`), official `tools/lint.py --code` PASS, Independent Reviewer **APPROVED**.

## Mathematical Contribution
From $m! = 100x^2 + 20x$, we have $m! + 1 = (10x + 1)^2$. This reduction establishes:
1. **Four infinite-family Wilson quadratic-residue obstructions** for primes $q \in \{m+4, m+5, m+6, m+7\}$:
   - $q = m+4$ prime $\implies 42$ is a square mod $q$ (`sq_42_of_prime`)
   - $q = m+5$ prime $\implies 138$ is a square mod $q$ (`sq_138_of_prime`)
   - $q = m+6$ prime $\implies 30$ is a square mod $q$ (`sq_30_of_prime`, using $m \ge 20 \implies q \ge 26 > 11$)
   - $q = m+7$ prime $\implies 3595$ is a square mod $q$ (`sq_3595_of_prime`)
2. **Exact $5$-adic and $2$-adic divisibilities**:
   - $5^{v_5(m!) - 1} \mid x$ (`five_pow_dvd_x`)
   - $2^{v_2(m!) - 2} \mid x(5x+1)$ (`two_pow_dvd_prod`)
3. **Clean parity decomposition**:
   - `H1` (`Even x`): strengthens with $2^{v_2(m!) - 2} \mid x$ (`two_pow_dvd_x_of_even`)
   - `H2` (`Odd x`): strengthens with $2^{v_2(m!) - 2} \mid (5x + 1)$ (`two_pow_dvd_5x1_of_odd`)

## Official Submission Instructions (GitHub PR to `lefttosolve2/open-math-agents`)
1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `reductions/mse-2749067.R1.H2.R1.lean` to `reductions/mse-2749067.R1.H2.R1.lean` in the repo.
3. Verify locally with `tools/oma.sh check-reduction mse-2749067.R1.H2.R1` (or `python3 tools/lint.py --code reductions/mse-2749067.R1.H2.R1.lean` + `lake env lean reductions/mse-2749067.R1.H2.R1.lean`).
4. Open a PR targeting `main`:
   - **PR Title**: `reduction: mse-2749067.R1.H2.R1`
   - **PR Body**: Briefly summarize the 4 Wilson QR obstructions (`q = m+4..m+7`), 5-adic/2-adic divisibilities, and `Even x` / `Odd x` split.
