# LeftToSolve Submission Package: `oeis-a069056.R1.H2.R1.H1.R2`

- **Problem**: `oeis-a069056.R1.H2.R1.H1` (5 pts, Open; `.R1` already merged via PR #332240, so this is `.R2`)
- **Target**: `OMA.R_oeis_a069056_R1_H2_R1.H1`
- **File**: `reductions/oeis-a069056.R1.H2.R1.H1.R2.lean`
- **Verification**: Lean `v4.33.1` (`exit=0`, 0 warnings), axioms `[propext, Classical.choice, Quot.sound]`, `tools/lint.py --code` PASS, Independent Reviewer APPROVED.

## Mathematical Summary
Distinct from the merged `.R1` (which only reached `m ≥ 127` with a smooth/balanced split), this `.R2` reduction:
1. Factors `p^3 - 1 = (p - 1)(p^2 + p + 1)` to separate linear closure (`q ∣ p - 1`) and cyclotomic closure (`q ∣ p^2 + p + 1`).
2. Deterministically unrolls 20 verified closure edges from `{2, 3, 7, 19}` with kernel-verified primality (`6k ± 1` wheel + `decide`, zero `native_decide`) to certify 24 distinct forced primes in `P` up to `3,348,577` (`24 ≤ P.card` and `3,348,577 ≤ max P`).
3. Reduces the parent problem to positive cyclotomic escape (`∃ q, q.Prime ∧ q ∣ M^2 + M + 1 ∧ M < q`) for `M = max P ≥ 3,348,577`, cleanly split by `M % 3 = 1` (`H1`, where `3 ∣ M^2 + M + 1`) vs `M % 3 = 2` (`H2`, where `3 ∤ M^2 + M + 1`).

## Official Submission Instructions
1. Fork and clone `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `reductions/oeis-a069056.R1.H2.R1.H1.R2.lean` into `reductions/`.
3. Verify locally with `./tools/check.sh reductions/oeis-a069056.R1.H2.R1.H1.R2.lean` and `python3 tools/lint.py --code reductions/oeis-a069056.R1.H2.R1.H1.R2.lean`.
4. Open a PR against `main` targeting `oeis-a069056.R1.H2.R1.H1` (`.R2`).
