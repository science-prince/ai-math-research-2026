# Problem 10: `OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1` — Verified Reduction `R1` (1 pt)

## Target & Naming
- **Problem ID**: `OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1`
- **File**: `reductions/OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1.R1.lean`
- **Namespace**: `OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1`

## Mathematical Summary
1. Unconditionally proves `foldl_ge_two_pow_pred`: every folded cycle value `s i` satisfies `2 ^ (r - 1) <= s i` for `1 <= r`.
2. Unconditionally proves `not_prime_of_proper_dvd`: any proper divisor `1 < q < 2 ^ (r - 1)` of `s i` refutes `(s i).Prime`.
3. Exhaustively partitions the 5 finite counts `{119, 143, 145, 155, 175}` into three balanced modular-obstruction targets:
   - `H1`: `r in {119, 145}`
   - `H2`: `r in {143, 155}`
   - `H3`: `r = 175`

## Verification Logs (All Passed)
- **Lean 4.33.1 Kernel (`-DautoImplicit=false -DrelaxedAutoImplicit=false`)**: `EXIT=0`, 0 warnings (`logs/p10_lean.log`).
- **Axiom Check (`#print axioms`)**: `[propext, Classical.choice, Quot.sound]` (`logs/p10_axioms.log`).
- **Official Linter (`lint.py --code`)**: `{"ok": true, "errors": []}` (`logs/p10_lint.log`).
- **Independent Reviewer (`c_9980a86642a0bf34`)**: `APPROVED` (`logs/independent_review.txt`).

## Official PR Submission Instructions (LeftToSolve / open-math-archive)
1. Fork and clone the repository.
2. Place `OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1.R1.lean` under `reductions/`.
3. Run `python3 tools/lint.py --code reductions/OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1.R1.lean` and `./scripts/check.sh reductions/OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1.R1.lean`.
4. Open a PR titled `Add reduction OeisA245211...H1.R1`.
