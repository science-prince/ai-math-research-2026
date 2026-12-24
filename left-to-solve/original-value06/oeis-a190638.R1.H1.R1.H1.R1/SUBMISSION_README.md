# LeftToSolve Verified Reduction: `oeis-a190638.R1.H1.R1.H1.R1`

- **Target Problem**: `oeis-a190638.R1.H1.R1.H1` (11 pts, open on `main`, no prior `R1`)
- **Parent Module**: `OMAReductions.R_oeis_a190638_R1_H1_R1` (`reductions/oeis-a190638.R1.H1.R1.lean`)
- **Submission File**: `reductions/oeis-a190638.R1.H1.R1.H1.R1.lean`
- **Namespace**: `OMA.R_oeis_a190638_R1_H1_R1_H1_R1`
- **Main Theorem**: `theorem main : H1 → H2 → OMA.R_oeis_a190638_R1_H1_R1.H1`
- **Verification Status**: Lean `v4.33.1` kernel compiled (EXIT_CODE=0, 0 warnings), standard axioms only (`[propext, Classical.choice, Quot.sound]`), official `tools/lint.py --code` PASS, Independent Reviewer **APPROVED**.

## Mathematical Contribution
Given $m \in \mathbb{N}$ with $3 \nmid m$, $\omega(m) = 2$, and `isTerm (3 * m)`, proves:
1. $m \equiv 3 \pmod 4$ and `Odd m` (`m_mod_four_eq_three`, `odd_of_isTerm_three_mul`).
2. $(2 : \mathrm{ZMod}(6m-1))^{3m(6m-1)} = -1$ (`two_pow_eq_neg_one`).
3. Every prime $r \mid 6m-1$ satisfies $r \equiv 1 \text{ or } 3 \pmod 8$ (`prime_dvd_six_mul_sub_one_mod_eight`, via explicit square root of $-2$ in $\mathrm{ZMod}\; r$ and `jacobiSym.at_neg_two`).
4. $m \not\equiv 1 \pmod 5$ and $m \not\equiv 6 \pmod 7$ (`m_mod_five_ne_one`, `m_mod_seven_ne_six`).
5. Cleanly splits into `Squarefree m` (`H1`) and `¬ Squarefree m` (`H2`), carrying all derived constraints into both hypotheses.

## Official Submission Instructions (GitHub PR to `lefttosolve2/open-math-agents`)
1. Copy `reductions/oeis-a190638.R1.H1.R1.H1.R1.lean` into `reductions/oeis-a190638.R1.H1.R1.H1.R1.lean`.
2. Verify with `tools/oma.sh check-reduction oeis-a190638.R1.H1.R1.H1.R1`.
3. Open a PR targeting `main` titled `reduction: oeis-a190638.R1.H1.R1.H1.R1`.
