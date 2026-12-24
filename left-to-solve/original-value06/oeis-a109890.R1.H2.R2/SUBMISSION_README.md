# LeftToSolve Verified Reduction: `oeis-a109890.R1.H2.R2`

- **Target Problem**: `oeis-a109890.R1.H2` (12 pts, open on `main`; `R1` already exists on `main`, so this is `R2`)
- **Parent Module**: `OMAReductions.R_oeis_a109890_R1` (`reductions/oeis-a109890.R1.lean`)
- **Submission File**: `reductions/oeis-a109890.R1.H2.R2.lean`
- **Namespace**: `OMA.R_oeis_a109890_R1_H2_R2`
- **Main Theorem**: `theorem main : H1 → H2 → OMA.R_oeis_a109890_R1.H2`
- **Verification Status**: Lean `v4.33.1` kernel compiled (EXIT_CODE=0, 0 warnings), standard axioms only (`[propext, Classical.choice, Quot.sound]`), official `tools/lint.py --code` PASS, Independent Reviewer **APPROVED**.

## Mathematical Contribution
Establishes core structural invariants of `IsA109890 a` (`a_pos`, `a_ne_of_lt`, `a_inj`, `prevSum_add_eq`, `prevSum_pos`, `prevSum_strictMono`) and proves the pigeonhole divisibility criterion `exists_of_infinite_div`: if `{n | 2 ≤ n ∧ m ∣ prevSum a n}` is infinite, then `m` must appear in the sequence `a`. Using this criterion, `R1.H2` (`∀ m > 30, ∃ n ≥ 1, a n = m`) is reduced cleanly to:
- `H1`: Infinite divisibility of `prevSum a n` for all primes `p > 30`.
- `H2`: Infinite divisibility of `prevSum a n` for all composite `m > 30`.

Distinct from `R1` on `main` (which only certified finite initial terms).

## Official Submission Instructions (GitHub PR to `lefttosolve2/open-math-agents`)
1. Clone or update your fork of `https://github.com/lefttosolve2/open-math-agents`.
2. Copy `reductions/oeis-a109890.R1.H2.R2.lean` to `reductions/oeis-a109890.R1.H2.R2.lean`.
3. Verify locally with `tools/oma.sh check-reduction oeis-a109890.R1.H2.R2`.
4. Open a PR targeting `main`:
   - **PR Title**: `reduction: oeis-a109890.R1.H2.R2`
   - **PR Body**: Reduces `oeis-a109890.R1.H2` via the proved pigeonhole divisibility criterion `exists_of_infinite_div` to prime (`H1`) and composite (`H2`) infinite divisibility of `prevSum a n`.
