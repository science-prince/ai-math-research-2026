# LeftToSolve Verified Reduction: `mse-2749067.R1.H1.R1`

- **Target Problem**: `mse-2749067.R1.H1` (21 pts, Wilson-prime branch, open on `main`, no prior `R1`)
- **Parent Module**: `OMAReductions.R_mse_2749067_R1` (`reductions/mse-2749067.R1.lean`)
- **Submission File**: `reductions/mse-2749067.R1.H1.R1.lean`
- **Namespace**: `OMA.R_mse_2749067_R1_H1_R1`
- **Main Theorem**: `theorem main : H1 → H2 → OMA.R_mse_2749067_R1.H1`
- **Verification Status**: Lean `v4.33.1` kernel compiled (`EXIT_CODE=0`, 2 benign `exponentiation.threshold` warnings), standard axioms only (`[propext, Classical.choice, Quot.sound]`), official `tools/lint.py --code` PASS, zero extra `def`s (only `def H1` and `def H2`), Independent Reviewer **APPROVED**.

## Mathematical Contribution
From $m! = 100x^2 + 20x$ (`m! + 1 = (10x + 1)^2`) and the Wilson-prime hypotheses `20 ≤ m`, `(m+1).Prime`, `(m+1)^2 ∣ m! + 1`:
1. **`dvd_10x1`**: Proves `m + 1 ∣ 10 * x + 1`.
2. **Eliminates `m = 562` (`m + 1 = 563`, the only known Wilson prime ≥ 21)**: Proves `ne_562` directly via `q = 562 + 7 = 569` (prime) and Euler's criterion (`pow_284_3595_mod_569 : 3595 ^ 284 % 569 = 568`, so `3595` is a QNR mod `569`), using only `private lemma`s (no `private def powMod`).
3. **Four infinite-family Wilson quadratic-residue obstructions**: `q = m+4, m+5, m+6, m+7` prime ⇒ `42, 138, 30, 3595` are squares mod `q`.
4. **Exact 5-adic & 2-adic divisibilities**: `5 ^ (v_5(m!) - 1) ∣ x` and splits cleanly on `Even x` (`H1`: `2 ^ (v_2(m!) - 2) ∣ x`) vs `Odd x` (`H2`: `2 ^ (v_2(m!) - 2) ∣ 5 * x + 1`).

## Official Submission Instructions (GitHub PR to `lefttosolve2/open-math-agents`)
1. Copy `reductions/mse-2749067.R1.H1.R1.lean` to `reductions/mse-2749067.R1.H1.R1.lean`.
2. Verify with `tools/oma.sh check-reduction mse-2749067.R1.H1.R1`.
3. Open a PR targeting `main` titled `reduction: mse-2749067.R1.H1.R1`.
