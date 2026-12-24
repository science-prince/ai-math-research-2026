# LeftToSolve Verified Reduction: `mo-262802.R2.H2.R1`

- **Target Problem**: `mo-262802.R2.H2` (15 pts, open on `main`, no prior `R1`; open PR #272210 exists)
- **Parent Module**: `OMAReductions.R_mo_262802_R2` (`reductions/mo-262802.R2.lean`)
- **Submission File**: `reductions/mo-262802.R2.H2.R1.lean`
- **Namespace**: `OMA.R_mo_262802_R2_H2_R1`
- **Main Theorem**: `theorem main : H1 → H2 → OMA.R_mo_262802_R2.H2`
- **Verification Status**: Lean `v4.33.1` kernel compiled (`COMPILE_EXIT=0`, 0 warnings), standard axioms only (`[propext, Classical.choice, Quot.sound]`), official `tools/lint.py --code` PASS, Independent Reviewer **APPROVED**.

## Mathematical Contribution
From $x^{2b+1} + (x + z)^b = z^{b+1}$ with $0 < x < z$, $3 \le b$, $\gcd(x, z) = 1$, $z \mid x^{b+1} + 1$, and $z = 1 + kx$, $k \equiv b \pmod x$:
1. **Eliminates `x = 1`** (`x_ne_one`): `z ∣ 2` and `1 < z` force `z = 2`, contradicting `2^(b+1) < 3^b` for `b ≥ 3`.
2. **Constrains `x = 2`** (`x_eq_two_imp`): proves `x = 2 → Even b ∧ z % 24 = 9` (via mod 3 and mod 8), giving unconditional **`3 ≤ x`** for `Odd b` (`H2`).
3. **Exact mod `x^3` binomial obstructions**:
   - `mod_x_cube_eq`: `((1 + (k + 1) * x : ℕ) : ZMod (x ^ 3)) ^ b = ((1 + k * x : ℕ) : ZMod (x ^ 3)) ^ (b + 1)`
   - `mod_x_sq_dvd`: `(x : ℤ) ^ 2 ∣ 2 * ((k : ℤ) - b) + (b : ℤ) * (b + 1) * x`
   - `mod_x_cube_linear`: `(2 : ZMod (x ^ 3)) * z = 2 + 2 * (b : ZMod (x ^ 3)) * x - (b : ZMod (x ^ 3)) * ((b : ZMod (x ^ 3)) + 1) * x ^ 2`
4. Splits cleanly on `Even b` (`H1`, 578 chars) vs `Odd b` (`H2`, 552 chars).

## Official Submission Instructions (GitHub PR to `lefttosolve2/open-math-agents`)
1. Copy `reductions/mo-262802.R2.H2.R1.lean` to `reductions/mo-262802.R2.H2.R1.lean`.
2. Verify with `tools/oma.sh check-reduction mo-262802.R2.H2.R1`.
3. Open a PR targeting `main` titled `reduction: mo-262802.R2.H2.R1`.
