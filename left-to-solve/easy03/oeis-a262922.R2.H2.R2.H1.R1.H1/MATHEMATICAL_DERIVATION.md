# Mathematical Derivation: `oeis-a262922.R2.H2.R2.H1.R1.H1`

## Problem Statement
Prove the official open leaf `OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H1` on `lefttosolve2/open-math-agents` `main`:
In any affine tail of the gcd recurrence `sequence R u` (`4 ≤ R`, `0 < u`, `R + 3 ≤ T`, `2 ^ R ≤ 24576 * T`) with a unique reset class (immediately followed by a flat class of constant value `C > 0`) and at most two dividing residue classes modulo `T`, derive `False`.

## Proof Outline (902 lines, Lean 4.33.1)
1. **Consecutive Additive Bound (`hit_even`, `four_consec_div`)**: Three consecutive additive steps cannot start at an even index (parity flip), so every block of 4 consecutive indices contains at least one dividing step (`gcd(a(i), i+2) ≠ 1`).
2. **Affine-Lane Dichotomy (`affine_lane`, `lane_add_all`, `lane_div_const`)**:
   - Any residue class mod `T` that adds at two indices adds at all indices in the tail, increasing the slope by `+T`.
   - Any non-reset residue class that divides at all indices in the tail has constant gcd `g ≥ 2` with `g ∣ T`, scaling both intercept and slope by `1/g`.
3. **Period Collapse (`T ∈ {7, 8}`)**:
   - The unique reset class `m0` is dividing (`a(m0 + kT + 1) = C < m0 + kT + 2`), so at most one index `j ∈ {1, ..., T-1}` per block can divide.
   - If `T ≥ 9`, `four_consec_div` on `[1..4]` and `[5..8]` produces two distinct dividing indices in `[1, T-1]`, contradiction. Since `T ≥ R + 3 ≥ 7`, this forces `T = 7` or `T = 8`.
4. **Exact Case Elimination (`finish_T7`, `finish_T8`)**:
   - **`T = 7`**: `four_consec_div` on `[1..4]` and `[3..6]` forces the unique non-reset dividing class to be `r1 ∈ {3, 4}` with `g = 7`. Substituting into the reset equation `7 * a(m+7) = b(m+7) * (m+9)` yields `C + 23R = 53` (for `r1 = 3`) or `C + 17R = 36` (for `r1 = 4`), both impossible for `C ≥ 1, R ≥ 4`.
   - **`T = 8`**: `four_consec_div` on `[1..4]` and `[4..7]` forces `r1 = 4` with `g ∈ {2, 4, 8}`. Multiplying the reset equation by `g` eliminates `m` and yields `C + 3R + 3Rg = 18 + 6g`, impossible for `C ≥ 1, R ≥ 4, g ≥ 2`.

## Verification & Audit
- Official checker (`tools/check.sh`): `verdict: "accepted"`, `OMA guard: ok`, axioms strictly `[propext, Classical.choice, Quot.sound]`.
- Independent Reviewer Audit: **PASS**.
