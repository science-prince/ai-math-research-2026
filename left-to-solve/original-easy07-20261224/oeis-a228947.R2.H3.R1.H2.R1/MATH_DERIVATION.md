# Mathematical Derivation: `oeis-a228947.R2.H3.R1.H2.R1`

## Target (`OMA.R_oeis_a228947_R2_H3_R1.H2`)
For every odd `m` with `4 ≤ ω(m)`, `¬ 3 ∣ m`, and `m ∣ σ(m²)`, `σ(m²) ≠ m² + φ(m²)`.

## Unconditionally Proved Structure in `R1`
1. **Strict golden-ratio bound (`golden_ratio_bound`)**: `m · φ(m) + φ(m)² < m²` (so `φ(m)/m < 5/8`, since `5/8 + (5/8)² = 65/64 > 1`).
2. **Forced divisibility by both `5` and `7` when `ω(m) = 4` (`five_and_seven_dvd_of_card_four_not_three_dvd`)**: Sorting the 4 distinct odd prime factors `p₀ < p₁ < p₂ < p₃` with `p₀ ≥ 5`:
   - If `5 ∤ m`, then `p₀ ≥ 7, p₁ ≥ 11, p₂ ≥ 13, p₃ ≥ 17`, giving `φ(m)/m ≥ (6/7)(10/11)(12/13)(16/17) > 5/8`, contradiction.
   - If `7 ∤ m`, then `p₀ ≥ 5, p₁ ≥ 11, p₂ ≥ 13, p₃ ≥ 17`, giving `φ(m)/m ≥ (4/5)(10/11)(12/13)(16/17) = 1536/2431 > 5/8`, contradiction.
   Thus `5 ∣ m ∧ 7 ∣ m` is unconditionally forced in the `ω(m) = 4` branch.

## Remaining Hypotheses (`H1`, `H2`)
- **`H1`**: `ω(m) = 4` with `¬ 3 ∣ m`, forced `5 ∣ m` and `7 ∣ m`, `m ∣ σ(m²)`, and `m φ(m) + φ(m)² < m²` (note: only 34 prime 4-tuples `(5, 7, p₃, p₄)` survive, all eliminable by exact rational monotonicity).
- **`H2`**: `5 ≤ ω(m)` with `¬ 3 ∣ m`, `m ∣ σ(m²)`, and `m φ(m) + φ(m)² < m²`.
