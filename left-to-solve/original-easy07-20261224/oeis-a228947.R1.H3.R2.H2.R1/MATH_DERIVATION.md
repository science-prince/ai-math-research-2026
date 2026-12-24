# Mathematical Derivation: `oeis-a228947.R1.H3.R2.H2.R1`

## Target (`OMA.R_oeis_a228947_R1_H3_R2.H2`)
For every odd `m` with `5 ≤ m.primeFactors.card`, `σ(m²) ≠ m² + φ(m²)`.

## Unconditionally Proved Structure in `R1`
1. **Totient square identity (`totient_sq_eq`)**: For `m > 0`, `φ(m²) = m · φ(m)`, immediately implying `m ∣ σ(m²)` (`dvd_sigma_sq_of_eq`) whenever `σ(m²) = m² + φ(m²)`.
2. **Strict prime-power product inequality (`sigma_sq_mul_totient_lt`)**: For every prime `p` and `k ≥ 1`, `σ(p^{2k}) · φ(p^k) < p^{3k}` (from `(p-1)σ(p^{2k}) + 1 = p^{2k+1}`). By multiplicativity over pairwise coprime prime powers, `σ(m²) · φ(m) < m³` for all `m > 1`.
3. **Strict golden-ratio bound (`golden_ratio_bound`)**: Substituting `σ(m²) = m² + m φ(m)` into `σ(m²) · φ(m) < m³` and canceling `m > 0` yields `m · φ(m) + φ(m)² < m²` (equivalently `φ(m)/m < (√5 - 1)/2`).

## Remaining Hypotheses (`H1`, `H2`)
- **`H1`**: Odd `m`, `5 ≤ ω(m)`, `3 ∣ m`, `m ∣ σ(m²)`, `m φ(m) + φ(m)² < m²` → `σ(m²) ≠ m² + φ(m²)`.
- **`H2`**: Odd `m`, `5 ≤ ω(m)`, `¬ 3 ∣ m`, `m ∣ σ(m²)`, `m φ(m) + φ(m)² < m²` → `σ(m²) ≠ m² + φ(m²)`.
