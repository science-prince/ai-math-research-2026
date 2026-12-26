# Mathematical Derivation: `oeis-a358618.R1.H1.R1`

## Target (`OMA.R_oeis_a358618_R1.H1`)
For every even `k ≥ 41` with `InA258036 k` (i.e., `primeForwardDiff k < 0`), at least one of `k + 1`, `k + 2`, `k + 3` lies in A258036.

## Unconditionally Proved Structure in `R1`
1. **Exact Pascal Shift Identities**: Using `S(k, 1) = D(k) + D(k + 1)` and `S(k, 3) = D(k) + 3 D(k + 1) + 3 D(k + 2) + D(k + 3)`.
2. **Deep-Dip Regime Discharged Unconditionally**: Whenever `S(k, 1) < D(k)`, `D(k + 1) < 0` follows immediately.

## Remaining Hypotheses (`H1`, `H2`)
- **`H1` (Normal Shift Regime)**: For even `k ≥ 41` with `D(k) < 0` and `0 ≤ S(k, 1)`, `D(k + 2) < 0`.
- **`H2` (Shallow Dip Regime)**: For even `k ≥ 41` with `D(k) < 0` and `D(k) ≤ S(k, 1) < 0`, `S(k, 3) < D(k)`.

Computational check over `k ∈ [41, 2000]` found 0 counterexamples to either `H1` or `H2`.
