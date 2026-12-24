# Mathematical Derivation: `oeis-a358618.R1.H2.R1`

## Target (`OMA.R_oeis_a358618_R1.H2`)
For every odd `k ≥ 41` with `InA258036 k` (i.e., `primeForwardDiff k < 0`), at least one of `k + 1`, `k + 2`, `k + 3` lies in A258036.

## Unconditionally Proved Structure in `R1`
1. **Exact Pascal Shift Identities**: Let `D(n) = primeForwardDiff n` and `S(k, m)` be the `m`-shifted alternating sum. We prove unconditionally:
   - `S(k, 1) = D(k) + D(k + 1)`
   - `S(k, 3) = D(k) + 3 D(k + 1) + 3 D(k + 2) + D(k + 3)`
2. **Deep-Dip Regime Discharged Unconditionally**: Whenever `S(k, 1) < D(k)`, it follows immediately from `S(k, 1) = D(k) + D(k + 1)` that `D(k + 1) < 0`, so `InA258036 (k + 1)` holds directly.

## Remaining Hypotheses (`H1`, `H2`)
- **`H1` (Normal Shift Regime)**: For odd `k ≥ 41` with `D(k) < 0` and `0 ≤ S(k, 1)`, `D(k + 2) < 0`.
- **`H2` (Shallow Dip Regime)**: For odd `k ≥ 41` with `D(k) < 0` and `D(k) ≤ S(k, 1) < 0`, `S(k, 3) < D(k)` (which forces at least one of `D(k + 1), D(k + 2), D(k + 3)` to be negative).

Computational check over `k ∈ [41, 2000]` found 0 counterexamples to either `H1` or `H2`.
