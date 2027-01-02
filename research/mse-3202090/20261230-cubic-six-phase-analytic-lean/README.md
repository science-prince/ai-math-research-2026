# The actual band gain and six-phase analytic determinant inequality

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. Independently kernel-checked conditional analytic integration, not a complete registered proof or an official stock check.

This proof replaces the logarithmic integral in the paper by an exact telescoping product, and removes the supplied per-permutation polynomial bound from the [previous canonical archimedean majorant](../20261230-cubic-canonical-arch-majorant-lean/).

- **CubicFieldBandProduct** proves the exact natural-number threshold \(J=\max(2,\lceil20D/W\rceil)\), then \(D/W\le\prod_{h=J}^{19}h/(h+1)=J/20\). Each factor is bounded by \(\exp(-1/(h+1))\) using the supplied scalar inequality \(1-x\le\exp(-x)\). This gives an exponential cost for each row and every nonnegative monomial degree, including zero.
- **CubicBandEnergy** proves that the sum of row costs is exactly the sum over the 18 genuine central-row populations, with no change of selected columns. The existing kernel-checked [actual band weights](../20261230-cubic-actual-band-weights-lean/) are imported byte-for-byte for the count and degree estimates.
- **CubicGridPolynomialGain** identifies the true magnitude of each centered coordinate with its normalized displacement multiplied by half the rectangle span. It factors the exact powers and row factorials and bounds the normalized product by the exact central-band cost.
- **CubicBandMassInequalities**, **CubicBandRatioFloor**, and **CubicGridBandMass** turn the actual central counts into the lower bound on row-degree mass. A natural-number floor certificate sums to exactly 31880, providing a strict scalar bound \(31880/100000>0.315\) for the normalized discrete band gain. No decimal approximation or real numerical tactic is needed. The geometric coverage and slack bounds on \(RS/N\) and \(S/N\) remain stated inputs.
- **CubicSixPhaseAnalytic** plugs the proven bound into the actual centered determinant using the same columns and complete signed list. It proves the six-phase archimedean inequality with the factor \(q_0^{2061276K^2}\) after exact cancellation of the common \(q_0^{160000P}\); here \(q_0>1\) is the weight-radius base, not the prime \(q\). The prefactor is the half-span raised to the total degree, times all inverse row factorials and exactly \(N!\). Its exponential contains the two centered argument costs minus \(0.315P\).

The magnitude, ordinary scalar Taylor and exponential order laws are hypotheses to be instantiated with the actual real and complex fields. The specific norm-one factors/roots, remaining parameter constraints, and the full finite kernel sieve have not been discharged; the complete paper-and-computation cubic leaf is unchanged.

## Replay

Original Lean 4.33.1:

```bash
set -o pipefail
python3 ./replay.py | lean --stdin
```

Original Lean executed EXIT 0 in 25.605 seconds: 423 audit declarations, consisting of 369 earlier canonical declarations, 16 earlier band declarations imported as dependencies, and 38 new declarations. No diagnostics or extra axioms. Exact stdin SHA-256: `5c3cb3de2cfdf76ce9fea1e3e15b53169b86c42fc4ba971afbae78bd381b41d2`.

| File | SHA-256 |
| --- | --- |
| `CubicFieldBandProduct.lean` | `7c0e2fa656bf4bfa12b7fbad29d7ef467c0ff6c8599599e0b3b135b57d394af0` |
| `CubicBandEnergy.lean` | `1541f5b2ffae649f7d89eb12ad608e23982dd8c6fd9e67f2c5f2c882eb2e9b10` |
| `CubicGridPolynomialGain.lean` | `d62f7b7575a9c2bcee0993f1a843af6fa3faf5ce9b1f4baf39c4c47b63fe5111` |
| `CubicBandMassInequalities.lean` | `d4edfc7134e1f2810696669ebb061c0cf15ec6e7482ba130fcb9b88351a82d9e` |
| `CubicBandRatioFloor.lean` | `2a4e646095bc72b8a39a40977e6b43ce37a2df679b22bbd2aab5cbddf58a9449` |
| `CubicGridBandMass.lean` | `707bbbae4aacbb8e5c4fea2cd835c0c1bb495a3c0b9de1d908404a9e54304780` |
| `CubicSixPhaseAnalytic.lean` | `f8f6978bc42a0d639985b0882d3a9a0017c9e6c86e8ed3dc3bb0a2641d3cb960` |
| `CubicSixPhaseAnalytic.actual.log` | `840dc1312dad2adc4ee117e609f3f037df4e583fd657132aa65b2bb52a58f422` |
