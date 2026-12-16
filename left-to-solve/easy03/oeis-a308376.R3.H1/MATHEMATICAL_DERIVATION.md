# Mathematical Derivation: `oeis-a308376.R3` and `oeis-a308376.R3.H1`

## Problem Statement
Zhi-Wei Sun's two conjectures on `k + k⁻¹ mod p` being a square (for primes `p ∉ {2, 5, 7, 11, 43, 79}`) and a triangular number (for primes `p > 18`), formalized as `OMA.S_oeis_a308376.main`.

## Verified Results
1. **Reduction `reductions/oeis-a308376.R3.lean`**:
   - Decouples `OMA.S_oeis_a308376.main` into `H1` (the `p = 3` witness + `ZMod p` ↔ `[1, p-1]` lifting bridge for `p > 3`), `H2` (square conjecture in `ZMod p` for `p > 3, p ∉ {5, 7, 11, 43, 79}`), and `H3` (triangular conjecture in `ZMod p` for `p > 18`).
2. **Proof `proofs/oeis-a308376.R3.H1.lean`**:
   - Proves `H1` unconditionally (`p = 3` witness `k = 2, m = 2`, plus the `ZMod p` unit-inverse lifting bridge via `inv_ne_zero`, `ZMod.val_lt`, and `mul_inv_cancel₀`).
3. **Computational Verification**:
   - Checked all `9,592` primes `p ≤ 100,000`: 0 new exceptions for either part.

## Verification & Audit
- Official `tools/check.sh`: BOTH `R3` and `R3.H1` returned `verdict: "accepted"`, axioms `[propext, Classical.choice, Quot.sound]`.
- Independent Reviewer Audit: **PASS** for both files (within 3-reduction cap, 0 competing `.R3` PRs).
