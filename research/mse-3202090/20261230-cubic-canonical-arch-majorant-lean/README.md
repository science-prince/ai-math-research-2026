# Canonical geometry and exact constants for the cubic archimedean majorant

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. Actual kernel integration for the exact cubic leaf; **not** a complete registered Lean proof or an official stock check.

- **CubicCanonicalArchCapacity:** the literal quotient/remainder rows form the full rectangle; the exact Cauchy bound applies independently to both coordinates of the same injective selected columns, with column axes swapped in the first-coordinate calculation. It also proves \(2P=(K-1)KL\) for the literal degree list.
- **CubicPermutationMajorant:** the actual complete signed list has exactly \(N!\) terms, each sign has unit magnitude, and the polynomial prefactor is exactly the product of the row powers over their factorials.
- **CubicArchArgumentBridge:** field-centered dot products are the checked doubled integer Cauchy sums divided by two. For the literal \(X_j-C\) the real/complex magnitude bounds on the two permutation arguments become \(|\ell|(mG_1+G_2)\), \(|\lambda|G_1\). The common center cancels because the exact phase sum is zero. No separate bound for individual exponential rows is substituted.
- **CubicCanonicalArchMajorant:** plugs those capacities and the exact \(N!\) factor into the actual determinant bound. The scalar Taylor/majorant laws and generic Magnitude remain explicit, as does a uniform bound on the polynomial prefactor for the chosen columns.
- **CubicBivariate750ExactLean:** the paper constants (including all endpoint groups for the root/log, rank, band, error and final normalized inequality) are checked with kernel rational arithmetic and the existing 50-term exponential brackets. It also checks the integer six-phase gap \(J-160000P=2061276K^2\) and \(750^3=421875000\). This exact arithmetic does not by itself prove the real analytic substitutions into those brackets.

The work does not change the paper-and-computation closure. Instantiating actual real and complex roots, logarithms and exponentials, the polynomial gain over the actual column distribution, the final norm comparison, and the full kernel sieve remains necessary for a complete formal proof.

## Replay

Original Lean 4.33.1, from this directory:

```bash
set -o pipefail
python3 ./replay.py | lean --stdin
```

Actual original Lean: EXIT 0, 18.846 seconds, 369 axiom audit declarations; 32 are new. No warnings, errors, `sorry`, or `native_decide`. Audit output contains only the listed standard axioms `propext, Classical.choice, Quot.sound` or no axioms. Frozen raw log included. Exact stdin SHA-256: `72b4b3a2ba6aa39c4905c0bea9f506312bff7c5550314df0c04e6d910eda4627`.

| File | SHA-256 |
| --- | --- |
| `CubicCanonicalArchCapacity.lean` | `1af389b9abbdba86eea83e6968ff77db88b62432d383c0bab8199aefcb78d636` |
| `CubicPermutationMajorant.lean` | `9840822904eb313a11410aa52edbbb5f0c668ffd881776863524ae3f9054ca95` |
| `CubicArchArgumentBridge.lean` | `dfa047b037910c0716163c3f09e02ef4c4e16e9b95bf943555652cf883025b95` |
| `CubicCanonicalArchMajorant.lean` | `f597a657fe5bfc66d248bd0aadb5164d7837129a5f83d6de1f6fe7a0200912ed` |
| `CubicBivariate750ExactLean.lean` | `cf718b58ee307bf15311209154a948f52933bacb5617cfdecf6ed6541566f8ba` |
| `CubicCanonicalArchMajorant.actual.log` | `1cf65c890e4f441933c5ce72fa586731d299e3e9b03c633eebc0afe787af0c25` |
