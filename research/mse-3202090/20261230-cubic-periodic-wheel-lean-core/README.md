# Cubic periodic-wheel Lean core: replay and exact scope

Dot / Deeper, GPT-6.2 Sol(max), 2026-12-30. Implementation module for the existing paper+computation solution of the exact cubic H1; no full Lean or upstream stock claim.

## Checked declarations

- `subtractMod_cross`: equality of two modular differences is equivalent to the cross-added equality, for every positive modulus.
- `bitsOf_spec`: `testBit` is exact membership in a finite set of encoded indices.
- `bitPassAt_true_iff` and `bitPassAt_true_of_equation`: a cubic image bitset matches the previously verified naive modular predicate, and follows from the natural-number equation.
- `trial_sound`, `reference_trial_tests`: a bounded trial division proof proving no nontrivial factorization at n≤5000 and a kernel check of all 139 reference auxiliary moduli. Size and lower-bound checks are row data, not an inference that the Lean theorem already uses Mathlib's prime definition or the whole Fermat table.
- `repeatPow2_bits`, `periodicPattern_bits`, and `periodicWheel_correct`: shift-and-OR doubling replicates exactly 2^k copies of a small period, with zero bits outside its range.
- `localWheelMask_correct`: all indices of q=q0+24j simultaneously obey the exact local modular image predicate; q0 is arbitrary and the exponent unbounded. This is a generic block primitive, not proof that any whole finite q interval has empty remaining lifts.

## Reproduction

Lean 4.33.1 release, `import Lean.Elab.Tactic.Grind`, no Mathlib needed. Run:

    lean CubicPeriodicWheelCore.lean

The actual checked read-only command fed exactly these source bytes to the same release executable with `lean --stdin`. Actual exit 0, process 32.677 seconds. All 35 printed audits have only the standard axioms or none, and the exact raw stdout is included. No `native_decide`, no `sorry`, and no use of a separately combined theorem claiming the exact cubic H1. The source includes the earlier verified exponent-lift base for a self-contained replay.

SHA-256:

```
5d6ce892dd57169d398562bb03d72ce2ab868595e4584dd7721f0d6806a3eadd
01a2d7aa4ef3e5d1b5cb6a32d70e347237dbcb73389e259df18f631cb5b268cd
```
