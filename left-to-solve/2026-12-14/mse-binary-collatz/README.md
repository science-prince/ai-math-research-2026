# Left to Solve: binary residues and finite routing

- `mse-214319.R2`: the earliest counterexample forces a window of coprime denominators that are powers of seven dropping by 49. Two unproved estimates exclude the two resulting square classes. This is a reduction, not a proof of the original conjecture. Independent of the parity split in upstream #265882.
- `mse-5038841.R1.H1`: deterministic routing by residues modulo 51 certifies that each start from 1 through 999 reaches 1 in at most 60 legal steps. Official normalized proof length 665 → 396. This is the existing finite leaf only, not a global Collatz result; unlike the plain-Collatz route in upstream #126671.

The unmodified official checker, with Lean 4.33.1, accepted both exact source files before submission. Axiom audit: propext, Classical.choice, Quot.sound. Audit references: 56e1287450ba596e8b96ecfe5057a5cf and edf02adeeb58ad668aca3f3e6a56ac12.
