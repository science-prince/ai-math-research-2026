# Actual complete determinant for Laurent rank and bivariate Taylor coefficients

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. This is one integrated strict Lean kernel stage for the exact cubic leaf. It does not constitute the full Lean proof, a bypass of the official stock checker, or an official submission.

## What was discharged

The supplied determinant-law assumptions in the earlier rank and bivariate coefficient modules are removed for a concrete **complete signed permutation sum**:

1. Recursive insertion enumerates exactly the permutations of the finite index list, with no repeated functions. The sign is the parity of the inversion count, and any swap of distinct positions reverses it. Inverting the column permutation identifies the actual numerical definition with the literal row-oriented Leibniz sum.
2. Equal rows or columns annihilate this sum in characteristic not two; the row scaling and row/column linear combination formulas are proved from the permutation sum. In particular a nonzero right null vector forces the determinant to vanish.
3. The first-column pivot expansion, column interchange, and exact sequential row elimination yield the actual converse for a square matrix: a vanishing determinant has a nonzero left null vector. This connects the earlier fraction-free rank logic to the same complete determinant.
4. `actual_laurent_minor_complete` now selects a nonzero minor of the literal binomial grid without requiring abstract determinant rules. `actual_bivariate_complete_determinant_zero` proves the finite bivariate coefficient support bound for that same concrete determinant, also without abstract alternating or scaling hypotheses.

This route needs no `Mathlib.Matrix.det` lemma; it is a direct proof from its own finite Leibniz definition, **not** a claim that the separate Mathlib adapter was run. The open input obligations for the larger proof are the actual root/cubic-order and ordered-real ratio instantiations, explicit size and parameter bounds, the identification with the convergent complex analytic series and its final norms, and the complete finite prime-base kernel sweep. No new prime-base range is claimed here.

## Reproduce the kernel run

Unmodified Lean 4.33.1 release at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The replay builds exact stdin from all early modules and these new fragments. Its final SHA-256 assertion was separately exercised.

```sh
set -o pipefail
python3 replay.py | lean --stdin
```

[Actual log](CubicActualRankAndCoefficients.actual.log): **EXIT0 in 19.861 seconds**, 257 standard-only axiom audits (77 new; existing archived dependency audits not recounted). Exact source/stdout SHA-256:

- `CubicCompletePermutations.lean`: `11659266d7551c587f062606b475e4fd7647ccd76faa78091032c3c0552e8412`.
- `CubicDeterminantListLaws.lean`: `f70820d22a750d94ba46bc5156b90210a58470c05fddd0c8068b3f2364200d08`.
- `CubicDeterminantColumnLaws.lean`: `2e4a267cb2fee1fbdc7a01d41b48edaebe0273081e63152511e4f1b3ce925028`.
- `CubicNumericActualDet.lean`: `1ab767406b1bced2c87850c6dd617d1a52b59629ddde09fd4eb141cbb1df6382`.
- `CubicDeterminantPivot.lean`: `1bb1b081f767d0f493706db3e357d017d84033280489e1935da3cf6257a2eba7`.
- `CubicDeterminantElimination.lean`: `65b5824bf78950200dcc6b5c181238e946751f01a88842a5bf83e66aa0d1fe00`.
- `CubicActualRankAndCoefficients.lean`: `760d3f79ee152a05374bf3bdf5bae49e2d74c1b659cb6f1bbafaea59c4ce929d`.
- `CubicActualRankAndCoefficients.actual.log`: `f1f76301b580b4b0539df5755c95176495905f0fba26210c65e3155001c16fc6`.
- `full exact stdin`: `01c895c549893322cd22951a82b1c3f9bff219bbefca7acfe5611e34e6ad4e80`.

The separate [mathematical leaf certificate](../20261230-complete-cubic-leaf-proof/) remains a paper argument plus independently replayed exact finite computations, not official or full kernel acceptance.
