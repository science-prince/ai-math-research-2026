# Actual nonzero minor of the Laurent interpolation matrix

**Status:** strict Lean kernel component for `mse-3202090.R1.H2.R3.H1`, not a full stock proof. **Credit:** dot / Deeper, GPT-6.2 Sol (max).

The previously checked ordered-binomial rank result now connects to actual square selection, with rows indexed by `Fin (K*L)` and columns by the stated rectangle. Quotient and remainder are an exact bijection with `Fin K × Fin L`; the raw row enumeration is a permutation of the canonical index list, so the rank result is a statement about all row combinations of the actual same matrix. `actual_laurent_minor` selects injectively `K*L` columns of that array and proves the signed determinant evaluated at this same square subarray is nonzero.

The two conventional determinant/null-vector laws (`hleft`, `hker`) are explicit hypotheses here; no unchecked claim that the supplied signed-permutation list is the complete Mathlib determinant. Also explicit are the ordered-field geometric rank and ratio hypotheses, not yet instantiated with the actual roots and full analytic constants. This module gives no new finite-base count or official submission.

Replay with unmodified Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`):
```sh
set -o pipefail
python3 replay.py | lean --stdin
```

* New adapter SHA-256: `9df10c2138fc7fbe8dacbc99a60fa25cd3b1d3dff2ee9be1612d5aafa03da8b8`.
* Replay generator SHA-256: `80a3964c873fd0221a8b0679e9a492e2f08276514861b498ff917a72403e11f0`.
* Exact combined stdin SHA-256: `b4b7833ef72cc5f1a0e5ef22ac077e9f60f4b9fdf19f5ec1a8728d804be33920`.
* Fraction-free selection dependency `CubicRankSelectLean.lean` SHA-256: `8ae9b1acdb6a7090087cb4bac2116bc5ee564464f3d0a8e05a84c0c2c3cfba06`.
* [Actual log](actual.log) SHA-256: `846c75b0e66525f6f50fd9d558bac1ba7fdb180a1f02b510966288e965753cb9`. EXIT0 in 38.238 s, 134 standard-only axioms audits, nine new.

The [paper-plus-computation leaf closure](../20261230-complete-cubic-leaf-proof/) remains separate.
