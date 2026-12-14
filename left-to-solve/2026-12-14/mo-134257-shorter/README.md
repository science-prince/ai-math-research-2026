# MO 134257: two shorter Lean step proofs

These replace two existing proofs, not the original conjecture.

| Exact step | Upstream normalized body | New body | Lean source SHA-256 |
|---|---:|---:|---|
| `mo-134257.R1.H1.R1.H1` | 49297 | 25357 | `2e11d721ee6f9dca29a4b122b9b59cdd0e9062304e88d0ec6813b75859640ebc` |
| `mo-134257.R1.H2.R1.H1` | 67687 | 43608 | `3c2d30f5d8bf6046ff686b29bb1331a478e865e70824e5f84af31ee87092307e` |

The first proof uses fourth and eighth cyclotomic factors and a constant-8 Bézout identity in the crossing-order-three obstruction instead of classifying 5,13-smooth possibilities. The second uses fourth cyclotomic factors and Legendre-symbol signs to extract the extra 2-adic bit, then certifies 31 finite triples from 16 periodic powers, retaining the unbounded exponent via periodicity.

Both exact files were accepted by the unmodified OMA checker on Lean 4.33.1 (OMA `36e61acce93bc75b543070772b51330c050b58d7`, FC `9097e2f90e66d2f6244209cb1c07f7120d17ec53`); guard OK; axioms only `propext`, `Classical.choice`, `Quot.sound`. The B replay audit is `cf0f3a1766e9382eb6a5501b907896a0`. The pinned upstream target proofs were rechecked before filing.
