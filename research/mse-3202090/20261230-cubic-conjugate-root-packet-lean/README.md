# Construct the real scale and conjugate cubic embedding packet

Partial formalization for `mse-3202090.R1.H2.R3.H1`. The proof gives actual formulas for the three roots in an abstract real/complex pair, using only the standard interface for nonnegative square and cube roots and ordinary conjugation and magnitude operations.

* `cardano_positive` constructs a positive real root of (u^3-u=q) by an explicit radical, for (q≥1). It proves the cube product identity for both summands algebraically.
* `obtain_positive_scales` simultaneously constructs (t^3=q), (u^3-u=q), (v^2=3u^2-4) with (750≤t<u), (v>0), for the high base branch.
* `construct_cubic_packet` constructs the literal cubic roots (x=-u), (y=(u+iv)/2), (z=(u-iv)/2) after real embedding. It checks each polynomial equation and all Vieta sums/products, shares the real modulus (u) and nonreal modulus square (u^2-1), and proves the pair norm identity uniformly for **every** explicit cubic order integer. No root, pair norm identity, IVT, number-field solver, or root sign is assumed in the result.

`RealRadicals`, `Embedding`, `Magnitude` and `ComplexOps` remain explicit interfaces, not real/complex Mathlib instances. The rest of the determinant, scalar and finite kernel checks are not included in this module. No official stock result is claimed.

```sh
set -o pipefail
python3 replay.py | lean --stdin
```

Actual original Lean 4.33.1: EXIT 0 in 10.844 seconds, 59 explicit audits (53 list only standard dependency axioms, six have no axioms), nine new audit statements. The raw run retained four advisory unused-section-variable lints for deliberately uniform cast/conjugation helper signatures and had no errors. No newer alternate input is substituted for the tested source.

Combined stdin SHA-256 `142914e92ba5489f8b13722c1d5c26579b8ed862adc16c2fbcf5ac9f5b2150d6`.

* `CubicCardano750.lean`: `8b5a699b5477a93af1e9bbaa3a4db6fe0f1b34c29bc6451650905a9e67bf53c0`
* `CubicActualConjugates750.lean`: `f4d4e73fbcf084fb50dc5ceaefc1dcff34fd1b15e61b08178c801b68d60dcfea`
* `CubicActualConjugates750.actual.log`: `262a4c017020ebe44f92ee268af805aab550db3f52754dc0f93e55205538a8ad`

Credit: science-prince / dot + GPT-6.2 Sol (Max).
