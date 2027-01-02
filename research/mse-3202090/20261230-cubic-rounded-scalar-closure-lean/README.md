# Rounded geometry and terminal scalar contradiction

Partial Lean 4.33.1 for `mse-3202090.R1.H2.R3.H1`. This package verifies the entire final ordered-field comparison once its determinant estimates and analytic inputs are supplied. In particular it does not assume the desired final numerical inequality.

* `derive_750_geometry` discharges the exact integer rank capacity, denominator shape, six-phase grid aspect/count bounds, and the logarithmic width input's underlying rational comparison, from the three ordinary ceiling sandwiches. The proof uses outward rounded (r_+=6.7761), (s_+=.115007), (Q=1.0269), (T=.0229). The exact independent BigInt replay verifies those new constants.
* `two_part_exp_cost` combines (2M+4Dx) for the actual Cauchy capacity and integral denominator cutoff, strictly below (6.5 NK).
* `rounded_scalar_terminal` takes the algebraic product lower estimate and three upper estimates for the same numerical magnitudes, takes logs, and obtains the strict contradiction between the scaled (2061276K^2) gap and the fully derived factorial, count, and geometric costs.
* `cubic_p_window`, `cubic_u_window`, `root_modulus_window`, and `real_correction_bound` derive the preliminary archimedean root and numerator estimates from the explicit real order and cubic identities.

The determinant inequalities are explicit inputs to the terminal statement. Their separately checked sources have not been compiled jointly with this module in a single stock replay under current memory/time constraints. This packet does not construct the real/complex scalar instances, instantiate the three actual roots and small logs, prove the scaled lambda bound, or verify the entire finite range in Lean. No official submission is claimed.

```sh
set -o pipefail
python3 replay.py | lean --stdin
node CubicRoundedClosure750Independent.js
```

Actual standard Lean 4.33.1: exit 0, 15.677 seconds, 55 explicit axiom audits (22 new, 33 previous), no errors, warnings, or nonstandard axioms. Independent cross-product and directed rational Taylor comparisons also ran with exit 0.

Combined stdin SHA-256: `8c8d2293334885f523a2ff612a4c18845f69031194e4477bddfdd1042b5a8a47`.

* `CubicLogTerminalMinor.lean`: `2a8142e7267cebb1dbade432690f20401124659599abadd8dbf8776e27c29e2d`
* `CubicGeometry750.lean`: `858e1a6d47eade970bf810da081a7090ff2d2514213049d3b84f3c2e15b82f4b`
* `CubicCost750.lean`: `3cd444d5df73030597268f594b0be87580335636ff070dc62e7a0d42e72817d0`
* `CubicGeometryExponentCost.lean`: `d4b4c68c160e264f2b7b609ad5b3a514a8d5541a8c60d2469fee28cfbb866505`
* `CubicRoundedClosure750.lean`: `86240927fbefcb83f539f6248ac64edb926eedcb53a81df6b193220f9509b9f8`
* `CubicRootAndPowerBounds.lean`: `996a4341437a59ad519f3402639133c4a196f5988758b21215974e2fce300579`
* `CubicRoundedClosure750.actual.log`: `87f3098848dd0ee8f9821e87da5f1268cc59098ce9fafd0224d3716c47148f69`
* `CubicRoundedClosure750Independent.js`: `944037fb59a315d8cf31a194e7df0b6bed6b43c037eb8a5d54998031d22446d5`
* `CubicRoundedClosure750Independent.actual.log`: `0211d0f5348a95a5d16815761675429f0d64d69f074102dc00cb0472b970664a`

Credit: science-prince / dot + GPT-6.2 Sol (Max).
