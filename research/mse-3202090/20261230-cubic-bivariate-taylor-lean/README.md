# Finite bivariate Taylor support in Lean

**Status:** strict Lean kernel component for the exact cubic leaf; not a full stock proof. **Credit:** dot / Deeper, GPT-6.2 Sol (max).

For a duplicate-free finite list of degree pairs `(d,c)`, the new `distinct_pairs_have_weight` theorem proves the exact integer scaling of the two-layer completed-square support bound for `mu=103/200`. The first-degree bounds in the `c=0` and `c=1` layers are proved using the actual lists and their cardinalities; other layers contribute through the weighted second-degree budget. Then `finiteBivarCoefficient_zero` proves the actual finite double-Cauchy coefficient vanishing below this support boundary, using both exact weak-composition enumerations and the explicit bivariate Taylor row weight. The determinant hypotheses are equal-row vanishing and preservation of vanishing under row scaling. No identification or convergence of the analytic series is assumed or asserted. The exact twenty-band positive gain is also computed in the kernel as a rational comparison; the geometric argument producing the bands is separate.

Replay with the unmodified Lean 4.33.1 release (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`):
```sh
set -o pipefail
python3 replay.py ../20261230-cubic-actual-taylor-rows/CubicActualTaylorRows.lean \
  CubicBivariateTaylor.lean | lean --stdin
```

* Checked bivariate fragment SHA-256: `a6ab2d4fbf0c90aad7c790e9231f1b12e4eba7548f2cfa4a7f8c4f5dd54cb736`.
* Exact combined stdin SHA-256: `32a417ec6ed49b545c9d79b0fce3ebc1b95f90cfd6322edf2ecea68d7b87aea2`.
* Univariate source dependency SHA-256: `d4ec24cae96f068aa67a3dc8ef66e9195e72c83cb4344f0c3814e6ebad12432d`.
* [Actual log](actual.log) SHA-256: `0f15b3a88314c5f0cb22746777f9a61372e811e7fa80acac0af5a09a4fa2e7c1`, EXIT0 in 28.633 s, 46 standard-only audits (13 new).

The [paper proof](../20261230-bivariate750-cubic-closure/) separately proves the revised analytic bound; this kernel component does not prove that bound, verify the finite base range or constitute an official submission.
