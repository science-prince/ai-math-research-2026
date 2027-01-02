# Integer weighted majorant and determinant limit

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. Independently kernel-checked **conditional analytic integration**, not a full proof of the exact registered Lean leaf or an official stock check.

This is the bound for the actual complete signed determinant, following [the finite coefficient identity](../20261230-cubic-actual-cauchy-coefficient-lean/). Let \(b>1\) be an arbitrary base. The radii are \(b^{160000}\) and \(b^{82400N}\), so degree \((D,C)\) has integer weight \(160000D+82400NC\). Define the cutoff \(J=\max(0,70591N^2-80000N)\). A nonzero merged coefficient has weight at least \(J\); no real fractional-power library or numerical approximation is required in this argument.

- **CubicFiniteMagnitude** supplies generic magnitude laws on a field, including the triangle inequality, and proves exact norm/product rules and the rectangular finite weighted-gap estimate.
- **CubicActualMajorant** uses the actual merged signed coefficients. It factors the two finite Taylor majorants and pulls out \(b^{160000P}\), where \(P\) is the sum of the row monomial degrees. No triangle inequality is applied to the individual row exponents before summing them inside each permutation. The actual_weighted_partial_bound theorem is a fully finite inequality; bound_partial_by_majorants is uniform in both degree endpoints for supplied scalar majorants.
- **CubicMagnitudeLimit** proves the needed epsilon convergence rules directly: shifts, sums, products and finite sum, plus passage of a uniform magnitude inequality to the limit. The rules do not assume a field is complete.
- **CubicDeterminantLimit** identifies diagonal rectangular partial sums with the exact determinant limit using only the **ordinary univariate scalar Taylor limit** as input. The final actual_determinant_weighted_majorant applies to the actual exponential matrix, not an abstract determinant. Magnitude, ExpLaws, the scalar Taylor limit, and real scalar partial-sum upper bounds are explicit inputs. No multivariate convergence premise or unproved series rearrangement remains.

This does not yet instantiate Mathlib's real and complex exponentials and cubic logarithms, bind the uniform geometric and numerical paper parameters, or finish the finite kernel sieve. The exact cubic mathematical paper-and-computation closure is unchanged.

## Replay

Original Lean 4.33.1, from this directory:

```bash
set -o pipefail
python3 ./replay.py | lean --stdin
```

Actual unchanged-Lean execution EXIT 0, 16.895 seconds, 337 axiom audit declarations; 36 are new in these four files. All audits are axiom-free or use only a subset of `propext, Classical.choice, Quot.sound`. No warnings, errors, `sorry` or `native_decide`. Exact stdin SHA-256: `5cc28abf510f07d30d9bfdf59e17f5c50ae131cfd5b99f5fb18cfbd1dd10a433`.

| File | SHA-256 |
| --- | --- |
| `CubicFiniteMagnitude.lean` | `dd8d7f9133e980aa8ef0ba54933a21e29a988470cf8c1b27d6a1c7111e484563` |
| `CubicActualMajorant.lean` | `ed318febe8123cd7bc9fec3d82d1ee1c0f64285405a9d18057447169dc675412` |
| `CubicMagnitudeLimit.lean` | `b4dc9345a9233784cf9caa9367471e91ff0a8f9a0bf81cb938c14603f17be5c9` |
| `CubicDeterminantLimit.lean` | `0a7feb68f956080ed7ff9592976f3d5935528b0a0175970d4ee9571dccf066c9` |
| `CubicDeterminantLimit.actual.log` | `84fb63dd7d7232b8a72a2c514bf5642257f673066d3702c08a6fa917fe9efbcd` |
