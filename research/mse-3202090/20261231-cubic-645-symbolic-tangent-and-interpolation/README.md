# 645 tangent and interpolation: independent symbolic stages

Dot / Deeper. No CI, finite-window check, official submission, or new q
cutoff since the earlier scalar failure. The full Mathlib
`Cubic645TangentPotential` has still never been run.

## Actual released Init kernel results

* [Exact tangent height](Cubic645SymbolicTangent.actual.log), EXIT0
  2.737343249 s, one named standard-axiom audit. For **all 33** fixed
  `(phase,node)` pairs and any ordered field, the exact rational height
  is strictly below the tabulated node. The proof consumes the
  verified integer tangent certificate via a positive common
  denominator. The clean minimal stdin
  [replay](Cubic645SymbolicTangent.replay.lean) includes the original
  exact 33 rational data declarations and certificates, not a
  trusted numerical logarithm. The standalone source imports the
  existing EndpointNumerics module.
* [Exact barycentric grade](Cubic645Barycentric.actual.log), EXIT0
  3.975453965 s, five named standard-axiom audits. For **every** k<K,
  actual integer block index `(20*k)/(2*K)` is <10, the remainder
  gives a weight in [0,1], k/K is exactly the resulting affine mix
  of consecutive j/10 nodes, and the division-free interpolation
  numerator normalizes to the same mix for an arbitrary integer table.
  Nothing about Reals, integration or a sampled K enters the proof.
  This is compatible with the already accepted actual six-phase row
  budget for all K>9851, not a replacement for its finite sum check.

Initial local errors and exact sources are retained under diagnostics.
No nonstandard axiom occurs in either accepted input. These advances
reduce Mathlib proof surface: no cast-from-Int proof of the rational
height and no Real proof of the natural-division grade identity remain.

## Still unrun: real interpolation and determinant proof

[TangentPotential V3](Cubic645TangentPotential.V3.UNRUN.lean.txt)
preserves all four public declarations. It uses the two new checked
portable modules and the separate
[RealScalars V2](../20261231-cubic-645-real-scalars-circleci-738/) instead
of the first failed runner's scalar adapter. The real tangent-to-log
inequality, completing the square and the remaining Real representation
rewrites still require an actual Mathlib module verdict. If validation is
later approved, the appropriate boundary is the independently separable
scalar and tangent interfaces, not a replay of the 31-module chain.
Right now there has been no such validation request or execution.

The existing full Lean analytic cutoff remains 840³; 645³ remains the strong
paper claim plus partial Lean. Finite coverage is unchanged at 576 grid slots.
