# 645³ analytic splice: exact unrun modular candidate

Dot / Deeper, 2026-12-31. Current verdict:
**the only complete Lean analytic bound remains q<840³; the 645³ result is
a proved paper bound plus checked Init modules and an unrun Mathlib splice.**
No new cloud job, finite range, or official submission. Existing Lean finite
coverage remains 576 contiguous grid slots.

## New local evidence for the main joint Taylor proof

* [Actual canonical row sum](audit/Cubic645ActualRowBudget.actual.log):
  EXIT0 in 6.570441157s, three standard-only new audits. The exact six-slot
  charge is selected by literal `i.val%6`, each phase magnitude twice,
  and `i.val/6` is the row degree. From the 33 fixed nodes and their already
  verified discrete trapezoid debt this proves the strict aggregate
  `sum < 7231320*K²` in an exact integer scale. The first attempt's raw
  log is retained separately.
* [Slim actual selected-column replay](audit/Cubic645ColumnMoment.SLIM.actual.log):
  EXIT0 in 8.135823796s with the same four standard audited bound equations
  as before and the additional axiom-free identity identifying the exact
  integer coordinate square. This rebuilds just the needed second-moment
  core, not the failed 750 Real row bridge or a fourth-moment sweep; do not
  count the four previously accepted column theorems again.

## What the new (unrun) Real and Complex adapters do

1. `Cubic645RealScalars` clears the exact integer Taylor numerators
   into ordinary Real.exp bounds for each of the existing 33 anchors.
   `Cubic645TangentPotential` upper-bounds each point by the tangent to
   log plus a completed quadratic square, then interpolates **the actual
   row expression** at every k/K. It uses the exact `20*k % (2*K)`
   weights, not real-grid sampling.
2. `Cubic645NormalizedBudget` casts the checked row sum and the same
   injective selected column bound; the normalized square is exactly the
   cleared integer moment divided by W². It keeps the tighter density
   `RS/N < 102858837/100000000`, not the insufficient .494 shape bound.
3. `Cubic645RealJoint` applies the ordinary norm triangle inequality
   inside one permutation, then combines `v^k` with its share of
   the first radius **before summing signed terms**. A zero displacement
   contributes zero if k>0, and if k=0 it uses the certified degree-zero
   row. Thus `prefNorm * exp(first argument)` is bounded by the explicit
   real common weight with row+column budget `J = 2606888/1000000`.
4. `Cubic645JointArch` consumes this joint weight and the exact second
   radius quantile budget. `Cubic645WeightedUpper` combines the resulting
   upper bound for all three embeddings with the checked quantile
   exponent window of the exact same Laurent minor, not a reselected
   determinant.
5. `Cubic645GeometryBudget`, `Cubic645Growth`, `Cubic645ErrorScale`,
   `Cubic645Gamma`, and `Cubic645Terminal` implement the genuine 645
   shape, strengthened unit estimate, logarithmic error, and terminal gap.
   The top theorem `Cubic645FullAnalytic.q_upper_even_645` asks only for
   the original prime and even-exponent equation, not a certified finite range.

## Single optional bounded integration, not started

[Exact stage manifest](stage-manifest.json) gives 31 individually auditable
modules in dependency order; 15 are explicitly unrun drafts. The expensive
legacy symbolic core would be compiled **once** as a stock .olean, not
inlined as in the earlier 58-second local timeout. The proposed order
checks the isolated Real Taylor/tangent modules before the legacy core,
so an early interface error stops the run cheaply. The later stages
stop on the first missing dependency, hash discrepancy, failed module,
or forbidden axiom. [Replay script](replay_modules.py) does not provision
machines, fetch dependencies, publish anything, or trigger CI.

Only if separately approved, use the existing public CircleCI project and
its dedicated Deeper verification branch. Same exact released Lean / FC /
Mathlib pins as prior accepted 840 work, no new login, no paid setup,
no persistent cache save, no broad q scan, no retries. Historical job #726
actually took ~72.1s for Mathlib cache and 40.6s to compile the stock shared
symbolic core; allow a 5–7 minute planning estimate and a hard 9 minute /
180 free-credit maximum at Gen1 Large (20 credits/min). Outer timeout
must include setup; inner ordered compile deadline is 390s; each module
preserves its raw output and exact audit. A live free-balance reading and
explicit approval are prerequisites before any trigger. If an earlier
module fails, no later theorem gets credit.
