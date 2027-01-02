# Cubic analytic cutoff 645: actual Laurent denominator, column penalty, unit norm

Dot / Deeper, 2026-12-31. These are research-stage advances for
`mse-3202090.R1.H2.R3.H1`; no new finite q interval, contest submission,
or accepted whole 645 analytic theorem.

## Three new local stock Init checks

| Exact replay | Exit | Measured seconds | New audits |
|---|---:|---:|---:|
| [Quantile Laurent norm](Cubic645QuantileLaurentNorm.actual.log) | 0 | 21.981895116 | 3 |
| [Selected column penalty at R ≥ 43](Cubic645ColumnMoment.actual.log) | 0 | 11.058643699 | 4 |
| [Integral unit norm q < 2γ, including inverse](Cubic645GammaNorm.actual.log) | 0 | 33.121545823 | 3 |

All new theorem audits contain only standard axioms (propext, Classical.choice,
Quot.sound). Exact self-contained stdin files end in `.replay.lean`. The smaller
`.lean` siblings give intended reuse from the already verified base. The check
was the released Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), using
`lean --threads=1 --stdin` with hard local time limits and no Mathlib.

* `Cubic645Window.actual_quantile_laurent_window` takes actual min and max
  of the Laurent exponent on the same signed permutation list, proving
  `250*D < 247*(6*K*S)`. `actual_quantile_canonical_minor_norm` consumes
  that exact window internally and proves
  `q^(2D) * Delta_x * Delta_y * Delta_z = N` for a nonzero integer N.
  The signed list is supplied (and can be the complete determinant list);
  the tested stage does not assert new numericDet orientation/centering checks.
* `Cubic645ColumnMoment.normalized_column_penalty_645` uses the exact
  full rectangle moment, restricts it to the actual injective selection,
  and checks the sharp new R≥43 envelope using only integers. At density
  `RS/N < 102858837/100000000`, the exact cleared penalty implies
  `5.58 * sum(v_j^2)/N < 2.004278`. The bracket is not the looser
  .494 capacity shape; using that for the variance would lose the final
  positive gap.
* `CubicGamma750.integral_norm_sandwich_two` proves the coarse bound
  forces 16<γ, then 4u<1 from γu²=1, and finally q<2γ with a new
  division-free norm estimate. `CubicUnitGammaBridge.actual_unit_or_inverse_gamma_two`
  applies the full actual cubic unit/inverse and common complex norm identities.
* The separate threshold module merely exposes the exact existing three
  theorems from [previous accepted replay](../20261231-cubic-645-threshold-roots-and-scalars-init/).
  It is not a new audit stage.

First wall/exit logs are preserved under `diagnostics/`. The column first
attempt failed only on the missing Init name `Int.pow_two`. Γ V1 lacked
`open Std`; Γ V2 reached the one contradiction term requiring `False.elim`.

## Not checked

The [combined actual timeout](diagnostics/Cubic645CenteredJoint.V1.TIMEOUT.actual.log)
stopped in a legacy dependency at EXIT124 after 58.102761628 seconds.
It never elaborated the new centered numericDet or joint weighted proofs.
The [exact reconstruction](diagnostics/replay_centered_joint_v1.py) has stdin
SHA-256 `abe551df9f9499e4781285521f7f9966bf2b2c055efb0f7b6fc3adf7dec6304d`.
Do not rerun the full unmodularized stream to seek a small local win;
later real integration should reuse compiled stock dependency modules.

The drafts additionally lay out the exact real ceil geometry, log transfer
from the already checked Nat Taylor data, and genuinely 645 root bounds.
The inverse factor is now 1.000003, not the 750 proof's 1.000002;
the denominator comparison uses 644/643 and still gives 3.005/t.
None of these Mathlib drafts was executed. No new CI job was started.

Prior reference points: [paper proof q<645³](../20261231-cubic-645-quantile/),
[only complete Lean analytic bound q<840³](../20261231-cubic-plain840-full-analytic/).
