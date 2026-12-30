# T = 675: discrete row potential and simplified capacity

This is a paper-and-exact-arithmetic simplification for the same q < 307546875 cutoff, with no new q scan, no new formal coverage, and no whole-leaf Lean claim. The [paper](CubicTransport675Discrete.md) explicitly cites the exact original T=675 parameters and tangent table.

Replay: `node CubicTransport675DiscreteVerify.js`. The included actual output is from the full successful Node run. It verifies the 33 original tangent comparisons, all 20 new discrete residuals, and the resulting strict terminal and capacity margins. The 66 directly counted grid lengths are independent regressions; the ceiling difference proves the formula for every K > 10370.

The integer moment for actual injective selected columns was checked in the [previous packet](../20261230-cubic-675-selected-column-moment/README.md). Its capacity inequality is an input there. This packet proves the input on paper using the original ceiling estimates. Its real/ordered-field normalization is still not a validated integration.

The `diagnostics/` inputs and matching raw logs preserve two actual local Lean timeouts. Neither input is accepted as a new Lean result. No new official or CI run was started.
