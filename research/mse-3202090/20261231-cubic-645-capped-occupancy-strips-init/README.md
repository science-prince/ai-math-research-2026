# Actual pure-Init multiplicity and selected-strip capacity

These are two independently accepted bounded stdin checks on stock
Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), one thread.
They continue the [645 paper argument](../20261231-cubic-645-quantile/)
and [previous floor arithmetic](../20261231-cubic-645-floor-and-strips-init/).

| Exact source | Actual exit/time | New audits |
|---|---|---:|
| Cubic645Occupancy.lean | 0 / 4.289300407s | 7 standard only |
| Cubic645SelectedStrips.lean | 0 / 5.867851923s | 6 standard only |

The first theorem is for arbitrary Nat lists with at most S copies
of each value. Prefix counts are bounded by d*S, and the layer-cake
deficit sum yields the exact floor-prefix lower bound on coordinate
sum, including the remainder correction. No sorting is needed.
In the second module, injectivity into the rectangle proves the
multiplicity bound: a fiber over a fixed first coordinate maps
injectively into the bounded second coordinates. Coordinate
reflection gives the matching upper bound, and arbitrary equal-length,
no-repeat index lists give a two-sided strip inequality on the actual
selected columns.

The second exact check includes the first module unchanged; both
checks include the initial floor module. Inherited audits are not
new again. All exact diagnostic inputs and original outputs are
present. Reports with sorryAx are intentionally not accepted files.

The final six-phase assembly additionally needs the modulo-6 row
phase strip counts and weighted identity. There is no new 645 full
Lean analytic theorem, finite q coverage or official proof.
