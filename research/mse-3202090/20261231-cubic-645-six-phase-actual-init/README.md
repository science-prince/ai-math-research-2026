# All six phases and actual selected columns, verified in Init

This is the full integer capacity step of the [645 paper proof](../20261231-cubic-645-quantile/Quantile645.md).
It is not the formal 645 even-cubic analytic theorem.

The exact input SHA-256 is `aa0a961b4792f8bfe27bb91e0be4d1fe84085832ee36d744217fc4692ce67053`. Pinned stock Lean
4.33.1/819816b2e0a3bf405af45ae5c7af2491d8f5bee6, stdin only, one
thread, recorded **EXIT0 in 8.687518914s**. The 7 new audits depend
only on standard axioms; the 17 preceding audits replay earlier
independently accepted material.

The source proves the uniform modulo-6 count of the real
`Fin (6*K)` row indexing; each upper/lower strip of j phases has
j*K rows for j = 1, 2, 3. It then proves the doubled weight
decomposition, and applies the earlier proven selected-strip
bound. With every injective actual selection of 6*K columns,
the signed sum of the first coordinates weighted by
`2*(i.val%6)-5` obeys, in both signs, the exact bound
`S*T ≤ 9*K*R*S - 19*K*K`. The second coordinate is checked
by the same theorem after a proved coordinate swap.

The diagnostic fork V1 failed only because Lean could not infer
the higher-order filter predicates in two rewrites. The checked
file instantiates these explicitly; theorem statements did not
change. No Mathlib, CircleCI, q-grid computation, or official
submission was performed by this local module.
