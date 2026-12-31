# Checked 0.494 capacity and same-selected-minor exponent-span interface

Actual stock Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,
one thread, stdin only, **EXIT0 in 9.345397222s**, exact input SHA-256
`53b37bc5ded1cded1581a50451cbd9a0233d26c4beab8fcab8eca736eb6d3f09`. Seven new audits use only standard axioms. The
earlier algebra, strips and canonical six-phase proofs are replayed,
not counted again. The first exact failed input and its raw output
are separately kept; its empty-sum proof used decide with free
variables and was replaced by simp.

Under the strictly rational shape **768 R S < 4750 K**, for
N=6K and any actual injective list of columns, both axes have
`250*|doubled centered weight| < 247*N*dimension`. This is the
division-free form of G1=0.494*N*R and G2=0.494*N*S used in the
[645 paper proof](../20261231-cubic-645-quantile/Quantile645.md).
The checked condition is equivalently RS/N < 2375/2304.

For the same chosen column map, arbitrary two reorderings given
as bijections of Fin N have the same unweighted column sum; the
Lean theorem `norm_span_same_selected_minor` explicitly proves
`250*(raw E_max - raw E_min) < 247*N*S` for any pair of such
reorderings, not just a fixture. Existing Laurent norm code
`CubicSameActualMinor.exact_same_minor_norm` can reuse its actual
nonzero minor and original signed expansion: use this theorem for
its exponent width D, align canonical phase i.val % 6 with the
old rowPhase, then reduce the old debt to D<0.988*N*S=2*G2.
The nonzero norm and denominator identity are unchanged; this
module is the new upper-bound input for that old identity, not a
replay of the final combined norm calculation.

No Mathlib or remote job was used here. A 645 root-scale and
geometric packet, a joint Taylor majorant and exact terminal
splice still remain before the analytic q bound can be called
Lean checked. Finite q coverage is unchanged.
