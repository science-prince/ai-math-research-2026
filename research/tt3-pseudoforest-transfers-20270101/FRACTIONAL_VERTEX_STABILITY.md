# Linear vertex stability for fractional TT3 packing

Let `δ = ν*(T)−B(n)` be the nonnegative fractional gap in the [rigidity note](FRACTIONAL_RIGIDITY.md). There is an induced balanced cyclic three-block tournament obtained by deleting at most **18δ vertices**. Thus, for example, every tournament with bounded fractional gap from the extremal value has such a substructure after deleting a bounded number of vertices, uniformly in its order. No finite enumeration is needed for this statement.

More precisely, if `k=floor(n/3)>0` and `δ<k/6`, at most `12δ/(1−2δ/k)` deletions suffice. When `δ=o(n)`, this is at most `(12+o(1))δ`. Extend the retained balanced partition to all vertices by placing deleted vertices into the currently smallest classes. Revising only arcs involving deleted vertices then makes the whole tournament a balanced cyclic blowup. Consequently at most `18δ(n−1)` arc reversals always suffice as well. These statements concern the fractional packing LP; the rigidity note gives the separate exact small-gap conclusions.

## Constructive proof

Take an optimal feasible arc weight `x`. Use the same maximum-triple removal rounds and exact budget
`δ = ∑_i ε_i + ∑_{i,w}d_i(w)+δ_*`.
The sequence `ε_i` is nondecreasing, since the maximum triangle weight cannot increase after removing vertices. At orders 1 or 2 no deletions are needed. Otherwise, if `ε_0≥1/6`, all `k` rounds cost at least `k/6` in the budget. Delete their `3k≤18δ` vertices; the tail has at most two vertices and already has the required form, allowing empty classes.

In the remaining case set `t=(1−2ε_0)/4`; then `ε_0<t≤1/4` and `2t+2ε_0=1−2t`. Mark deletions by the following rules:
- Delete a whole round if its `ε_i≥t).
- For every `d_i(w)≥t`, delete the round containing `w`, or delete just `w` if it is a tail vertex.
- If the tail has two vertices and `δ_*≥2t`, delete both of them.

Duplicated marks can only reduce the cost. The first two kinds cost at most `3/t` per unit of the corresponding budget; the last kind costs at most `1/t` per unit of `δ_*`. The first round is never marked since `ε_0<t` and none of its vertices appear as outside vertices. Its budget is not charged. Total deletions are therefore at most `3(δ−ε_0)/t = 12(δ−ε_0)/(1−2ε_0)≤18δ`. As `ε_0≤δ/k`, when `δ<k/6` the sharper stated bound follows.

Every retained round is a cyclic triple (its weight is greater than 2). Every retained vertex outside a retained round has `d_i(w)<t`; it must be mixed, since a pure attachment has `d_i(w)≥(1−ε_i)/2>t`. Give retained vertices their unique cyclic labels relative to the first round. For any incompatible pair of retained nonanchors, the first-note bound is
`x_{uv}≤d_0(u)+d_0(v)+2ε_0<2t+2ε_0=1−2t`.
But each edge inside a retained round has weight greater than `1−t`. So the anchors of every retained round use all three labels in cyclic order. If any subsequent retained vertex has a different local label, its edge to the anchor with the same global label is a nonlabel attachment. Its weight is at least `1−d_i(w)−ε_i>1−2t`, impossible for an incompatible pair. The labels therefore agree and interclass arcs are correctly oriented across rounds. If both tail vertices are retained, their edge has weight `1−δ_*>1−2t`, hence they have distinct labels and the right orientation. Full retained rounds contribute equally to all three classes, and retained tail vertices contribute at most one to each class. The retained classes are balanced.

## Independent controls

`fractional/audit_vertex_stability.js` checks the explicit construction using integer weights scaled by 24. It checks all feasibility inequalities independently of the extraction, then requires every output interclass orientation and balance condition. The actual log covers 176 seeded controls up to order 96, with 138 positive-deficit cases retaining at least one full round. Controls include randomly oriented cyclic classes, perturbed weights, actual reversed cross arcs, and unrelated tournaments with uniform feasible weight.
