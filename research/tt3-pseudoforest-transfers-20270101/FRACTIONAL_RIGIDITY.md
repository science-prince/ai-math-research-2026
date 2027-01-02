# Fractional TT3 rigidity with a sharp uniform gap

## Result and scope

Let `T` be a tournament on `n` vertices, `ν*(T)` its fractional arc-disjoint transitive-triple packing number, and `B(n)=binom(n,2)−floor(n²/3)`. Then exactly one of the following holds:

1. `T` has a balanced three-part cyclic decomposition: class sizes differ by at most one, all arcs between classes go in one cyclic direction, and the classes themselves are arbitrary. In this case `ν*(T)=B(n)`.
2. `ν*(T)≥B(n)+1/2`.

Thus the known fractional extremal value has precisely the previously exhibited cyclic-construction minimizers. The uniform (1/2) gap is best possible. This does not imply an integral packing of size `B(n)` or settle the underlying Yuster packing conjecture. For every fixed order `n≥6`, the gap in (2) can be improved to exactly **1**, as proved below by a local-to-global argument with 7,392 finite rational certificates.

Credit: Raphael Yuster's [problem and cyclic upper construction](https://www.openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament); wispiANt's [exact fractional theorem and computational stability evidence](https://github.com/wispiANt/open-math-agents/blob/8bf5b9b156f58e35bb57091086bb1eaee629420f/research/opg-minimum-number-of-transitive-subtournaments-of-order-3-in-a-tournament/fractional_tt3.md) and [official discussion](https://github.com/lefttosolve2/open-math-agents/pull/128655). The exact-gap classification below is a separate analytic result, not a claim of priority for the established fractional value or the cyclic construction.

## Arc weights and the exact deficit budget

The packing LP dual assigns nonnegative `y_e` with sum at least 1 on each TT3 and minimizes the sum of all `y_e`. Truncate each `y_e` at 1; this preserves feasibility and cannot increase the objective. Put `x_e=1−y_e`. Thus `0≤x_e≤1` and a TT3 has total `x`-weight at most 2. LP duality gives
`ν*(T)=binom(n,2)−max∑_e x_e`. All the analysis below applies to every feasible `x`, not just optimal ones.

Let `h(n)=floor(n²/3)`. The known maximum-triangle removal argument has a useful exact deficit accounting. In the current tournament, choose a triple `S` of maximum total weight `s`. For an outside vertex `w` write `D(w)=∑_{a∈S}x_{wa}`. Among the three triples made of `w` and two points of `S`, the total of their weights is `2D(w)+s`. If `s≤2`, maximality yields `2D(w)+s≤3s`. If `s>2`, `S` is a directed triangle, and at most one of the three replacements is a directed triangle: along the cyclic order on `S`, a binary orientation vector to `w` has at most one transition of the requisite sign. Therefore `2D(w)+s≤s+4`. In either case `D(w)≤2`.

Remove such triples `S_0,S_1,...` until at most two vertices remain. Write `ε_i=3−x(S_i)`, `d_i(w)=2−D_i(w)` for each vertex then outside `S_i`, and `δ_*=h(r)−x(R)` for the final `r≤2` vertices. These are nonnegative. Since `h(k)−h(k−3)=2k−3`, telescoping gives the **exact** identity
`δ = h(n)−∑_e x_e = ∑_i ε_i + ∑_{i,w} d_i(w)+δ_*`.
In particular, the known bound `∑_e x_e≤h(n)` follows. If `n≤2`, all tournaments are already balanced cyclic blowups with empty classes, so assume `n≥3`.

## Local attachment labels for δ < 1/2

Assume `δ<1/2`. Every `S_i` is cyclic, as its weight is greater than 2. A vertex `w` cannot dominate all of `S_i` or be dominated by it. In that case all three replacement triples would be transitive, giving `2D_i(w)+3−ε_i≤6` and hence `ε_i+d_i(w)≥(1+ε_i)/2≥1/2`, impossible.

Index `S_i={a_0,a_1,a_2}` cyclically. For any mixed attachment `w`, there is exactly one label `j` with `w→a_{j+1}` and `a_{j-1}→w` (indices mod 3); the edge to `a_j` can go either way. The labels of the anchors themselves are their indices. The two nonlabel attachments have near-unit weight: let their losses from 1 be `ℓ_b,ℓ_c`, put `t=x_{wa_j}`, and use `t=ℓ_b+ℓ_c−d_i(w)`. The triples using the label anchor and exactly one other anchor are both transitive, so `t≤ℓ_b+α_{jb}` and `t≤ℓ_c+α_{jc}`, where `α` denotes the loss from 1 on the corresponding anchor edge. Each `α≤ε_i`; therefore each nonlabel loss is at most `d_i(w)+ε_i`.

## Gluing the labels

Use the labels from `S_0` globally. Two distinct nonanchors `u,v` are **incompatible** if their global labels agree or their mutual arc has the wrong cyclic orientation. In the same-label case take either differently labeled anchor; both incident orientations agree. In the wrong-direction case take the third label anchor; the three arcs are transitive. In each case the previous section applies to both anchor attachments, so
`x_{uv}≤d_0(u)+d_0(v)+2ε_0`.   (1)

For an edge of a later `S_i`, its weight is at least `1−ε_i`. If incompatible, (1) and the separate budget slots `ε_0,ε_i,d_0(u),d_0(v)` bound it above by `δ+ε_0−ε_i`. This contradicts `δ+ε_0<1`. Thus each later `S_i` uses all three global labels in the correct cyclic order.

For `w` still outside a later `S_i`, let `u∈S_i` be the anchor of its global label. If its local label does not agree, `wu` is a nonlabel attachment at that stage, so its weight is at least `1−d_i(w)−ε_i`. But (1) and the distinct slots `ε_0,ε_i,d_0(u),d_0(w),d_i(w)` bound it above by `δ+ε_0−d_i(w)−ε_i`. This is again impossible. Thus all local labels agree after aligning anchors. As soon as a vertex is removed, all arcs from it to later vertices of a different label go in the correct cyclic direction.

If two vertices remain at the end, their weight is `1−δ_*`. An incompatible pair would by (1) have weight at most `δ+ε_0−δ_*`, impossible. Therefore final labels are distinct with the correct cyclic arc. Each triple removed one vertex of each class and at most one additional vertex has each final class label. The classes are consequently balanced.

## Converse and sharpness

On a balanced cyclic blowup, set `x_e=1` between classes and zero within. Any TT3 uses at most two interclass arcs, so this is feasible with total weight `h(n)`. For sharpness, take a directed triangle together with a fourth vertex dominating it. This is not a balanced cyclic blowup: every possible directed triangle is the original one, and a pure attachment cannot be placed in a cyclic class. Give weight 1 to the cycle arcs and `1/2` to the three other arcs. The result is feasible with weight `9/2=h(4)−1/2`.

## The optimal gap is 1 for every order n ≥ 6

The only computational inputs are the orders 6, 7 and 8: for each unlabeled tournament of these sizes, either it is a balanced cyclic blowup or every feasible weight has deficit at least 1. This is certified by integer arithmetic from explicit rational LP upper certificates. In particular, it can be checked without trusting any numerical solver. The independent verifier also recomputes the unlabeled census with Burnside's lemma: for an odd cycle type of permutation the number of unordered pair orbits is the sum of `(l−1)/2` within each odd cycle and `gcd(l,m)` across each pair of cycles; a returned-and-reversed pair precludes any even cycle type. Each pair orbit gives one independent choice of tournament orientation. The orderly generator recurses by adjoining every orientation of one new vertex before invariant isomorphism normalization, so it is onto all classes; it cannot collapse distinct isomorphism classes because its codes are actual relabelings.

Now suppose `n≥6` and `δ<1`; there are at least two full maximum-triple removal rounds. Every removed `S_i` is a directed triangle, since `ε_i≤δ<1` and transitive triples have weight at most 2. Enumerate these in extraction order, so `ε_i` is nondecreasing (each new maximum is over a smaller set). The deficit formula applies to any union of selected full rounds and a subset of the final leftovers, with all terms taken from the original budget. This follows by assigning each edge to its first removed endpoint's round, except within a round and in the tail. In the tail, a subset of size at most one has deficit zero; keeping both residual vertices preserves `δ_*`.

In particular, any two rounds, with zero, one, or two of the terminal vertices, have deficit at most `δ<1`. Orders 6–8 therefore show each such restriction is a balanced cyclic blowup. In the order-6 restriction each class has size 2, so each of its two directed triangles uses all three classes: a directed triangle cannot use exactly two classes, and here it cannot fit within one class. Every attachment from one round to a whole other round is consequently mixed, with a unique local label. For an order-7 or order-8 restriction with the same two rounds, neither triangle can lie within one class. Indeed every vertex in the other round attaches to it in mixed directions, so all six vertices would then have to be in that class, larger than the permitted maximum of 3. Both rounds therefore still use all three classes, with the same uniquely determined labels. This also assigns each terminal vertex its initial global label, consistently at every round. If two terminal vertices exist, they have distinct labels and correct cyclic orientation (the two full rounds already occupy two places in every class).

Assign global labels using the anchor `S_0`. Each full round uses all three labels in correct cyclic order, by its order-6 restriction with `S_0`. It remains to align the mutual labels for two later rounds `0<i<j`. Keep the global labels of `S_i` in their joint order-6 decomposition. The permutation of labels induced on `S_j` must preserve cyclic orientation, and so is either the identity or a nonidentity rotation. In the latter case all three pairs `(u,w)∈S_i×S_j` of equal global label have distinct labels locally. For each, the mixed-attachment estimate from the first proof gives
`1−d_i(w)−ε_i≤x_{uw}≤d_0(u)+d_0(w)+2ε_0`. The upper bound uses (1), which only requires that the initial attachments are mixed; that is already proved by the order-6 restrictions. Summing over the three pairs gives
`3≤∑_{u∈S_i}d_0(u)+∑_{w∈S_j}(d_0(w)+d_i(w))+6ε_0+3ε_i`.
All six groups of quantities here (the three attachment sums and the three named `ε` values) are separate terms of the original nonnegative budget. It follows that
`3≤δ+5ε_0+2ε_i−ε_j≤δ+2(ε_0+ε_i+ε_j)≤3δ<3`,
where the middle inequality is `ε_0≤ε_j`. This contradiction proves consistency across all rounds. With the already assigned tail, the whole tournament is a balanced cyclic blowup. Thus any non-balanced-cyclic tournament of order at least 6 has fractional gap at least 1.

For sharpness at every such order, start with any balanced cyclic three-block tournament and reverse one cross arc. Every class has size at least 2, so there is an anchor cycle using one vertex from each class and avoiding both reversed-arc endpoints. All outside attachments to it are mixed, with their original labels unchanged. Any putative balanced cyclic decomposition must see this anchor as a transversal: otherwise all three anchor points are in one class, and mixed attachments would force every other vertex into that same class. Its labels are thus forced, and the reversed edge contradicts the required cross direction. Give weight 1 to every unchanged cross arc and weight 0 to all other arcs. Every TT3 uses at most two weight-1 arcs; a triple with all three cross arcs unchanged is still cyclic. This feasible weight has total `h(n)−1`; the gap is exactly 1.

## Reproducible finite evidence

The archive contains explicit compressed rational certificates for all the orders 6–8. The verifier independently forms each TT3 list from bit-coded orientations, verifies the integer-scaled dual inequalities at every arc and checks the objective at most `h(n)−1`. Balanced markers are separately verified by testing cyclic class orientations, not trusted from the solver. The order counts are 56, 456 and 6,880; the 7 cyclic-balanced markers and 7,385 nonbalanced upper certificates account for all 7,392 cases. Zero numerical tolerance is used in the certificate verifier.

As a separate exact optimum audit, the numerical LP proposes rational primal **and** dual vectors; reconstruction is accepted only when all feasibility inequalities and equality of the objectives hold exactly. This checked 7,412 exhaustive unlabeled classes at orders 1–8 and 600 reproducibly seeded controls at orders 8–15 (8,012 optima total), and 164 exact small positive-defect extractions. The orders 4 and 5 include examples attaining gap 1/2. See [fractional/README.md](fractional/README.md) for commands and the actual raw receipts.
