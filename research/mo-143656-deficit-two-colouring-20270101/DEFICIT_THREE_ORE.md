# Deficit three: smaller and more rigid possible critical cores

This strengthens the [K₅-free secondary optimum and previous order caps](DEFICIT_THREE_CLIQUE_FREE.md)
for [Royle's six-colouring question, matching-pair step R3.H2](https://lefttosolve.com/p/mo-143656.R3.H2).
It does not colour all deficit-three instances, the whole R3.H2, or the original graph family.

Let (T) be a vertex-minimal non-four-colourable induced graph in the
residual line graph of the selected matching pair. Counts (h_3,h_4,ℓ)
are the numbers of size-three, size-four and singleton coordinate fibres
of (T). Let (Q) count unordered pairs of distinct triples sharing two
coordinates, (Z) count double omissions in the matching pair, and define
(p=9n-4|E(T)|=3n+2ℓ+4Q-6h_3-16h_4).

**Result.** At total deficit three the necessary bounds on (n=|V(T)|)
improve as below. The last column gives all remaining *necessary* tuples
((h_3,h_4,ℓ,Q;p)) at the indicated upper endpoint, not examples.

| (Z) | Previous cap | New cap | Tuples at new cap |
|---:|---:|---:|---|
| 0 | 19 | 17 | (9,0,0,0;−3), (9,0,0,1;1), (9,0,2,0;1) |
| 1 | 21 | 19 | (7,1,0,0;−1) |
| 2 | 21 | 21 | (5,2,0,0;1) |
| 3 | 20 | 20 | (3,3,3,0;0) |

At the endpoints for (Z=1,2,3), the whole graph (T) would be linear
(no repeated pair) and 5-critical, with respectively 43, 47, and 45 edges.
In the (Z=0), (ℓ=2) endpoint tuple, (T) would also be 5-critical.

## 1. Critical density and the partwise parity test

Write (ρ(U)=18|U|-8|E(U)|). Take a spanning 5-critical subgraph
(J) of (T) by edge-minimisation, which stays spanning by
vertex-minimality. By [Kostochka and Yancey, Theorem 10](https://arxiv.org/abs/1408.0846),
a non-5-Ore 5-critical graph has (ρ≤4); a 5-Ore graph has
(ρ=10) and order (1 mod 4). Each edge of (T) not in (J)
reduces (p(T)) by 4 from (p(J)). Therefore either (p(T)≤2),
or (p(T)=5) and (T) itself is 5-Ore of order (1 mod 4).
Indeed, the exact edge count comes from adding clique edges one fibre at
a time and subtracting the duplicate (Q) edges.

In part (i), (Z_i∈{0,1}), with (Σ Z_i=Z).
The full residual has (Z_i) size-four and (3-2Z_i) size-three fibres
in that part. In (T), if (b_i,a_i) are the corresponding retained
counts, then (b_i≤ Z_i), (a_i+b_i≤3-Z_i), and
    r_i = n − 4b_i − 3a_i ≥ 0,   0 ≤ ℓ_i ≤ r_i,   ℓ_i ≡ r_i (mod 2).

Also (n≤3h_3+4h_4) by the minimum-degree-four condition.
For completeness the upper-end arithmetic is short:

* (Z=0): the maximal heavy budget is (h_3=9). At (n=19) even
  (ℓ=Q=0) gives (p=3), and the Ore congruence excludes this order.
  At (n=18) each fully retained part forces an odd singleton count,
  so (p≥6); losing a heavy fibre also gives (p≥6).
  At (n=17) either (h_3=8,ℓ=1,Q=0,p=5), or all nine
  heavy fibres remain and (p=-3+2ℓ+4Q), with (ℓ) even.
  Only ((ℓ,Q)=(0,2),(2,1),(4,0)) then give (p=5).
* (Z=1): full retention is ((h_3,h_4)=(7,1)).
  At (n=21) only (p=5,ℓ=Q=0) remains. At (n=20),
  full retention gives (ℓ≥3) and (p≥8);
  losing or truncating a heavy fibre also gives (p>2).
  At (n=19) only full retention and (ℓ=Q=0) give (p≤2).
* (Z=2): at (n=22), full retention requires (ℓ≥3)
  and (p≥10); losing or truncating a heavy fibre increases the potential floor
  by at least six, excluding that case even before parity. At (n=21)
  the only full-retention candidates are
  ((ℓ,Q;p)=(0,0;1),(2,0;5),(0,1;5)), since (ℓ) is even.
* (Z=3): full heavy incidence is 21, so (n≤21).
  At (n=21) the heavy fibres partition (T) into blocks of size at
  most four; [Heddon's strong-colouring theorem as used here](HEAVY_BLOCKS_AND_CHAIN.md#1-an-all-deficit-sufficient-criterion)
  excludes this. At (n=20) all heavy fibres are full and the
  previous proof forces a single bowtie and otherwise disjoint heavy
  fibres. Each part has an odd number of singletons, with total
  (ℓ≥3) odd, and (p=-6+2ℓ+4Q≤2) gives just
  (ℓ=3,Q=0,p=0).

Order congruence and the full-retention potential floor also exclude all
orders above the upper ends considered in the first three bullets.
We now remove the stated Ore cases; this is the structural part of the result.

## 2. Turning an intercalate gem into an edge

Use the terms diamond and emerald from [Postle, Definition 2.2 and Lemma 2.7](https://arxiv.org/abs/1602.03098):
the former is (K₅-e) with the three central vertices of degree four;
the latter is a (K₄) all of whose vertices have degree four. Every
5-Ore graph has such a gem avoiding any specified vertex.

Here and below the graph representation is by *distinct* triples.
A **linear** four-clique is either in a common fibre or is an
**intercalate**: the three coordinates each give one of the three
perfect matchings on the four vertices. Indeed, if three members share
a fibre, a fourth outside it can meet at most two by the other coordinates.
Otherwise each vertex must meet its three neighbors along three separate
axes. A linear induced diamond is impossible: if the central triangle
shares a fibre both tips must join it; otherwise each linear four-clique
with that triangle completes the same uniquely prescribed triple.
A five-clique with (Q≤1) is also impossible when the maximum fibre
size is four: delete one endpoint of the repeated pair, if any. The
linear four-clique left behind cannot be hit from outside a common fibre
by only two axes. In an intercalate, if the deleted vertex shares two
coordinates with one member, adjacency to that member's third-axis
partner would force the deleted triple to be identical to the member.
In the case with no repeated pair, a fifth triple meeting an
intercalate would have to meet all four exactly once. Each label it
uses meets zero or two of the intercalate vertices, so it would
need two disjoint pairs from different axes. No such pairs exist.

Suppose an intercalate emerald of a 5-Ore triple graph has no incident
repeated pair. Each vertex has one external neighbor; its one
globally size-three fibre accounts for this neighbor, and the other
two fibres have size two. The size-three fibres therefore correspond
to the two disjoint edges of one perfect matching, on a single axis.
Write (x,y) for their distinct external triples. They must have the
same colour in every proper four-colouring of the outside, since
different colours allow the two emerald pairs to avoid their respective
forbidden colours. This also follows by the four-list argument below.
In particular (x,y) are nonadjacent.

Delete the four emerald vertices and merge the two now-singleton
labels on that axis to add exactly the edge (xy). This does not
introduce a repeated pair; it preserves the singleton count (the two
labels were originally size three) and the fibre bound. The new graph
is 5-critical. It is not four-colourable by the forced equality.
After deleting any other edge or vertex, restrict a four-colouring of
the corresponding proper subgraph of the old graph. If (x,y) both
remain, distinct colours are forced in that colouring by the emerald,
which is still present. Deleting (xy) itself gives the old outside
graph. The operation removes four vertices and a net nine edges, so
(ρ) is unchanged and the new graph is 5-Ore by the same density theorem.

The same reduction works when the triple graph (T) has a spanning
5-Ore graph (J) plus at most one extra edge and the emerald in (J)
has no incident extra edge or repeated pair in (T). Apply the reduction
to both graphs; the new triple graph is still vertex-minimal non-four-colourable
and the new spanning graph is 5-Ore. The extra edge cannot be (xy),
since the outside of vertex-minimal (T) is four-colourable, and otherwise
different colours of (x,y) would give an extension to (T).

## 3. Excluding sparse representations of 5-Ore graphs

**(a) At most one repeated pair.** There is no 5-Ore representation when
the maximum fibre size is three and (Q≤1), or when the maximum is
four with (Q=0,ℓ≤3) or (Q=1,ℓ≤2).
Choose a gem avoiding one endpoint of the repeated pair, if one exists.
It is linear and cannot be a diamond; a 5-Ore graph here is (K₅)-free
so the missing edge of a diamond is genuinely absent. A common-fibre
emerald needs a size-four fibre. Each emerald vertex not on the repeated
pair requires a singleton: two other nonsingleton fibres would give
two distinct outside neighbors. Thus the stated singleton bounds forbid it.
For an intercalate each relevant fibre contains two emerald vertices.
Consequently the sum over its vertices of the three fibre surpluses
(mu-2), where (mu) is global fibre size, is even. By degree four
this sum equals 4 plus the number of repeated-pair incidences. A single
one is impossible, so the intercalate can be reduced as in Section 2.
Descent, preserving the stated bounds, cannot reach (K₅); hence
such an Ore graph did not exist.

**(b) Two repeated pairs without singleton fibres, maximum fibre three.**
A five-clique with these parameters is impossible. If the repeated
pairs share an endpoint, remove it and use the argument with the
resulting linear intercalate. If they are disjoint, removing a vertex
of one pair gives a four-clique with exactly one repeated pair. Such a
clique consists of two size-three fibres on different axes overlapping
in the two repeated vertices, and a size-two fibre on the remaining
axis joining the tips. Indeed, on four vertices the three axes supply
seven adjacencies with multiplicity. With maximum fibre three the
only counts are ((3,3,1)) or ((3,2,2)); in the latter a point
outside the size-three fibre could meet at most two of its three
vertices. For the fifth vertex to repeat with one tip of the
((3,3,1)) clique without taking its saturated size-three label,
it must take that tip's other two labels. To meet the two repeated
vertices of the clique it then needs exactly the saturated label after all.

Take a gem avoiding one endpoint of one repeated pair. It has at most
one internal repeated pair. In a diamond each tip needs an axis not
shared with any central vertex, since it has an outside neighbor
but the three central vertices, already of degree four, do not.
Thus each of the two four-cliques formed by a tip and the central
triangle must be nonlinear: linear intercalate tips have all axes
used, and a linear common-fibre four-clique is too large.
Their only repeated pair must be in the central triangle. Both
tips must complete the same type ((3,3,1)) relative to it: each
takes the other common label of the repeated pair than the one used
by the third central vertex, and shares that third vertex's final
coordinate. This would make the tips adjacent. Hence there is no diamond.

If the emerald is an intercalate, the parity argument forces zero or
two repeated incidences. Two incidences at the same emerald vertex
require three size-three fibres there; two external repeat witnesses
would each have to use two of the three labels, so they would overfill
at least one fibre. With the incidences at distinct vertices, the
size-three edges in the intercalate have degree sequence (2,2,1,1)
and form a path. The two middle vertices must share the same repeat
witness, the third member of their common fibre. But the end edges
of the path lie in different fibres of a single axis, so that witness
cannot belong to both. There are no repeated incidences, and the
Section 2 reduction again preserves every required bound.

It remains to rule out a nonlinear emerald of type ((3,3,1)).
The two repeated vertices have their two size-three fibres saturated
inside the emerald, and each has one external neighbor on its remaining
axis, through distinct labels. Each tip needs an external neighbor
on its unused axis because there are no singleton fibres.
If the common tip fibre also had a third point, this point would
have to be both those external neighbors (the tips have degree four),
adding two further repeated pairs, impossible. Thus each vertex
has just one external neighbor, with no external repeated pair involving
the gem. For any outside four-colouring, the four available colour
lists on the emerald each have size three. Their system of distinct
representatives fails only if all four forbidden colours are the same:
Hall's condition is already automatic for subcollections of size at
most three. In particular the external neighbors (x,y) of the
repeated core vertices are forced equal. Deleting the emerald and
merging their now-singleton same-axis labels gives a non-four-colourable
triple graph with maximum fibre size three and (Q≤1).

To see why this contradicts (a), every proper nonempty vertex subset
of a 5-Ore graph has induced (ρ≥18). This follows directly by
induction on Ore composition. For a proper subset of (K₅) it is a
one-line count. For a composition use its edge-side (A), vertex-side
(B), and join vertices (x,y). If both join vertices belong to the
subset, the potential equals the sum of the potentials in the edge-side
set and the collapsed vertex-side set, minus 10. In this calculation
splitting contributes (+18), double-counted join vertices contribute
(-36), and the removed edge contributes (+8). At least one
side set is proper, so the sum minus 10 is at least 18. If just one
join vertex occurs, the formula instead subtracts 18, and adds
8 for each omitted split-side edge whose other endpoint is included.
The edge-side set is proper; if the collapsed vertex-side set is full,
at least one such edge is omitted because a split part is nonempty.
The bound follows in both cases. If neither join vertex occurs the
two sets are disjoint and each nonempty one proper. This completes
the induction. In the graph outside the emerald plus (xy),
every nonempty induced set therefore has (ρ≥18-8=10).
Any 5-critical subgraph has (ρ≤10) by Kostochka and Yancey,
and so has equality, is induced on its vertices, and is 5-Ore.
Its representation contradicts (a). This finishes the exclusion
in (b), by descent for the linear-emerald case.

**(c) One extra edge, linear case.** A vertex-minimal non-four-colourable
linear triple graph cannot consist of a spanning 5-Ore graph and at most
one extra edge if its maximum fibre size is three, or if its maximum
is four and (ℓ≤2). In the Ore graph a diamond would remain an
induced diamond in the host, since the host has no (K₅).
An emerald in a common size-four fibre needs at least three singletons:
at most one vertex can have an extra incident edge. Otherwise the
emerald is an intercalate. At most one of its degrees reaches five
in the host; the even surplus sum shows none do. The jointly valid
edge replacement from Section 2 preserves the hypotheses and descends
to contradiction. This includes the case with no extra edge.

## 4. Application and independent audit

In the (Z=0) upper-end cases with (p=5), use (a) for (Q≤1)
and (b) for (Q=2,ℓ=0). For (Z=1,n=21), and the two (Z=2,n=21)
cases with (p=5), use (a). This gives the displayed upper-end tuples.
At (Z=1,n=19) or (Z=3,n=20), removing a single edge from (T)
already raises its critical potential above 2 without permitting the
Ore alternative. At (Z=2,n=21) and at (Z=0,n=17,ℓ=2), that
alternative would mean exactly one missing edge in the 5-critical
spanning graph; (c) excludes it. Thus the asserted residual graphs
would themselves be 5-critical.

The Python audit enumerates all coordinate-partition triples on four
and five vertices and the partwise parity/size inequalities.
The independent JavaScript enumerates the order frontier using aggregate
incidence and singleton totals; it checks the four-colour list extension
for all (4^4) assignments, and the proper-subset potential for exact
small Ore composition examples. These are checks of supporting steps,
not a SAT or colouring census of whole candidate cores.

This is a paper-proof stage. No full Lean verification, original
checker result, official PR, or completed deficit-three colouring is claimed.
