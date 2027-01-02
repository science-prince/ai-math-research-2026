# A single heavy bowtie with internal light edges can always be extended

This is a local colouring reduction for [Royle's matching-pair step](https://lefttosolve.com/p/mo-143656.R3.H2),
not a proof of the entire deficit-three case. It applies whenever the
residual line graph has one exceptional heavy block consisting of two
size-three fibres sharing a single triple, and all other heavy blocks
have size at most four. The residual triple system is linear in the
exceptional block. Triples outside all heavy blocks can be restored
greedily after the argument. The strong-colouring theorem used below is
[Heddon, Theorem 1.2](https://hexagonmath.org/2612.03958v1), credited
as in the earlier heavy-block reduction.

Write the exceptional block as triangles `vab` and `vcd`. Call adjacency
through a residual fibre of size two light. Between the two leaf pairs
`{a,b}` and `{c,d}`, extra adjacencies can only be through the third
axis (the two heavy labels are on different axes), so they form a
matching of size at most two. The centre `v` has at most one external
neighbour, and each leaf at most two light neighbours in total.
Indeed a kept triple uses at least one heavy coordinate.

Delete the bowtie and colour the rest by Heddon's strong four-colouring
theorem: pad the remaining heavy blocks to four and add their clique
edges, leaving a crossing graph of maximum degree two. Ignore the
removed bowtie and postpone triples with no heavy coordinate.
For each bowtie vertex list the colours not used by its already coloured
neighbours. The centre has at least three available colours.
Its chosen colour must be removed from all four leaf lists.

* **Two internal light edges.** They make the leaf graph a four-cycle.
  Every leaf has at most one external neighbour, hence a list of size
  at least two after removing the centre's colour. An even cycle is
  2-choosable: choose two-element sublists; if all are equal alternate,
  and otherwise start at a vertex with a colour absent from its
  predecessor's list, then colour in order. At the end the starting
  colour puts no new restriction on the predecessor.
* **Exactly one internal light edge.** The leaf graph is a four-vertex
  path. The middle two vertices have at most one external neighbour
  and therefore retain at least two colours. If either endpoint
  also retains two colours, colour greedily starting at the other
  endpoint. Failure requires both endpoint lists to shrink to one
  colour, so the selected centre colour must lie in each of the
  endpoint's original two-element lists. There are at most two
  such choices, fewer than the centre's three available colours.

Thus an obstruction with a single bowtie has **no** internal light
leaf edge. This eliminates both internal-edge subcases of the
special `Z=3,n=20` possible critical endpoint in the
[deficit-three order analysis](../DEFICIT_THREE_ORE.md).

For the residual induced-bowtie branch, the following further
separator criterion is useful. For each of the pairs `{a,b}`,
`{c,d}`, its two individually adjusted lists fail to colour the
pair exactly when both were the same two-element set before the
common centre colour was removed, and that colour belonged to that
set. Indeed each list then becomes the same singleton; all other
possibilities satisfy the two-vertex list requirement. In particular,
if a strong colouring of the outside gives one pair unequal
forbidden-colour sets, at most two centre choices can fail overall.

Suppose, for example, the two external neighbour sets of `a,b`
both have size two and intersect at exactly one vertex. Let their
distinct remaining vertices be `x,y`. Unless already adjacent in the
same padded block or in the crossing graph, add the edge `xy` while
colouring the outside. Each endpoint lost its light edge into the
bowtie, so the crossing degree is still at most two. Heddon's theorem
gives unequal colours on `x,y`. The two external forbidden-colour
sets then differ (even if the common neighbour has one of these
colours), and the bowtie extends. Likewise, when the two neighbour
sets are disjoint, it suffices that one outside neighbour of one
leaf can be made adjacent to both outside neighbours of the other
leaf by adding only edges compatible with crossing degree two.
Then its colour belongs to only one forbidden-colour set.

These arguments do not treat every induced-bowtie neighbourhood.
No original Lean proof, official checker result, or full endpoint
colourability is implied by the separator lemmas alone.

## Independent checks

The Python list search checks 15,125 path/centre configurations, 2,500
cycle colours, and the exact 121 two-list tables. The independent
JavaScript bit propagation covers the same 3,025 path-list inputs and
2,500 cycle choices without searching colour products, and enumerates
20,736 linear local coordinate models to check the matching shape of
the internal light edges (3,456 with none, 13,824 with one, 3,456 with
two). Both raw runs end in EXIT 0. These are support checks of the paper
argument, not a complete census of residual order-20 graphs.
