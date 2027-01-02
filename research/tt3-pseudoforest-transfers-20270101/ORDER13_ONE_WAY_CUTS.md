# Order thirteen: one-way cuts and a low-semidegree extension

Write ν₃(T) for the maximum number of arc-disjoint transitive triples.
This note continues [the fixed order-twelve proof](FULL_ORDER12.md) and
is independent of the eight old-core examples in [ORDER13_TWO_ROOTS.md](ORDER13_TWO_ROOTS.md).
It proves the following **subclasses**, not all of order thirteen
or the full [Yuster conjecture](https://www.openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament).

* If a 13-tournament has a vertex of in- or outdegree at most one,
  it has at least **22** transitive triples in a packing.
* If it is not strongly connected, it has at least **23**.
  For a cut with all arcs in the same direction, more precise
  guarantees are below. A **6+7** cut admits a complete decomposition
  of all **78 arcs** into **26** transitive triples.
* No value is asserted for a general strong order-13 tournament
  of minimum semidegree at least two.

| Unordered sizes of the sides of a one-way cut | Guaranteed packing size |
|---|---:|
| 1+12 or 2+11 | 23 |
| 3+10, 4+9, or 5+8 | 24 |
| 6+7 | 26, hence exact for these tournaments |

## 1. Source, sink, and semidegree one

Reverse the tournament if needed, and call the new vertex z, which
dominates all old vertices or all but one. Apply the order-12 proof to
the other vertices. Its construction packs 15 triangles on 11 of
them, leaving a degree-two graph L on ten active vertices and one
isolated old point u. The remaining vertex x is then attached via
a three-edge matching M of L to give the old total of 18.
Throughout, "leave" refers to still unused arcs, with directions
ignored when discussing ordinary matchings.

The graph L−M on the ten active vertices has minimum degree at least
one and maximum degree at most two. On each path or cycle with k≥2
vertices its matching size is at least k/3, so it has a matching of
at least four. Moreover the old arc between x and u is still unused
because M does not touch u.

If z dominates all old vertices, take four additional triangles on
those matching edges, and a fifth triangle on the arc between x and u.
All are transitive, and their old matching endpoints and their new
spokes are disjoint. This gives 23. If there is one exceptional vertex
and it is active, omit from the four-edge matching any edge incident to
it. There are at least three left, and the x,u,z triangle is still
transitive because both x and u are dominated by z. If the exceptional
vertex is inactive, all four triangles from the active matching work.
The resulting packing has at least 22. This does not assume a two-factor
leave for every preassigned choice of the eleven old vertices; it uses
the actual order-12 construction with its own choice of x and u.

The strong components of a tournament are totally ordered, with all arcs
between earlier and later components pointing forward. Thus a nonstrong
tournament has a one-way cut. For 1+12 it has a source or sink. The same
holds for 2+11: either the two-vertex side points outward and has a
source, or it points inward and has a sink. The remaining cut sizes
are treated below.

## 2. Cross-completion rule

Let A,B be sides of a one-way cut. Take any packing inside B, and
suppose we want to use its leave edges together with the edges inside A.
Colour selected edges of the B leave by vertices of A, and selected
edges of A by vertices of B. A colour is an apex in the other side.
Each proposed triangle is automatically transitive because both cross
arcs point in the same cut direction. Within either colour system no
vertex may be incident to two edges of the same colour. The two systems
must also never use the same cross pair.

This rule is sufficient and exact for these proposals: a selected
internal edge determines its only internal arc, so disjointness reduces
to the literal cross incidences. In all four larger cut sizes below we
cover *every* available internal edge in both systems (after packing B
and, for 5+8 if necessary, making the small exchange).

### 3+10

The [certified order-ten rooted tree leave](ROOTED_TREE_AND_ATTACHMENTS.md)
packs twelve inside B and leaves a spanning tree: each of the root’s three neighbours
has two leaf neighbours.
Properly edge-colour the nine edges of that tree with the three
A vertices: put the three different colours at the root, then use
the other two colours on each branch's leaves. Each colour occurs on
two leaf edges. Attach all nine tree edges. At a B leaf whose incident
edge has colour c, the two cross spokes to the other A vertices remain
free. Use one distinct such leaf for each of the three colours to
attach the complementary edge of A. The total is 12+9+3=24.

### 4+9

The [order-nine Hamiltonian leave](MATCHING_AND_NINE.md) packs nine inside B
and leaves a nine-cycle. Take the multigraph K₄ plus one extra copy of
each edge of a three-edge star. It is Eulerian with nine edges. Use the
successive vertex labels in an Euler tour as a cyclic list of colours
for the nine leave edges. Consecutive labels are distinct, and every
pair of distinct colours occurs at a cycle vertex. After attaching the
nine cycle edges, the two unused cross spokes at each cycle vertex are
the complement of its two colours. Choose a vertex for each of the
six distinct complement pairs and attach the six edges of A. The total
is 9+9+6=24.

### 5+8

Use seven transitive triples inside B. The ordinary small fixed-order
bound here is due to [Yuster](https://arxiv.org/abs/math/0304180), as
recorded in the [prior-work note](PRIOR_WORK.md); the present step is
about the leave and the cross completion. The seven unused edges form
a simple graph on eight vertices, every degree odd. The possibilities
are exactly:

1. The 7-edge star (degree 7 and seven degree-one vertices).
2. A tree with adjacent degree-five and degree-three centres;
   the remaining vertices are their leaves.
3. A tree with three degree-three vertices forming a path;
   the remaining vertices are leaves.
4. A triangle of degree-three vertices each with one leaf, plus
   a disjoint edge on the other two vertices.

Indeed the degree sum 14 leaves six increments above the all-ones
sequence, and each increment is even. In case 2 the two high-degree
vertices must be adjacent by the count of leaf incidences. For cases 3
and 4, if e_H counts edges among the three degree-three vertices and
e_L edges among the five leaves, then e_H−e_L=2, so the high-degree
subgraph is a path or a triangle and the other edges are forced.

The star is avoidable. Its centre is incident to no packed triangle.
Take any existing packed transitive triple. At least one of its
three old edges is usable with the centre; a directed cut cannot
include all edges of an underlying triangle. Replace the packed triple
with the centre and that pair. This removes two star spokes from the
leave and puts back the other two old edges of the triple. The new
leave is case 2, with the other old vertex now of degree three.

For each of the three remaining labelled shapes, the attached fixture
specifies a valid cross-completion using **all** seven leave edges and all
ten edges of A. Each fixture is verified by literal edge incidence and
uses 34 of the 40 cross arcs. Relabel from the representative leave
to the actual leave; directions inside the two parts impose no further
restrictions. The total is 7+7+10=24.

### 6+7

Use five transitive triples inside B, another known small fixed-order
bound. The remaining six edges form an even graph, so whatever its
arcs' directions it decomposes undirectedly into cycles. The only
shapes are a six-cycle and isolate, two disjoint triangles and isolate,
or two triangles sharing a single point and two isolates. Two
edge-disjoint triangles cannot share two vertices. For each shape the
literal fixture uses the six leave edges, all fifteen A edges, and
**all 42 cross arcs**. The total is 5+6+15=26, a full decomposition.

## 3. Exact fixtures and independent replay

The paper arguments above reduce the only computer-supported cross
checks to six undirected fixtures in cut13-cross-fixtures.json. Its
two lists use entries (internal endpoint, internal endpoint, opposite
apex); their interpretation does not change if the cut is reversed.

- Python constructs the six fixtures by a deterministic finite search.
- Independent JavaScript just verifies literal cross incidences and
  exhausts the small degree-parity census without sharing that search.
  It tests all 1,184,040 seven-edge labelled graphs on eight vertices
  (8, 840, 5,040, 3,360 parity-valid in the respective shapes) and all
  54,264 six-edge labelled graphs on seven vertices (420, 70, 315 in
  the listed types), plus 48 orientation controls for the star exchange.
- The earlier fixed-order proofs supply the asserted order-nine,
  order-ten, and order-twelve leaves. This supplement does not
  rerun them or claim a new ordinary bound for any of those orders.
  No priority, official submission or stock Lean proof is claimed.

Run the search from this folder with
python3 cut13_cross_completion.py
and the independent receipt with
node replay_cut13_fixtures.js.
