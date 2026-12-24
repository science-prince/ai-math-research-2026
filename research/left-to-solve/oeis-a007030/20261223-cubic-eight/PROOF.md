# A007030: exactly eight cubic vertices at order 18

**Scope.** Exact finite subcensus with paper-topological reduction, full exact
computational replay and kernel-checked abstract matching. This is not a
complete Lean proof of the official count. No publication priority claim.

| Independence number | Non-Hamiltonian | Hamiltonian | Total |
|---:|---:|---:|---:|
| 8 | 264,355 | 1,257,654 | 1,522,009 |
| 9 | 118,180 | 111,812 | 229,992 |
| 10 | 378 | 0 | 378 |
| Total | **382,913** | **1,369,466** | **1,752,379** |

These are unlabelled simple spherical triangulations, up to abstract graph
isomorphism. The new disjoint independence-8 and independence-9 scopes
contain 382,535 non-Hamiltonian and 1,369,466 Hamiltonian classes. The 378
independence-ten classes are included for completeness, not counted as
a newly established class. Cross-checks: nine-cubic alpha=9 gives 39,636
non-Hamiltonian and 16,684 Hamiltonian (prior personal #311), nine-cubic
alpha=10 gives 774 non-Hamiltonian, and ten-cubic alpha=10 gives 414
non-Hamiltonian. An independent ten-set has at least 30 incidences with
the 32 faces, none counted twice, so at most two of its vertices can have
degree at least four. Thus the three alpha=10 rows exhaust the earlier
independence-ten scope (sum 1,566); here they are corroboration only.

## 1. Unique core and exhaustive generation

Adjacent cubic vertices force the whole graph to be K4: their two common
neighbors give the other corners and all four triangles are faces by
the two cubic rotations. The cubic vertices therefore form an independent
set. Delete all of them; their open stars have disjoint interiors and
reduce to triangular faces of a simple spherical triangulation H.
The eight resulting faces are distinct because repeated boundaries on
opposite sides would give only the triangular core, not order 10.
Conversely insert one vertex in each of eight distinct faces and join it
to its three corners. The result has exactly eight cubic vertices iff
each degree-three vertex of H is incident to at least one marked face:
each old degree increases by exactly its number of incident marks.
The same reasoning applies to nine- and ten-cubic cross-checks.

Each simple spherical triangulation above tetrahedral order has an edge
in no separating triangle. With separating triangles, choose a side
disk of one having a minimum number of faces. It has an interior
vertex. An edge at this vertex and every 3-cycle containing that edge
are contained in the closed disk: neighbors of an interior vertex
lie there, and no edge joining two boundary vertices can be an
additional edge outside the boundary because they are already adjacent.
The 3-cycle bounds a proper subdisk on that side, hence cannot be
separating by minimality. Without separating triangles take any edge.
Contracting the edge removes only the two facial duplicates and
leaves a smaller simple spherical triangulation; its inverse is a link
split. Contracting can equally be seen from the two endpoint links,
which meet in the opposite vertices of the two incident triangular
faces and have no other common vertices. Remove the two incident
triangles and splice the two remaining link arcs. This is the
classical triangulation generation by vertex splitting, cited in
SOURCES.md.

The program starts at the oriented tetrahedron and tries every vertex
and every unordered pair of distinct neighbors in its cyclic link.
It transfers to a new vertex the faces of one interval between the
selected endpoints, then joins the two boundary sides by two triangles.
Each operation gives a simple sphere; taking the other interval just
exchanges the two split endpoints. Hence generation is complete by
induction, without assuming OEIS counts are correct. A directed
edge-rooted rotation is encoded by traversing vertices in discovery
order, each cyclic list read from its first parent. Identical codes
give an explicit relabeling, and conversely. Minimize over roots and
both orientations. Whitney's unique embedding theorem for 3-connected
planar graphs identifies this with abstract graph isomorphism. The
intermediate counts are 1, 1, 2, 5, 14, 50, 233, independently agreeing
with A000109. Comparing rooted codes also finds the full automorphism
action on faces, independently rechecked using adjacency backtracking
with degree and neighbor-degree profiles only as pruning.

The cubic set in an expansion is intrinsic. Thus two expansions are
isomorphic precisely when their core-with-marks pairs are isomorphic;
a core map preserving marks extends. Count matching-set orbits
explicitly and separately verify total and Hamiltonian orbit counts
by Burnside fixed-mask sums in the nontrivial actions.

## 2. Cycle lifts: exact local obstruction and generating polynomial

Compress each inserted vertex of an expanded Hamiltonian cycle by
replacing its two incident edges in that cycle by the corresponding
triangle edge. The inserted vertices are independent and the core
has at least four vertices, so this gives one undirected Hamiltonian
cycle C of the core. It assigns each marked face to a different
incident cycle edge. Conversely every such assignment lifts C by
replacing each assigned edge by the two-edge path through that
inserted vertex. This general assignment observation is prior; the
following explicit block criterion avoids general matching.

Put the edges of C as positions in cyclic order. A face may contain
zero, one, or two positions. A two-position face is an ear joining
consecutive positions, and two distinct faces cannot join the same
pair since two consecutive edges determine a unique vertex triple
and the sphere has at least four vertices. Thus all ears form a
simple subgraph of the position cycle. Each position has two
incident faces, so its number of one-position faces is two minus
its ear-degree. A zero-position face cannot be marked if C is to lift.

A path component with r positions contains r−1 ears and two
single-position faces at its endpoints (both at the sole position
if r=1). All r+1 faces cannot be assigned to r positions. Conversely,
if the right endpoint face is unmarked, assign the marked ears
rightward. If the left is unmarked, assign leftward. If both are
marked, some ear is unmarked. Split at that gap; assign rightward
on the left path and leftward on the right path. The endpoint
faces occupy their own positions unopposed. Therefore the sole
obstruction in a path component is that all its faces are marked.
In the exception of a full cyclic ear component there are no
single-position faces and each ear can independently use its first
position in a consistent orientation.

The generating polynomial of all liftable mark sets for this
fixed C, before filtering unmarked core degree-three vertices, is
\[
  \prod_{\text{ear paths with } r \text{ positions}}
       \bigl((1+x)^{r+1}-x^{r+1}\bigr),
\]
or \((1+x)^{|C|}\) for a full cyclic ear ring. Its coefficients count
mark sets, not assignments. The total Hamiltonian test is a **union**
over all C, not a sum of these polynomials. Classical literature on
face types and adjacent ears is credited in SOURCES.md.

The program computes the bitset of eligible face masks for each core
cycle by this obstruction formula, and checks its entirety against
an independent edge-by-edge matching DP, not just fixed-cardinality
masks. The DP starts at the empty set; on each edge add at most one
incident as-yet unassigned face, applying the bit shift only to masks
where this face's bit is zero. It uses the old state for each of
the edge's face alternatives. Bitsets agree for all 16,780 order-10
core cycles (65,536 masks per cycle, simultaneous integer operations).
The program separately checks recursive matching samples and a direct
Hamiltonian subset search on 466 expanded graphs, selected to cover
both statuses in every core where both occur.

## 3. Independence test and scope

For each independent core set I let B(I) be the faces that touch I.
In the expansion with marks S the best independent set using the
core portion I has size \(|I|+|S|-|S\cap B(I)|\): precisely the marked
faces not touching I may contribute their new vertex. A separate
integer-mask cardinality DP implements the thresholds 9 and 10.
The degree-incidence bound \(3\alpha\le32\) and the independent
inserted set give \(8\le\alpha\le10\); the count is also checked by a
plain maximum independent-set recurrence on the 466 expanded
graphs. No inference of toughness is made from alpha at most nine.

The paper argument plus exact Python establishes the finite census.
Lean validates the abstract path criterion and the full-ring
assignment, including the one-position endpoint collision. It does
not formalize the generator, embedding theory, entire census, or the
official 1,879,665 claim.
