# Order 13: an arbitrary root over a 20-packed core, or a semi-regular core

**N087 partial research, 2027-01-02.** These are fixed-order results
toward [Yuster's conjecture](https://arxiv.org/abs/math/0304180). They
do not cover all order-13 tournaments or the two all-order Lean leaves.
No priority claim, whole-conjecture claim, or official checker claim is made.

## 1. Arbitrary root over a core with 20 transitive triples

**Theorem.** Let `x` be a vertex of a 13-vertex tournament. If deleting
`x` leaves a 12-vertex tournament with 20 arc-disjoint transitive triples
(TT3s), then the 13-vertex tournament has at least 22 arc-disjoint TT3s,
irrespective of the orientations of the twelve arcs incident to `x`.

In the core, each vertex has total undirected incident degree 11. Each
packed triple removes two incident edges there or none. The leave has
six edges in total, since 20 triples use 60 of the 66 edges. Every
vertex has positive odd leave degree, so its degree must equal one.
Thus the leave is a perfect matching. Ignoring directions, add the six
triples that join `x` to each leave edge. Every pair of vertices now
belongs to exactly one triple: this is a **pointed Steiner triple
system of order 13**. Consequently, only its pointed support, not an
isomorphism census of oriented 12- or 13-tournaments, is needed here.

Label the core vertices 0–11, single out root 12, and fix matching
(0,1), (2,3), …, (10,11). The 20 core triples partition the 60 other
core edges. An exact-cover enumeration over the 160 eligible triples
gives 115,200 fixed-matching packings and five pointed orbit types.
The matching-preserving permutations form a group of order
2^6·6!=46,080. The five orbit sizes are 23,040, 23,040, 7,680,
46,080, and 15,360. An independent direct orbit calculation checks
each orbit and that they are disjoint, and recovers the same total
from the two classical unpointed systems, of automorphism orders
39 and 6. See [the source account of both classical systems](https://iris.unipa.it/retrieve/674a8990-dc17-457f-b6b2-f2261c09ebde/Picture%20STS%2813%29_2023_01_05.pdf).
The total is (13!/39+13!/6)/10,395, since 10,395 is the number of
possible mate matchings on the other twelve labels of a fixed root.

For each pointed representative, use a Boolean variable for each
of the 78 arc directions, and another for whether each of the
286 triples is cyclic. The cyclic equivalence is a literal
eight-row truth table: for ordered vertices (a<b<c), the edge
bits on ((ab,ac,bc)) are cyclic exactly at (101) or (010).
Fix the 20 initial core triples to be transitive. No degree or
orientation constraint is placed on the root or on the other arcs.

Choose any small set of at most three original triples to remove.
A candidate trade comprises enough new disjoint triangles, from
the freed edges and the six mate edges and twelve root edges, to
produce at least 22 triangles with the untouched pack. Forbid each
such trade by requiring at least one of its new triangles to be
cyclic. These clauses are **necessary** if the oriented tournament
has no packing of size 22; the proof does not require the search
to generate every possible trade. The certificate shows that there
is no assignment simultaneously satisfying these necessary
constraints and the 20 initial transitivity constraints.

For reproducibility, five CaDiCaL 2.1.2 text LRAT proofs are cut down
to their dependency cones. Independent ordinary unit-propagation
replay checks **all 5,012 retained RUP steps**, ending in an empty
clause in every case. The 6,712 retained input clauses include
3,106 explicit legal trade clauses, with **14,609 literal new
triangle entries**. A separate Python checker derives the arc
truth tables and explicitly verifies each trade's disjointness,
the at-most-three old-triple conflict count, and the resulting
size at least 22. This is a computer-assisted finite proof, not
a Lean proof or a solver-status assertion.

## 2. A sharp application to arbitrary semi-regular deletions

**Corollary.** If deleting some vertex of a 13-vertex tournament
leaves a semi-regular tournament (six outdegrees 5 and six 6), it
has at least 22 arc-disjoint TT3s, and this bound is sharp in this
class. The twelve arcs to the deleted vertex can be arbitrary.

Use the [complete semi-regular order-12 classification](../near-regular/NEAR_AND_SEMI.md).
Its 19,434,747 classes with a size-20 packing are now automatic.
The remaining ten rooted cases arise from the exact exceptional
regular completions via their designated balancing vertices. To
cover these, the auxiliary certificate does something stronger:
from all eleven exceptional regular bases, it tests all thirteen
roots and all 4,096 spoke patterns. The independently checked base
certificates identify all eleven classes before this step.

For a fixed regular packing and root, the triangles through the
root have disjoint pairs of other vertices. Every other old
triangle retains its orientation, and each root triangle becomes
cyclic at exactly one of four assignments to those two spokes.
Whenever at least 22 survive, the original packing suffices.
The literal patch stream gives 22 distinct, disjoint, transitive
triples for every remaining assignment. Separate actual replay
brute-forces **all 585,728** assignments across the eleven bases
without trusting the failure-mask filter and checks each of
**24,776** patches, consisting of **545,072** literal checked
triples. Its base provenance is independently reconciled with
the earlier exceptional and center records.

For sharpness, orient blocks of sizes 4, 4, 5 in a directed
3-cycle; make each 4-block semi-regular and the 5-block regular.
Deleting any vertex of the 5-block leaves three semi-regular
4-blocks with cyclic cross-arcs, hence a semi-regular core.
Every TT3 uses an internal arc. There are only 6+6+10=22 internal
arcs, giving the matching upper bound, the classical cyclic-block
construction already credited to Yuster.

This argument eliminates the need to test all reattachments of
all 1,495,297 regular completions separately. The resulting
semi-regular-deletion bound does not imply an order-13 tournament
has such a deletion or a core with a 20-packing. The general
order-13 problem remains outside this proof.
