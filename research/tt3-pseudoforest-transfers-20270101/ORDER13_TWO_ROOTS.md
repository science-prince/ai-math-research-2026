# A two-root leave criterion at order thirteen

An 11-vertex tournament with a 15-triangle packing has ten old arcs left.
This stage studies the case where its leave L consists of two oriented
triangles, one **consistently directed** 4-cycle, and an isolated vertex w.
The orientations of the two triangles need not be cyclic. Add arbitrary
vertices x,y, including either direction for xy. We ask exactly when it
is possible to add seven arc-disjoint transitive triples without undoing
any of the fifteen already packed.

An old arc u→v is suitable for root x exactly unless x dominates u
and loses to v. Adding triangles with exactly one new root corresponds
to choosing edge-disjoint suitable matchings for x and y. The two roots
may use the same old vertices, since their spoke arcs are different.
A triangle using both roots consumes xy and a shared old pivot, so at
most one such triangle is possible.

## 1. Exact criterion for one leave

Call an old triangle *bad* if the two roots have the **same single suitable
edge** there. Let b be the number of bad triangles. Let c be the largest
total number of edges in two edge-disjoint suitable matchings on the directed
4-cycle, one per root. Then seven extra triangles are possible exactly in
the following cases:

| Condition | Seven extra triangles? |
|---|---|
| c − b ≥ 3 | Yes, without using xy |
| c − b = 2 and b > 0 | Yes, pivot at a bad triangle's unused third vertex |
| c − b = 2 and b = 0 | Yes exactly when {x,y,w} is transitive |
| c − b < 2 | No, even allowing old-only triangles |

Each root has a suitable edge on an old triangle, because a triangle
contains a directed two-edge path, whose two arcs cannot both be
unsuitable. The two roots can choose distinct edges unless the triangle
is bad. A bad triangle is transitive: two unsuitable arcs on three
vertices must have a common source or sink, and require opposite marking
of that vertex versus the other two. Moreover, the common singleton
edge determines the entire root sign pattern on the triangle. Hence in a
bad triangle the two roots agree at all three vertices. One can use its
common suitable edge for one root and its third vertex for an additional
triangle through both roots. An old transitive triangle is also an
allowed choice, but consumes all three old arcs and contributes only one,
so never improves the capacity 2 minus its bad indicator.

On the directed 4-cycle a root can forbid at most two edges; two such edges
must be opposite, and the two root signs alternate around the cycle.
Each suitable set contains an opposite pair. The joint capacity c is four
if the two roots can choose different opposite pairs. It is two if both
suitable sets are exactly the same opposite pair. Otherwise it is three:
take one root's opposite pair, then any suitable edge of the other outside
it; if none exists, that other root uses the pair and the first uses its
available extra edge. The c = 2 case is exactly **the same alternating
root signs** on the 4-cycle.

The capacity of the three components without xy is 4 − b + c, since
choices in disjoint components share no spokes. This proves the first
and last rows of the table. At equality c − b = 2, all capacities must
be attained and a single double-root triangle added. If b > 0, use the
third vertex of any bad triangle as its pivot. If b = 0, then c = 2.
A pivot on a 3-cycle loses one of its two necessary contributions. A
pivot on the 4-cycle blocks one of the two necessary common opposite
edges. An old-only triangle does not recover these losses. Therefore
the only possible pivot is w, which proves the remaining row.

## 2. An exact choice-of-leave criterion

Suppose a family of 15-packings on the same old eleven vertices has
leaves of this shape, with **both** old triangles consistently directed
in every leave. Thus b = 0 for every choice of root signs. A given
leave fails for seven additional triples exactly when:

1. both roots have the same alternating signs along its directed 4-cycle;
2. its isolated vertex makes a cyclic triangle with x,y.

Let U be the undirected union of the 4-cycles across the family and I
the set of isolated vertices. Then choosing a leave after seeing the
two new roots works for **every** attachment exactly when either
**U is nonbipartite** or **I meets V(U)**.

Indeed simultaneous failure would give a common bipartition sign on U
and also demand opposite root signs at every vertex of I. Either condition
blocks this. Conversely, for bipartite U disjoint from I, give the two
roots the same alternating signs on U. At each vertex of I choose opposite
signs that form a cyclic triangle with a fixed orientation of xy. Complete
the masks arbitrarily elsewhere. Every family member fails. This converse
is only about retaining one of the specified old packings, not about the
existence of a different 22-packing.

In particular, two viable leaves suffice if an isolated vertex of one
lies on the 4-cycle of the other. Another sufficient condition is two
different 4-cycles on the same four vertices, whose union is K4.

## 3. Explicit examples and limits

The [eight independent literal fixtures](two-root-leaves.json) each contain
two valid fifteen-packings of one eleven-vertex tournament satisfying this
family condition. All eight have an isolated vertex of one leave on the
other's 4-cycle. Four also have a nonbipartite cycle union. Thus every
13-vertex tournament extending any one of these cores has at least
22 arc-disjoint transitive triples. This is a sufficient subclass,
not a classification of all old eleven-vertex tournaments or a proof
of the order-thirteen conjecture. The three cyclic blocks of sizes 4,4,5
from Yuster's standard construction supply the universal sharpness
candidate 22, not an argument for the general lower bound.

An attempted simpler method cannot work with these ten-edge 2-factor
leaves: first add one root z using three old leave edges and try to leave
four disjoint directed two-edge paths on twelve vertices. Because the
old isolate w has only the z-spoke left, its path must use w and z and
one other old vertex v. That vertex must have a free z-spoke. The
three remaining paths use six old leave edges avoiding v. The previous
three old edges also avoid v, whose two incident old leave edges exist:
there are only eight old edges avoiding v, not nine. This rules out
that particular path-partition method, not four additional triangles
by a different method.

## 4. Verification

- `discover_two_root_leaves.js` finds the literal examples with the prior
  geometry search. `audit_two_root_leaves.py` reconstructs the leave from
  each actual packing and checks all sixteen packs independently.
- The Python program separately forms all local oriented-triangle and
  directed-4-cycle profiles and examines every assignment of their old edges
  to the roots. It compresses only identical exact capacity-and-pivot
  signatures. Its 288 combined states account for 536,870,912 oriented
  local patterns, including 1,304,896 failures. This count is symbolic
  multiplicity of checked profiles, not separately simulated tournaments.
- The fixture SHA-256 is
  `14c78904088b03374daa7c7557f72456db52fe43b92fa5fe8a287aae864d9386`.
  The two raw logs both record exit zero. The abstract proof is not a
  stock-checked Lean result or an official submission.
