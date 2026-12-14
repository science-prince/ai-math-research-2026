# An explicit load cap for a tree-packing prefix

**Status.** A standalone finite result checked in Lean 4.33.1, together with
a conditional transfer. Not a proof of the full tree packing conjecture,
a verification of any registered Left to Solve leaf, or a claim of priority.

## Result

Take integers m ≥ 2, q ≥ 0 and n satisfying

    10q ≤ m,    (q+3)² < 8m,    2m ≤ n+2+q.

Choose any tree Tₖ of each order k = 2,…,m, independently and without
degree constraints. They pack edge-disjointly in Kₙ so that the maximum
degree of the union is at most **m−1**. The union has exactly m(m−1)/2
edges. Vertices can be shared *between* trees, not within an embedding.
One-vertex trees contribute no edges and are not part of this schedule.

* `Prefix62.packed` (Pack62.lean), and `twice` for q=0 (n ≥ 2m−2).
* One admissible q is min(⌊m/10⌋, ⌊√(8m−1)⌋−3). Examples:
  (m,q,n) = (60,6,112), (100,10,188), with caps 59 and 99.
* The **cap**, not the host-size threshold, is optimal uniformly over
  input families: include the m-vertex star. No packing, in any order
  and on any host, can lower the load at its center's image below m−1.
  See `sharp_unordered` (Transfer62.lean). This lower bound does not
  assert that every individual family requires load m−1.

## What the model represents

All definitions and statements live in `Prefix62`. A host is a list V
of n distinct natural-number labels, representing the complete graph on V.
`Built` in Host62.lean starts with one vertex and adjoins a fresh vertex
by one edge to a previous vertex. Edges are stored as child-parent pairs;
`links` reads both orientations. `Simple` excludes loops and repeated
undirected edges; `Avoids` excludes both orientations of an old edge.
`Schedule m` orders arbitrary `Piece`s by decreasing size m,…,2.
`Packing V old ps out` gives an injection per tree, avoids all old
edges at each step, and records the resulting edge list. `Fits` permits
a permutation of pieces before packing.

**Paper-level equivalence.** Each such construction is connected and
acyclic, since adding a leaf preserves both properties. Conversely, label
an arbitrary finite nonempty tree injectively by natural numbers and
root it anywhere. In any parent-before-child traversal each new vertex
has one earlier neighbour, its parent: a second would make a cycle.
Adjoining the vertices in this order constructs the required lists
(new entries are prepended). This is not a restriction to special
labelled trees. Embeddings transfer along the relabelling. The vertex
chosen later to have maximum degree need not be the initial root.
The comparison with ordinary graphs here is mathematical prose, not a
formal equivalence with Mathlib's `SimpleGraph.IsTree` or an official
packing predicate.

## Why the load cap holds

Before placing the order-k tree, put t=m−k. The old edge list E has
twice its size equal to B=t(m+k−1); the sum of the old degrees over the
host is at most B (equality holds for supported edges). Keep all degrees
≤ m−1. Write

    L=m−⌊k/2⌋,    R=t+1,    f(i)=min(L,max(0,i+1−k)).

The core argument in Core62.lean looks at a current pool of i host
vertices. Old degrees are fixed, not recomputed on the smaller pool.
Remove any vertex whose old degree is ≥ f(i). If none exists, every
vertex has load < L and can avoid both its old neighbours and any
list of fewer than k occupied vertices when selecting a new site:
the two forbidden lists combined have length < i. When placing a
neighbour, the already mapped parent is among the occupied vertices.
This is the `CanGrow` property.

For i pool vertices maintain two strict inequalities on the sum b of
their old degrees:

    b < iR,                   2b < T(i) = 2 Σ_{j=1}^i f(j).

Removing a vertex of degree ≥ f(i) preserves the second. If f(i) ≥ R
it also preserves the first. Otherwise all smaller fees are ≤ R and
the surviving second inequality implies the first. Thus the pool
cannot empty; when peeling stops, the first inequality supplies a
site of load < R.

Here is the budget check in Budget62.lean, with differences interpreted
as integers in these displayed identities. Let A=k+2t, D=max(0,n+1−k)
and H=min(L,D). Then T(n)=H(H+1)+2(D−H)L by the fee recurrence.
Under the hypotheses D ≥ L = ⌈A/2⌉. The first budget follows from

    4(nR−B)=(2t−q−1)²+8m−(q+3)²+4(n+2+q−2m)(t+1) > 0.

For the second budget,

    4T(n) − (4DA+2A−A²) = (2L−A)(4D+2−2L−A) ≥ 0,
    4DA+2A−A² ≥ 3A²−(2+4q)A,
    5(3A²−(2+4q)A−8B) ≥ 13(k−t)²+3t²−10(k−t)+10t > 0.

The last line uses 10q ≤ k+t and integrality: 13r²−10r is positive for
each nonzero integer r, and r=k−t and t cannot both vanish. Thus 2B<T(n).

Place a maximum-degree vertex at the reserved site of load ≤ m−k. Its
increase is at most k−1. All other degrees in that tree are ≤ ⌊k/2⌋:
the sum of the degrees of two distinct tree vertices is at most k
(`Built.two`), since their incident edges overlap in at most one edge.
The other sites have load < L, so the cap is preserved everywhere.
`marked` (Grow62.lean) ensures an injection at the designated site by
leaf induction. If removing the marked leaf, first reserve its site and
choose a legal site for its parent, then recurse with that parent marked;
otherwise embed the smaller tree and place the leaf last. The count and
simplicity invariants advance in `stage`; `complete` iterates.

## Residual and conditional transfer

`residual_ready` (Remainder62.lean) deletes the prefix from Kₙ. Each
vertex loses at most m sites including itself, so degrees are ≥ n−m
and every two distinct vertices have ≥ n−2m common neighbours.
`Reserve` includes these inequalities, simplicity, support, and the
exact deleted-edge count. Lower bounds may be vacuous for small n.

Fix natural numbers D and J with J ≥ 2. `TailAssumption D J` asserts:
for all sufficiently large n, putting m=⌊n/J⌋, after deleting **any**
E satisfying `Reserve`, all families Tₙ,…,Tₘ₊₁ with individual degrees
≤ D pack into the residual graph. Assuming this, `conditional_large`
proves eventual packing when only the larger trees have that degree
restriction. `conditional_bounded` specializes to all trees bounded.
`tail_count` verifies the count for a packed tail. These are **implications**;
the tail input is not discharged in Lean.

**Literature context, not part of the checked proof.** See [Joos, Kim,
Kühn and Osthus, Optimal packings of bounded degree trees](https://arxiv.org/pdf/1606.03953),
Theorem 1.7 (p. 3) and the proof of Theorem 1.2 (§10.2, p. 55).
The latter already uses a greedy short prefix in increasing order,
keeping residual minimum degree ≥ (1−2ε)n for a prefix of order εn,
then a deep quasi-random decomposition theorem. Here the standalone
prefix uses decreasing order and two strict budgets, obtaining the
explicit m−1 load bound. This is a comparison of methods, not a
best-known bound or a stronger overall theorem.

On paper, Theorem 1.7 supplies the tail assumption for a sufficiently
large J depending on D. Use degree parameter max(D,1), δ=1/10 and
the resulting ε>0, then take J≥20 with 2/J≤ε. The two residual bounds
give (ε,1)-quasi-randomness. Trees of orders ⌈n/10⌉ through ⌊9n/10⌋
are in the tail and number at least 0.6n for large n; split off that
subfamily and put all other tail members in the second family. Their
total edge count is exactly n(n−1)/2−m(m−1)/2. This invokes an external
theorem and cannot be counted as a Lean proof of the tail.

## Offline replay

Use Linux, Python 3.10+ standard library, and the Lean 4.33.1 distribution
with both `lean` and `leanchecker` on PATH. From the unpacked directory:

    sha256sum -c SHA256SUMS
    python3 -I -B replay.py

The script copies only sources into a new temporary directory, rebuilds
all eight modules (Init only) with implicit variables disabled and
warnings fatal, checks axiom reports for six endpoints, then separately
replays all eight modules with leanchecker. It runs `examples.py` as an
independent numerical check, not as an oracle for Lean. This variant
peels vertices failing the actual growth condition or the load bound;
these removals also have load ≥ f(i). It tests all 9,550 unlabelled
family choices across m=2,…,8 at n=2m−2, and twelve larger examples.
The included `replay.log` is a reference transcript; elapsed times vary.
No Mathlib, network, or precompiled project files are used.
