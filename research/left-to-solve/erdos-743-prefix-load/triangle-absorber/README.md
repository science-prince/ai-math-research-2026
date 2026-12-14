# A six-site, fixed-mask triangle absorber for bounded-degree tree packing

This supplement proves **a finite packing gadget and a conditional extension**.
It does not formalize a large dense-host decomposition theorem, solve the
registered Erdős 743 variant, or certify any official submission. The earlier
linear prefix and graph supplements are unchanged. This is a different
construction, not a new asymptotic threshold for that prefix.

## The gadget

Use vertices 0 through 5. Reserve the same ten unordered edges for every input:

* triangle A = {0,1,2}: 01, 02, 12;
* R: 03, 04, 05, 13, 24, 34, 35.

For every tuple of trees T₂,T₃,T₄,T₅, delete one leaf edge each from
T₂,T₃,T₅. Keep the deleted leaf as an isolated vertex and put one of
the three parents at each point of A. Every other vertex of each marked
tree except that leaf lies outside A. Leave T₄ unmarked and uncut.

There are injections of all four vertex sets into these six sites whose
surviving edges lie in R without overlaps. Counting 0+1+3+3=7 edges
gives equality with R. To recover the trees, move each detached leaf
to the successor of its parent in the cycle 0→1→2→0. The new maps are
injective, and these three new edges fill the triangle once each.
For the triangle's residual parameters this gives degree 2, anchor load 1,
and three edges for three marked indices; in particular 14 ≤ 16 ≤ 18.

For a marked five-vertex star in this layout, three distinct spokes
survive at the central anchor, all ending outside A. Its two other
triangle neighbours force five distinct neighbours, hence at least six
sites and degree at least five in the reserved host. Our host attains both.
This sharpness is only for a complete three-anchor triangle with T₅
marked and its remaining non-parent vertices outside A. It does NOT
exclude a different absorber design or a construction with an empty A.

## Formal scope (Lean 4.33.1, Init)

* `Crown62`, `TinyShapes62`: recursive leaf extensions up to relabeling;
  explicit two-sided permutations handle every attachment at every
  representative through order five.
* `TinyKit62`, `TinyPattern62`, `Frame62`: six constructive tables for
  the two order-four and three order-five shapes. They give injectivity,
  the leaf and mark conditions, unique anchor preimages, R containment
  and inter-tree disjointness. They use kernel reduction, not external
  enumeration as a premise.
* `Connect62`: proves `Triangle62.bridge_frame` and `tree_frame`
  on ordinary adjacency relations, via the preceding graph supplement.
  Input is either positive order, symmetric adjacency, reachability
  and loss of endpoint connectivity when an edge is removed, or
  symmetric loopless connectivity and exactly k−1 unordered edges.
  No construction order or permutation is assumed of the caller.
* `Join62`: for **each n ≥ 6**, a checked `Frame` and `Tail` give
  `Pruned` on all orders 2 through n. The tail premise requires
  injections of T₆ through Tₙ, their ordered adjacency images pairwise
  disjoint, avoiding the triangle and the seven listed edges. The
  predicate `reserve` includes the diagonal on A, immaterial for
  loopless graphs. The pruning theorem yields a unique marked index
  at each anchor, no drawn edge in A, and pairwise disjoint images.
* `Restore62`: `Triangle62.fixed_tail` combines that tail premise with
  `BridgeTest` for orders 2 through 5 and symmetric loopless adjacency
  for orders 2 through n; the conclusion `Whole` packs **all** orders
  2 through n by injections with disjointness in both orientations.
  No degree hypothesis is needed in this implication. It does not
  assert that a suitable tail exists. The numerical edge counts and
  display of the residual parameters above are explanatory arithmetic;
  Lean proves the map and adjacency properties, not a Mathlib card API.
* `SixNeed62`: `Triangle62.star_need`: the preceding
  star obstruction on an arbitrary host with all three internal edges,
  producing a list of five distinct neighbours at the central anchor.
* `examples.py`: independent sanity check of all 1×3×16×125 = 6000
  labelled tuples by connectivity and edge count, verifying exact
  equality with R after pruning and with the ten edges after restoration.
  This program is not trusted by the Lean proof.

## Where the hard theorem remains

For a fixed degree bound and all sufficiently large n, a paper argument
for the required tail uses [Joos, Kim, Kühn and Osthus, *Optimal packings
of bounded degree trees*, Theorem 1.7](https://arxiv.org/pdf/1606.03953#page=3).
Take p=1, δ=1/10 and Δ=max(1,d). Deleting the ten-edge mask from Kₙ
leaves degree at least n−6 and common-neighbour count at least n−12
at every distinct pair, so for n≥12/ε these meet both quasirandomness
tests. The remaining edge count is exactly the sum of k−1 for k=6,…,n.
For n≥60, the integer orders from ⌈n/10⌉ through ⌊9n/10⌋ are all in
the tail and supply at least 0.8n−1 ≥ 0.6n medium-size trees; use
the other orders as the additional bounded-degree family in that theorem.
This paragraph is a citation and a specialization argument, NOT part
of the Lean replay. No novelty claim is made.

## Reproduce

Unpack this file into `triangle-absorber/` alongside
`../Erdos743-prefix-load.zip`,
`../linear-deficit/Erdos743-linear-deficit.zip`,
`../finite-graph/Erdos743-finite-graph.zip`.
Their SHA256 digests are pinned in the replay script. With Lean 4.33.1
and leanchecker on PATH, from the unpacked directory run:

```sh
sha256sum -c SHA256SUMS
python3 -I -B replay.py
```

Use `--base`, `--gain`, `--bridge` to override the paths to those ZIPs.
The script builds 28 source modules in a fresh temporary directory with
both implicit-declaration options off and warnings fatal, checks the
printed axiom lists, reruns all 28 modules through leanchecker, then
runs the untrusted example check. No network, Mathlib or compiled
project files are needed.

