# Royle six-colouring: small heavy blocks and unbounded optimal deficit

This supplements the [deficit-two result](README.md) for
[MO143656](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques)
and its [matching-pair step](https://lefttosolve.com/p/mo-143656.R3.H2).
The criterion applies at all deficits. The construction supplies connected
examples of exact optimal deficit 4t for every t ≥ 1. Neither result settles
the original problem.

## 1. An all-deficit sufficient criterion

Let M,N be any two disjoint matchings in a simple 4-regular tripartite triple
system. Keep the fibres of size at least three in the residual H minus
M ∪ N. Call these fibres *heavy*. Join two heavy fibres when they share a
triple; their connected components partition the kept triples into heavy
blocks.

**Criterion.** If every heavy block contains at most four triples, the
residual line graph is 4-choosable. The original line graph is then
six-colourable.

Every crossing adjacency is through a residual fibre of size at most two.
Each kept triple has at least one heavy coordinate and hence at most two
crossing neighbours. Pad the blocks to size four with isolated dummy
vertices and add a K4 on each block. This supergraph is 4-choosable by
[Heddon, Hexagon 2612.03958v1, Theorem 1.2](https://hexagonmath.org/2612.03958v1).
Heddon's proof and its stated Lean certification are credited to the
[original artifact](https://github.com/9mdlr975/strong-coloring-cycles-four/tree/d43e1b33f28367a59274956c1d177e376f8f95ba),
not re-claimed or locally recompiled. Restrict to the kept triples and
restore the others greedily: each belongs only to fibres of size at most
two, so has at most three neighbours in the entire residual line graph.
Two further colours reserved for M and N give an ordinary six-colouring,
not an assertion about six-element lists on the original graph.

This permits overlapping heavy triangles if their whole component has at
most four triples. The attached Lean bridge verifies the degree bound and
the last passage from four residual colours to six total; it does not import
Heddon's Lean 4.34.1 artifact.

## 2. What can a residual five-clique look like at deficit three?

Choose M,N with primary maximum total size and secondary minimum number
Z of double omissions. Write d for their total deficit. At d = 3 the swap
lemma prohibits a residual triple containing two double omissions, since
positive codegree of two double omissions forces both deficits to be at
least two. Among the earlier five-clique types (2,4,4), (3,3,4), (3,4,4),
only the middle one can occur. Its degree-four centre is a double omission
and shares two triples with each other centre. Both others are single
omissions. Call N the matching with deficit one. For a double omission in
part A and an M-only omission in another part B, the swap bound on the
codegree is (δ_N − Z_A) + (δ_N − Z_B) ≤ 1. Thus both degree-three centres
are N-only omissions, the unique omissions of N in their respective parts.
The degree-four centre is then the only double omission: K5 requires Z = 1.
The [next stage](DEFICIT_THREE_CLIQUE_FREE.md) shows that a secondary optimum
can always be selected without this clique.

For d = 3, Z = 3, there is one double omission in each part and at most one
single omission per part. The same swap bound is zero for a double centre
and an M-only centre in another part. Thus all three size-four fibres are
isolated heavy blocks. The remaining heavy blocks come from at most three
size-three fibres, with no residual triple belonging to all three (it
would enlarge M). Section 1 covers, for example, no overlaps, or exactly
one intersecting pair with at least two common triples. It does not handle
all patterns at deficit three.

## 3. Connected instances at every optimal deficit divisible by four

For b = 0,1,2,3, use the labels 4b + {0,1,2,3} in each of the three
parts. In each block take the [sixteen-triple seed](README.md#5-concrete-selection-example-and-reproduction):
the nine cyclic triples on {1,2,3}, the additional (3,3,3), and each
triple with two zeros and one nonzero label 1 or 2. A coordinate-i
switch exchanges the entry at position i between two triples (positions
start at zero). Make these three switches in order:

| First triple | Second triple | Position |
|---|---|---:|
| (15,13,15) | (1,3,3) | 1 |
| (6,5,6) | (11,11,11) | 1 |
| (2,2,3) | (6,11,6) | 2 |

Each switch preserves all label degrees and yields new, distinct triples.
The result F is connected, with 16 labels in each part, degree four at all
labels, and 64 triples. The fixture supplies a six-colouring and two
disjoint matchings of size 14. The heavy-block sizes are 3,3,4,4,4,4,4.

Two neutral connectors, (1,2,2) and (9,9,9), lie in neither matching,
meet only size-two residual fibres, and have the same colour. Even after
deleting both connectors, F stays connected. Take t copies with disjoint
label ranges. For successive copies, switch the third coordinates of
the second connector in the earlier copy and the first connector in
the later copy. These switches use disjoint pairs and yield a simple,
4-regular, connected triple system. The stored matchings, heavy blocks
and other colouring constraints are unchanged. Give the new triples
their common connector colour.

**Exact matching cap.** Assign each new triple to its source block by
its unchanged first coordinate. The local *relaxed* list substitutes
distinct new labels 16 and 17 for the third coordinates of the two
connectors in F. A matching assigned to one block remains a matching
in this relaxed list: it satisfies the original first/second inequalities
and the replacements cannot create a repeated third coordinate. This
covers a connector left untouched at a chain end as well. The two
independent exact checks below show that the relaxed list has no matching
of size 15, by selecting one legal second/third pair in each of fifteen
different rows. Thus every global matching has size at most 14t. The
two stored disjoint matchings attain 14t each, so the minimum total
deficit is exactly 2(16t − 14t) = 4t.

An additional elementary check uses the four marked triples of labels
0,4,8,12 within each block. Every system triple meets any one of these
marked triples in zero or two positions. This implies at least four
missed marked labels per block, but gives a weaker cap than the exact
relaxed-list check.

## 4. Reproduction and scope

- `deficit4_fixture.json` gives the three switches, connectors, matchings
  and one full colouring in lexicographic triple order.
- `verify_deficit4_chain.py` rules out the literal fifteen-row plan by
  fixed-row DFS in either order (5,085 and 5,046 visits), with a positive
  fourteen-row control. Chains through 25 blocks are checked.
- `verify_deficit4_chain.js` branches on the omitted row, then applies a
  smallest-domain and Hall-union test. It gives an independent complete
  check in 1,624 nodes and tests through 34 blocks (2,176 triples).
- `DeficitFourBlock.lean` proves finite-search completeness and rejects
  the checked input with `decide +kernel`. The Boolean receipt is
  axiom-free; the proposition uses only `propext` and `Quot.sound`.
  The arbitrary chain construction and bound above remain a paper proof.

These are personal research stages. No original stock checker or official
PR is claimed. The full Royle conjecture and exact official R3.H2 remain open
in this work.
