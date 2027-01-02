# Royle six-colouring: heavy blocks of size four and unbounded optimal deficit

This is a 2027-01-02 research supplement to the [deficit-two result](README.md) for [MO143656](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques) and its [LeftToSolve matching-pair step](https://lefttosolve.com/p/mo-143656.R3.H2). We do not solve that step for arbitrary inputs. The sufficient criterion below applies at **all deficits**, and the independent construction at the end gives connected examples of **exact optimal deficit 4t** for every positive integer t. The construction has a literal six-colouring and does not depend on the external strong-colouring result.

## 1. An all-deficit sufficient criterion

Let `M, N` be any disjoint matchings (they need not be optimal) in a simple 4-regular tripartite triple system. Let `R` be the triples left after deleting them. A fibre is the set of triples through one label in its part. Call a residual fibre *heavy* when it has size at least three. Keep the union of all heavy fibres. Join two heavy fibres when they share a triple; the connected components of this intersection graph determine a partition of the kept triples into **heavy blocks**.

**Criterion.** If every heavy block contains at most four triples, the residual line graph is 4-choosable. In particular the original line graph has a six-colouring.

**Proof.** Every adjacency across blocks occurs through a fibre of size at most two. A kept triple has at least one heavy coordinate and therefore at most two other coordinates. Each can account for at most one crossing neighbour. Thus the graph consisting only of the edges across blocks has maximum degree at most two. Pad each block with dummy vertices to size four, add no crossing edges to dummy vertices, and add a 4-clique on each padded block. The result contains the residual line graph on the kept triples as a subgraph. By [Heddon, Hexagon 2612.03958v1, Theorem 1.2](https://hexagonmath.org/2612.03958v1), the union is 4-choosable. Heddon's proof and its stated Lean certification are credited to the [original artifact](https://github.com/9mdlr975/strong-coloring-cycles-four/tree/d43e1b33f28367a59274956c1d177e376f8f95ba); neither is re-claimed or locally recompiled here. Restrict to the original kept triples. Each removed residual triple belongs to three fibres of size at most two, so it has at most three neighbours in the entire residual graph and can be restored greedily from its own four-element list. Reserve colours 4 and 5 for `M, N` to get the ordinary six-colouring. This last conclusion is not a six-list-colouring claim. ∎

This works, for example, when every residual triple lies in at most one heavy fibre, but also permits overlapping heavy triangles if their whole component has at most four triples. The Lean bridge verifies the degree calculation and the final passage from four residual colours to six total colours; it does not import Heddon's Lean 4.34.1 artifact.

## 2. What can a residual five-clique look like at deficit three?

Choose `M, N` by the primary maximum-total and secondary minimum-double-omission criterion of the previous note. Write `d = δ_M + δ_N`, where a matching deficit is the number of uncovered labels in one part. Say that a label is a *single* or *double omission* by how many of the matchings miss it; let `Z` count double omissions across the three parts.

At `d = 3`, the swap lemma in the previous note prohibits a residual triple containing two double omissions: codegree at least one would force both deficits to be at least two. Consequently, among the previous five-clique types ((2,4,4),(3,3,4),(3,4,4)), only ((3,3,4)) can occur. Its degree-four centre is a double omission and shares two triples with each of its two other centres. Both others are single omissions. Let `N` be the matching with deficit one, and `M` the matching with deficit two; these are the only positive deficits summing to three. For a double omission in part `A` and an `M`-only omission in part `B`, the swap lemma bounds their codegree by

`(δ_N − Z_A) + (δ_N − Z_B) ≤ 1`,

since `Z_A = 1`. So both degree-three centres are **`N`-only omissions**, the unique omissions of `N` in their respective parts. The double centre is therefore the only double omission: **a residual 5-clique at deficit 3 requires Z = 1**.

For `d = 3, Z = 3`, there is one double omission in each part and at most one remaining single omission in each part. The codegree bound just displayed is zero for any double centre and an `M`-only centre in another part. All three size-four fibres are therefore isolated heavy blocks. The remaining heavy blocks come from at most three size-three fibres (one in each part), and no residual triple belongs to all three: it would enlarge `M`. In this regime the criterion in §1 covers the cases with no pair intersection, or with exactly one intersecting pair whose intersection has at least two triples. No general claim is made about the other overlap patterns or all `d = 3` inputs.

## 3. Connected instances at every optimal deficit divisible by four

For each `b = 0, 1, 2, 3`, start with labels `4b + {0, 1, 2, 3}` separately in each of the three parts. In each block of four labels, use the old sixteen-triple seed of [§5](README.md#5-concrete-selection-example-and-reproduction): the nine cyclic triples on ({1,2,3}), the additional ((3,3,3)), and each triple with two zeros and one nonzero label 1 or 2. An *i-switch* replaces two triples by swapping their coordinates in position `i`, using positions (0,1,2). Make the following three switches in order:

| First triple | Second triple | Position |
|---|---|---:|
| (15, 13, 15) | (1, 3, 3) | 1 |
| (6, 5, 6) | (11, 11, 11) | 1 |
| (2, 2, 3) | (6, 11, 6) | 2 |

Each switch preserves all label degrees and yields new, distinct triples. The result `F` has 16 labels in each part, four occurrences of each label, 64 triples, and a connected incidence structure. The fixture records a six-colouring and two disjoint matchings of size 14; the seven heavy blocks have sizes (3,3,4,4,4,4,4).

Two neutral connectors, `ℓ = (1, 2, 2)` and `r = (9, 9, 9)`, are in neither matching, meet only size-two residual fibres, and have the same colour in the literal colouring. Even after deleting both connectors, the block is connected. Take `t` copies with all labels shifted by disjoint multiples of 16. For each consecutive pair, make a third-coordinate switch between `r` of the earlier block and `ℓ` of the later block. These are on disjoint pairs of connector triples. The result is simple, 4-regular, and connected. Non-neutral fibres and their heavy blocks do not change: switches use only low residual labels and preserve their occurrence counts. The old matching edges are all retained. The two switched triples receive the common connector colour, which preserves the count of incidents of each colour at every involved label.

**Exact matching upper bound.** Assign each new triple to its source block through its unchanged first coordinate (its second coordinate lies in the same block). Replace the third coordinate of `ℓ` and `r` in that block by two distinct fresh slots, 16 and 17. Any matching assigned to that block remains a matching in the relaxed local list. Non-connector coordinates retain all their inequalities, and the fresh slots cannot create a repeated coordinate. This also handles a connector left unchanged at a chain end. The relaxed list has **no matching of size 15**: the exact check searches for one legal pair of second and third labels in each of fifteen distinct rows with no repeat, allowing exactly one omitted row. A matching using all sixteen rows would have a fifteen-row submatching. Thus every matching in the whole chain has size at most `14t`. The two stored matchings both have size `14t`, and the minimum total deficit is **2(16t − 14t) = 4t**.

For an elementary check on the intent of this construction, the four marked triples of labels in each 64-edge block use (0,4,8,12) in the three parts. Each original or new edge meets any such marked triple in zero or two labels, never one or three. This forces at least four total missed marked labels per block, but by itself gives a weaker bound on a chain. The relaxed-list check, not just parity or an optimizer status, gives the exact optimum.

## 4. Reproduction and scope

- `deficit4_fixture.json` gives the three switches, the connectors, both matchings, and a colouring in lexicographic triple order. The two programs reconstruct the edge list independently.
- `verify_deficit4_chain.py` checks the local negative instance by fixed-row DFS in both orders (5,085 and 5,046 visits) and the positive 14-row control. It builds chains through 25 blocks and checks connectivity, exact degrees, every colour at every label, each reserved matching, the heavy blocks and external degree.
- `verify_deficit4_chain.js` chooses the omitted row first, then uses minimum live domain and a Hall-union test. It independently closes the local instance in 1,624 nodes and checks chains through 34 blocks (2,176 triples).
- `DeficitFourBlock.lean` proves completeness of the finite search and rejects the actual relaxed row list with `decide +kernel`. The Boolean receipt uses no axioms; the `Plan` impossibility uses only `propext` and `Quot.sound`. The wrapper converting a chain matching to a local plan and the all-order chain proof are mathematical arguments above, not claimed as fully formalized.
- This is a personal research archive. No original stock checker or official PR is claimed; the full Royle conjecture and the exact official `R3.H2` remain unresolved here.
