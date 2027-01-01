# Deleting forests from an even complete graph by simultaneous Walecki forks

**Personal research note only.** This is an explicit path partition for a class of dense graphs, not a solution of Erdős 583, Gallai's full conjecture, or the full official leaf. No Lean or official checker was run.

## Theorem

Let F be a forest on n=2m≥4 vertices and let G=K_n−E(F). Then E(G) partitions into at most m nonempty simple paths in either case:

1. F has an even-degree vertex (degree zero is allowed).
2. All vertices of F have odd degree, and each branch vertex v has at most (d_F(v)+1)/2 branch neighbours. Here branch means degree at least three in F.

The first case covers arbitrary near-complete graphs with an acyclic complement and a universal vertex, and also many complements with no isolated vertex. The second includes all star forests, and the condition is exact for the simultaneous shortcut certificate used here, not for existence of a path decomposition.

## Simultaneous shortcut lemma

Write the labels on the oriented cyclic order 0,1,…,2m−1. Use the standard Walecki partition of K_2m into the m rows

    i, i−1, i+1, i−2, i+2, …, i−(m−1), i+(m−1), i−m,  0≤i<m.

All labels are modulo 2m. Its row i contains all unordered pairs of distinct vertices whose label sum is 2i−1 or 2i; the alternating display accounts for the m pairs with the odd sum and the m−1 with the even sum. Each cyclic adjacency (a,a+1) is the terminal edge of precisely one row: it is the edge leaving its endpoint a+1 when that row is viewed from that endpoint.

Partition the deleted edges F into singleton edges E0 and edge-disjoint two-edge forks a–v–b. Require:

* each singleton and each fork shortcut ab is a cyclic adjacency;
* shortcuts are distinct and belong to G, i.e. are not in F;
* if b is the cyclic successor of a, then v has the same parity as b.

Indeed, v+a and v+b are consecutive sums whose second one is even (including the wraparound convention). Thus the two fork edges meet at v in the same Walecki row, consecutive because that row is a simple path. The shortcut is contained as a terminal edge in a different row, since a simple path cannot contain the two fork edges and their shortcut.

First trim all singleton edges and shortcuts from the ends of their source rows. No trimmed edge is a leg of any fork. Then suppress the centre of each fork in its own row, inserting the previously trimmed shortcut. Fork centres in the same row cannot be adjacent: their common edge would be a repeated leg. Hence simultaneous suppression is well defined even when two forks share a surviving leaf. The vertices in each amended row are a subsequence of the original row, so it stays simple. Every surviving edge was either never moved or is one of the distinct shortcuts reinserted once. No missing edge remains. Empty rows can be discarded.

## Rooting and the auxiliary paths

Root the forest componentwise. At each vertex, take one outgoing edge as a singleton when it has an odd number of children; pair all other children and make that vertex the fork centre for each pair. The auxiliary graph L consists of singleton edges and shortcuts between siblings. These shortcuts are distinct and outside F, by acyclicity of F and uniqueness of each child's parent.

Every vertex has at most one outgoing singleton. Its other possible incident edge in L is either an incoming singleton or a sibling shortcut (not both), according to how its parent treated it. It follows that the components of L are disjoint paths, which may be one-vertex paths. Each such path is either a descending singleton chain, or a sibling shortcut with one descending singleton chain on each side. In particular at most one shortcut occurs in any path; when it occurs, the L-path containing the centre of that fork has strictly smaller minimum forest depth than the L-path containing the shortcut.

### Case 1: set the cyclic parities using two odd strings

Root at least one component at an even-degree vertex of F. It is isolated in L: all of its children pair and it has no parent. Since the total number of vertices is even, there are an even, positive number of odd-order L paths, and therefore at least two.

Fix an arbitrary reference direction for each L path. Put the odd-order L paths in an arbitrary list and prescribe their initial positions to alternate in parity 0,1,0,1,… in that list. Reversing an odd-order path preserves the position parity of every vertex in it (its last index is even). If it contains a shortcut, however, reversal changes which endpoint of the shortcut is on its right, and thus toggles the parity of that right endpoint. It follows that all vertex parities in odd-order paths can be prescribed now, and their one shortcut constraints can be satisfied by orientation at the end without changing any of those prescribed vertex parities.

Process the even-order paths in increasing order of their minimum forest depth, keeping their reference directions. A path without a shortcut can start with either parity. For a path with a shortcut, its centre's vertex parity is already known: it was prescribed from an odd-order string or determined in an earlier (shallower) even-order string. Choose the starting parity of this even string so its right shortcut endpoint has the target parity. This determines all its vertex parities. At the end orient each odd-order path to satisfy its own shortcut, if present.

The resulting strings can all be laid out on one cyclic order. Concatenate the even strings assigned starting parity 0, then the first odd string, then the even strings assigned starting parity 1, then the other odd strings in their fixed order. An even string preserves the next start parity, an odd string changes it. Every assigned parity is realized, and every L edge is an adjacency. The simultaneous shortcut lemma now applies.

### Case 2: all degrees odd

For every tree component with at least three vertices, its branch-vertex induced graph is a tree, since the unique path between two branch vertices cannot have a leaf inside it. Root at a leaf of this branch tree (a singleton branch tree is also allowed). At every nonroot branch vertex v, its parent is a branch vertex, and the number of branch children is d_B(v)−1. By the hypothesis, this is no more than the number d_F(v)−d_B(v) of leaf children. Pair each branch child with a different leaf child. Pair the remaining leaf children arbitrarily. At a root v there are at most one branch child and at least two leaf children, so first reserve an unmatched leaf child for a singleton, then pair its branch child, if any, with a different leaf child and pair the remaining leaves. For a two-vertex component just use its edge as a singleton.

Now every auxiliary edge contains at least one leaf; L is a perfect matching (at every vertex the degree in L is d_F(v) minus twice the number of forks centred there, so is one). List the matching edges consecutively in arbitrary order, positioning a branch vertex, when present, second in its pair. All fork centres have odd labels and the right endpoints of all auxiliary edges also have odd labels. Apply the shortcut lemma.

### Why the all-odd condition is exact for this certificate

Consider any proposed certificate of the stated kind, not necessarily constructed by rooting F. When all d_F(v) are odd, d_L(v)=d_F(v)−2 times the number of forks centred at v is odd and at most two, hence equals one. The cyclic adjacency perfect matching can only be one of the two alternating matchings. Thus all its right endpoints have one common parity, and all branch vertices must be fork centres of that parity. In particular no L edge can connect two branch vertices.

Every original branch–branch edge must be a fork leg. At v at most one such edge is a leg of a fork centred at its other endpoint, since each such incidence accounts for one incident L edge at v. Of the d_B(v) branch–branch edges at v, at least d_B(v)−1 are therefore legs of forks centred at v. They must have different leaf partners, since otherwise a shortcut joins two branch vertices or repeats a leg. This forces d_B(v)−1≤d_F(v)−d_B(v), the claimed condition.

For the ten-vertex missing tree
    01 02 03 14 15 26 27 38 39
the central branch vertex 0 violates the condition. This is not a Gallai counterexample: a directly checked five-path partition of its complement is

    0 9 8 7 6 5 3 1 2
    7 4 3 2 5 0 8 1
    0 4 6 1 7 5 9 2
    1 9 7 3 6 8 4 5
    5 8 2 4 9 6 0 7

Adding two isolates to the deleted tree puts the resulting twelve-vertex case under Case 1 instead.

## Relation to the official statement and prior work

* [Original Erdős 583](https://www.erdosproblems.com/583).
* [Official reduction containing H3](https://github.com/lefttosolve2/open-math-agents/blob/ac2780953a50922fb75a56da586fc4e44b0aa99c/reductions/Erdos583.erdos_583.R3.H2.R1.lean) and [merged parity split of H3](https://github.com/lefttosolve2/open-math-agents/blob/ac2780953a50922fb75a56da586fc4e44b0aa99c/reductions/Erdos583.erdos_583.R3.H2.R1.H3.R1.lean). The Lean H3 condition says some missing edge is not a cyclic adjacency in every cyclic order (not that G has no Hamilton cycle). A forest F with a vertex of degree at least three therefore meets that condition. For n≥8, K_n−F has maximum degree at least three by edge count. It is connected unless F is the spanning star: any disconnection with both sides at least two induces a K_2,2 in F. Thus the theorem covers a subfamily genuinely inside H3, rather than only the easy “missing edges all consecutive” case. Exact proof file absent at snapshot ac2780953a50922fb75a56da586fc4e44b0aa99c. Open [official case split #260507](https://github.com/lefttosolve2/open-math-agents/pull/260507) is a Walecki maximal-run reduction, not an exact H3 proof or this simultaneous forest result.
* The directly relevant prior is *Gallai's Conjecture for Complete and “Nearly Complete” Graphs*, [arXiv:2210.16406](https://arxiv.org/abs/2210.16406), especially §3.1–3.2. It already gives the Walecki fork/base switch for a single deleted star and proves specific tadpole deletions. The new component of this note is the many-centre simultaneous condition and the two-odd-string parity placement for forests. No claim is made to re-prove those special cases first, or to have an exhaustive literature priority determination.
* The even-degree-induced subgraph theorem of [Fan 2005](https://www.sciencedirect.com/science/article/pii/S0095895604000875) imposes conditions on a subgraph of G, not on its complement F.
* All checked variants remain separate from the full H3 statement. The identified necessary parity condition only concerns the specified shortcut construction; other path partitions can and do exist outside it.

