# Extension: pseudoforests and cyclic parity dependencies

This supplements the simultaneous Walecki construction in Paper.md. A pseudoforest is a simple graph whose components are trees or have exactly one cycle. A bare cycle means a component that is itself a cycle, without any attached tree edges.

## Corollary

Let F be a pseudoforest on n=2m≥4 vertices, with no bare-cycle component. Suppose F has a tree component containing an even-degree vertex (an isolated vertex counts), or a unicyclic component of odd order. Then the edges of K_n−F partition into at most m simple paths. In particular the missing graph may contain several cycles, and K_n−F need not have a universal vertex. This is another proper subfamily of the target, not a full H3 proof.

### Placement lemma, allowing cyclic dependencies

Take any simultaneous shortcut candidate as in the main note except that a cyclic labeling has not yet been chosen. Its auxiliary graph L (the union of singleton edges and bypass edges) is assumed to be a disjoint union of paths, each containing at most one bypass. Each bypass in an L-path C has a centre in one L-path B, which may be C itself. If L has at least two odd-order paths and even total order, then a cyclic labeling that makes all prescribed bypasses valid exists. There is no assumption on the centre-dependency relation.

For each L-path C choose a reference direction, with vertices indexed 0 through ell(C)−1. Use start parity s_C and reversal bit r_C. Arithmetic in the next statements is modulo two. Let o_C denote ell(C) mod two. To a vertex at reference index j, C assigns physical parity

    s_C + j + (1−o_C) r_C.

The right endpoint of a bypass whose right index is k in the reference direction has parity

    s_C + k + o_C r_C.

For example, reversal sends the former left endpoint k−1 to the new right index ell(C)−k, which differs from k by ell(C) modulo two.

Prescribe alternating start parities to the odd paths in an arbitrary list. Their absolute vertex parities do not depend on reversal. Temporarily drop all constraints on bypass right endpoints in odd paths; each can be met later by the reversal of that one path. Any remaining dependency cycle consists entirely of even paths, because dropped targets cannot lie on a directed cycle (an arrow goes from the centre's path into the bypass path). Each path has indegree at most one; consequently distinct cycles are disjoint and a vertex in a cycle has exactly one successor on that cycle. Set the start parities of the even paths in each cycle arbitrarily, for instance zero. The reversal of each source path on the cycle adjusts the parity of the centre of its successor and affects no own right-endpoint parity. Thus it can satisfy the successor equation, including a self-loop. All these reversals are independent.

For the other even paths, process from an already resolved centre path or from a path with no bypass. Pick the start parity from the one incoming equation, then choose a reversal arbitrarily. Every path is covered: after deleting the resolved cycles, the yet unresolved dependencies are acyclic. Finally reverse the odd paths as their own bypass equations require, without changing any centre parities. Arrange even-start-zero paths, then the first odd path, then even-start-one paths, then the remaining odd paths in their fixed order. This realizes all prescribed parities and makes every L edge an adjacency. The argument also gives a useful per-candidate criterion with zero odd paths: all starts are necessarily the same, and for each centre path B the required bit k−j (right index in the child minus reference centre index in B) must agree over all its outgoing constraints; if it agrees, choose its reversal to that bit. This latter check is for a fixed candidate, not a classification of path decompositions.

### Producing the strings

Orient each tree from a root. In a unicyclic component orient the cycle cyclically and all attached trees outward. Each vertex has indegree at most one. At each vertex pair its outgoing edges into forks, except for one outgoing singleton when its outdegree is odd. In each unicyclic component choose a cycle vertex with an off-cycle child, and pair its outgoing cycle edge with one off-cycle edge, so the singleton graph cannot contain that original directed cycle. This pairing is always possible: there are at least two children; after reserving the pair, remove one singleton if the remaining number is odd.

A shortcut cannot lie in F. For tree vertices, an edge between two children forms a cycle where none exists. In a unicyclic component, its endpoints cannot both be on the unique cycle because no vertex has two cycle children; if those children were adjacent, that would create a different cycle. Distinct shortcuts have disjoint endpoint sets: a vertex can be a paired child of at most one parent. The directed singleton edges form disjoint chains (indegree and outdegree at most one, with each original cycle broken). A shortcut joins two chain starts, since each endpoint's incoming F edge was a fork leg, not a singleton. Hence L is a disjoint union of paths with at most one shortcut per path.

If an even-degree vertex is available in a tree component, root at it in that component. It gives an isolated, odd-order L-path. An odd-order unicyclic component also contains at least one odd-order L-path simply by partitioning its vertices. In both cases even total order forces at least two odd-order paths. Apply the placement lemma and then the simultaneous shortcut lemma.

Example at n=8 with no isolate in F: take a triangle on {0,1,2}, attach pendant 3 at 2, and on {4,5,6,7} take a four-vertex path. This is not one of the forest deletions in the first note. The construction covers its complete-graph complement.

## Local corroboration

The supplemental script builds these orientations, expressly detects parity-dependency cycles, and checks a partition by modular edge sums and the connectivity and degrees of each resulting color class. The finite run includes every labelled graph of n=4 and n=6 whose components meet the pseudoforest/no-bare-cycle prerequisites, plus seeded larger samples and the specified eight-vertex example. Extra successful outputs beyond the corollary's simple sufficient condition are only constructive examples; this is not a proof for all such inputs. No official or Lean submission.

