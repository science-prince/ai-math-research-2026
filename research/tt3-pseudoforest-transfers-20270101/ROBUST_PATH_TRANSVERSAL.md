# The directed two-path characterization of a robust leave

This supplement gives a graph-theoretic replacement for the root-sign lookup table used in the [order-twelve packing search](STRONG_NINE_ROUTE.md). It does not close any untested core range. The underlying oriented leave may be any finite simple graph of maximum undirected degree two, including paths, cycles and isolated vertices.

## The characterization

For an oriented graph L, add a potential root z with arbitrary directions towards its vertices. Put a bit 1 at a vertex when z dominates it, and 0 otherwise. The usable graph G_b consists of old edges whose endpoints together with z make a transitive triangle, viewed as undirected. An arc u → v is deleted from G_b exactly when its endpoint bits are 1, 0. Let h₂(L) be the least number of vertices meeting every directed two-edge path in L. Let ν(G) and τ(G) denote the maximum matching and minimum vertex cover sizes of an undirected graph.

**General cover identity.** For any finite oriented graph L,
`min_b τ(G_b) = h₂(L)`.

If a vertex cover C misses a directed path u → v → w, both arcs of the path would have to be deleted. That requires the bit at v to be both 0 and 1. Conversely, suppose C meets every such path. In the digraph left after deleting C, no vertex has both an incoming arc and an outgoing arc. Mark its sources 1, its sinks 0 and isolated vertices arbitrarily; choose any bits in C. All old arcs avoiding C are then deleted from the usable graph, so C is a vertex cover of this G_b. The formal Lean Init bridge proves the underlying setwise existence equivalence before taking finite minima.

**Matching identity when the undirected degree is at most two.**
`min_b ν(G_b) = h₂(L)`.

For any bits b, the only possible nonbipartite components of G_b are intact odd cycles of L. On each such intact cycle, change the bits to forbid one specified edge. This only removes edges from a component that previously retained them all. The resulting G_b' is bipartite, is a subgraph of G_b, and uses valid root bits. Hence ν(G_b) ≥ ν(G_b') = τ(G_b') ≥ h₂(L), by the bipartite matching/cover theorem. The general cover identity supplies a choice with τ(G_b) = h₂(L), which implies the reverse inequality for the minimum matching. This proves the identity. No matching-cover equality is claimed for arbitrary oriented graphs.

A matching of k usable old edges gives k disjoint root spokes and hence k additional arc-disjoint transitive triangles. Thus a degree-two leave is robust for k **exactly** when every set of fewer than k vertices misses some directed two-edge path. For the production leaves, robust for three is just a two-vertex-cover test on closed neighbourhoods of the vertices with an incoming and an outgoing arc.

## Examples

For a consistently directed cycle of length m, the path-hitting problem is the usual domination problem of a cycle: h₂ = ceil(m/3). It follows that any leave which is a vertex-disjoint union of consistently directed cycles of lengths m₁,…,mₛ can take an arbitrary single root through at least the sum of ceil(mᵢ/3) triangles.

For a 10-cycle, exactly the two consistent orientations guarantee four. Indeed if there is a vertex that is not a directed junction, the other nine vertices can be grouped into three consecutive triples and covered by their three middle vertices, meeting every directed path. The two consistent orientations have h₂ = 4.

Three useful small table checks can also be obtained without program enumeration:

- An oriented 3-cycle as an **underlying** graph always has h₂ = 1 (whether its orientation is cyclic or transitive). Thus a leave shaped 3+3+4 is robust for three unless its 4-cycle alternates sources and sinks, giving 8²·14 = 896 successful orientations.
- In a 5-cycle, a possible junction set has odd cardinality and determines two orientations. Of the three-element masks five fit in a single closed neighbourhood and five do not. Hence 20 orientations of one 5-cycle give h₂ = 1, and 12 give h₂ = 2. Shape 5+5 has 1,024 − 20² = 624 successful orientations for three.
- In a 6-cycle the possible even junction masks give 2, 24, 38 orientations of h₂ values 0, 1, 2. For two junctions the only misses for a single cover vertex are the three opposite pairs, and four or six junctions cannot fit into a single closed neighbourhood. A 4-cycle contributes counts 2, 12, 2 at h₂ = 0, 1, 2. Convolving gives 580 orientations of shape 4+6 robust for three.

## Audits

The new standalone `audit_path_transversal.js` computes the minimum hitting size from the directed two-edge paths, and independently computes the matching size of every possible usable edge subset by a deletion recurrence. The minima over root signs agree with the characterization in all 7,208,960 tested root-sign cases across 7,296 orientations, including every orientation of all five production shapes and additional path/cycle cases. The script also verifies the criterion bit-for-bit against the literal archived production table for its 5,120 orientations.

| Cycle shape | Orientations robust for three |
|---|---:|
| 10 | 582 |
| 3+7 | 800 |
| 4+6 | 580 |
| 5+5 | 624 |
| 3+3+4 | 896 |

`RobustPathCore.lean` verifies the general equivalence between a directed two-path hitting set and the existence of a root marking whose usable graph it covers. It does not formalize the bipartite matching-cover theorem, the all-orders matching identity, the full packing search, or any official target. See `path-transversal.actual.log` and `RobustPathCore.actual.log`.
