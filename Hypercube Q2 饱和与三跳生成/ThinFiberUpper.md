# Thin-fiber completion and a sharper square-saturation upper bound

Research-stage supplement, 2026-12-31, dot + GPT-6.2 Sol (Max), Wider. We sharpen the preceding all-dimension upper bound 7 to **25/4** for strong square saturation. The special-subsequence bound 11/2 is unchanged. This is a paper construction, not an OMA proof of bounded doubling, not a proof of convergence, and not a Lean theorem in this archive.

Let S(d) = sat(Q_d,Q_2). As above, a strongly square-saturated cube subgraph is a square-free spanning subgraph whose every absent host edge has a three-edge detour around a square.

## 1. Relative saturation after arbitrary forbidden edges

Let R≥1, M=2^R, and F be any forbidden edge set in Q_R. Fix a square-saturated G⊆Q_R with m edges. There is a square-free subgraph T⊆Q_R\F which saturates every missing **allowed** edge and has

    |E(T)| ≤ m + 2m|F|/M.                                         (1)

In particular, a forbidden set of O(M) edges can be excluded without losing the O(M) strong-saturation scale, if saturation is tested only on allowed edges.

For the proof, choose a uniformly random cube automorphism from all translations composed with a cyclic rotation of the R coordinates. This family sends each fixed host edge uniformly to the R M/2 host edges: its direction is uniform under rotation, and conditional on the direction its unordered position is uniform under translation (exactly two translations for a specified undirected edge). Thus for some image G' of G the overlap I=|E(G')∩F| is at most 2m|F|/(RM).

Remove these I forbidden edges. As G' is square-free, a fixed removed edge lies in at most R−1 host squares; each of these squares can certify at most one originally missing allowed edge using that removed edge, because such a witness has exactly three edges of G'. Every lost originally missing allowed edge had at least one witness, so it can be counted against a deleted witness edge. The deleted edges themselves are forbidden, not new missing allowed edges. There are therefore at most (R−1)I initially unserved allowed edges. Greedily scan just those edges, adding one only if it does not complete a square. All previously witnessed edges stay witnessed; every scanned edge that is not added is witnessed at its scan time. The resulting graph is relative-saturated, at cost at most m+RI≤m+2m|F|/M. For R=1 the witness-loss product is zero: G is the one edge, and the relative construction is either that edge or empty. For R=0 take both graphs empty without invoking the averaging formula.

For the product below, use Johnson–Pinto, [*Saturated Subgraphs of the Hypercube*, arXiv:1406.1766v2](https://arxiv.org/pdf/1406.1766), Theorem 3 (statement printed p. 3; proof §4.2), to fix G with m≤10M in each R. Set F=E(G). Formula (1) gives an edge-disjoint second graph T with at most 210M edges that saturates every edge outside E(G)∪E(T) within Q_R, using only T. The pair is asymmetric; we do not require that T itself strongly saturate all of Q_R.

## 2. Asymmetric product: one remainder gate, thin fibers for the other factor

Use the previously proved two-coset factor gadget (`TwoCosetUpper.md`, §1) on Q_r and Q_s for r=p−1, s=q−1, where p≥q≥4 are powers of two and r+s≤d. Denote its two disjoint center types by C_A,D_A and C_B,D_B, with J_A=C_A∪D_A and J_B=C_B∪D_B. Each exterior vertex has a spoke to each center type; each center has an edge to some center of the other type; each missing factor edge at a center has a three-edge witness in its factor. All these statements include the smallest factor of dimension 3.

Write the full cube as Q_r×Q_s×Q_R with R=d−r−s, and call (x,y,z) doubly centered if x∈J_A and y∈J_B. Start with the base graph from the previous supplement (before its greedy completion) and *only* omit the B-center parity-gated edges in the R directions. All edges incident to doubly centered vertices are still absent. More explicitly, keep both factor-gadget edge systems, A-center parity gates in B and R directions, and B-center parity gates in A directions. The parity of a gate is measured on all fixed bits outside its own factor, omitting the changing bit, exactly as before. Omitting edges preserves square-freeness.

A **passive fiber** has fixed (x,y) with x∉J_A and y∈J_B; currently it has no R edges. At these fibers put the graph G if |x|+|y| is even, and T if it is odd. The only old Q_R fibers that have R edges are **active** fibers with x∈J_A and y∉J_B; doubly centered fibers are isolated and the all-exterior fibers have no R edges. An active and a passive base point differ in both A and B coordinates, hence cannot be adjacent in one main-block direction.

The decorated graph is still square-free. A square not using a new edge was already absent. If both varying directions are in R, it lies in a passive fiber and cannot occur in G or T. If one varying direction is in R and the other is a main-block direction, its two R sides are in neighboring base fibers: an adjacent active fiber is impossible, a passive neighbor has opposite base parity and thus no common R edge, and every other neighbor fiber has no R edge. This proves the claim without counting or discarding any cross square.

### Missing edges outside the doubly centered vertices

* For a missing edge in either main block, all the old factor/gate witnesses can still be chosen using only main directions. If the changing factor touches a center, the other factor is exterior, so use the single-factor witness. If a center is fixed in the other factor, use its opposite center type when the parity gate omits the edge. If both endpoints are exterior in both factors, move both along the same spoke in the unchanged factor to the type appropriate for that edge's gate. In the last two cases the two changed-factor values are exterior, so the witness vertices are not doubly centered. Thus omitting one family of R edges has no effect.
* For an R-edge with y∉J_B and x∉J_A, move along the spoke in A to the A-center type matching the unchanged parity of the fixed bits outside A. The parallel R-edge is present there, and y remains exterior, so no doubly centered vertex is used. If instead x∈J_A and y∉J_B, then a missing R-edge uses the same argument with a spoke to an A-center of the opposite type. The A gate keeps that edge at the other type.
* The remaining nonexceptional R-edges lie in passive fibers. In an even passive fiber G spans each absent R-edge locally. In an odd passive fiber, each absent R-edge outside E(G) has a local T witness by (1). For a missing edge belonging to E(G), choose a center neighbor y' of y of the other B type. The H_B edge yy' is present for every z at this x (x is exterior, so neither endpoint is doubly centered). Since yy' is a cube edge, the passive fiber (x,y') has even base parity. Use that same horizontal edge at both endpoints and the parallel R-edge of G in its even fiber. This is a true three-edge detour, not a concatenation of two detours.

Complete by scanning just the host edges incident to doubly centered vertices and adding a scanned edge only if it does not complete a square. No other missing edge needs to be scanned. All existing witnesses survive the edge additions. The final graph is strongly square-saturated.

## 3. Counts and thresholds

Set N=2^d. The two initial factor systems, the A-center gates, and the B-center gates contribute at most

    (4 − 4/p − 4/q) N + (3/4) [(d−r)/p + r/q] N.                (2)

Indeed the factor costs are (2−4/p)N and (2−4/q)N. Each A center retains half of the fixed-bit edge labels for each of d−r outside directions. Each B center retains half for each of r directions, not d−s directions. There is at least one nonchanging bit outside either center factor, so the parity half-count is exact. The two center counts are proportions 3/p and 3/q. Deleting the doubly centered incidences and counting any duplicate only reduce (2).

The passive fibers together contain (1−3/p)(3/q) N vertices; at most 210 edges per vertex of a Q_R fiber is a uniform bound for either choice G or T. The doubly centered set has 9N/(pq) vertices and produces at most 9dN/(pq) scanned host edges. The finite inequality is

    S(d)/N ≤ 4 − 4/p − 4/q + (3/4) [(d−r)/p + r/q]
                     + (630/q)(1−3/p) + 9d/(pq).                 (3)

For R=0 the thin correction may of course be set to zero. For d≥6 take the unique power of two P≥4 with 2P−2≤d<4P−2, and choose:
* p=q=P when d<3P−2. Then (d−r)/p+r/q=d/P≤3−3/P.
* p=2P, q=P when d≥3P−2. Then (d−r)/p+r/q=d/(2P)+1−1/(2P)≤3−2/P.

The main block lengths fit in both cases, and q=P tends to infinity with d. Both correction terms in (3) are O(1/P). This proves

    limsup_{d→∞} S(d)/2^d ≤ 25/4.

At d=2(P−1) there is no remainder; use the preceding exact formula from `TwoCosetUpper.md` (or omit the thin correction here) to retain liminf≤11/2. This construction removes a full asymptotic gate cost from the earlier all-dimension bound, using arbitrary forbidden-edge relative saturation rather than assuming that two sparse saturated cube graphs can be made perfectly edge-disjoint.

## 4. What a fixed-layer lift can and cannot do

Let G₀,G₁ be any two fixed square-saturated subgraphs of Q_d. Embed them as the horizontal layers of Q_{d+1}, and let X⊆V(Q_d) be the positions where vertical edges are added. Their union with these edges is square-saturated if and only if X is an independent dominating set of the intersection graph J=G₀∩G₁ on the full vertex set.

There is no horizontal square. A vertical square occurs exactly when a J-edge has both endpoints in X. A missing vertical edge at v has a three-edge detour if and only if some J-neighbor of v lies in X: either use the unique other varying dimension around its witness square, or note directly that the path must cross at that neighbor and use the same horizontal edge in both layers. All missing horizontal edges already have their old witnesses. This proves the stated equivalence, including isolated vertices of J, which necessarily belong to X. In particular the exact minimum number of vertical edges is the independent domination number of J. Every vertex of X has a closed J-neighborhood of size at most d+1, so this number is at least 2^d/(d+1).

If both horizontal layers are locked as optimal d-dimensional graphs and no horizontal edge may change, the additive defect above 2S(d) is therefore unbounded. This rejects a proof of uniform bounded doubling within that frozen-layer model only. It does not give a lower bound on the defect S(d+1)−2S(d) for arbitrary optimal graphs, where the horizontal layers need not be individually saturated or fixed.

The companion exact program independently certificates all squares and all missing edges in finite product examples via both an edge-direction detour routine and enumeration of squares, and audits the overlap mean, relative completion, dimension switches, and fixed-layer equivalence. None of these finite checks is used as an extrapolation. The official bounded-doubling target `opg-saturation-in-the-hypercube.R1.H2.R1.H2` remains open here; the stronger 25/4 upper bound, prior >3.258 lower bound, and the ordinary full limit 3 are logically separate statements.

Fresh exact preflight on official main `4ca53ada7e27598f1e6e8f37b59fa2769a379a42`: neither the exact leaf proof nor a further reduction file exists. The only matching open pull request #167680 changes a sibling H1 proof, not this H2. This supplement extends existing personal #484 only.
