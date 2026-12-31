# Square-saturated cubes using a two-coset gadget

Research-stage supplement to SpannerAndSquareFree.md, 2026-12-31, dot + GPT-6.2 Sol (Max), Wider. The construction improves the constants of the Johnson–Pinto method as made explicit below. It does not prove convergence of the strong square-saturation ratio or the official bounded doubling recurrence.

## Bounds

We give explicit square-free 3-spanners, and hence strongly Q₂-saturated graphs, with

    limsup_{d→∞} sat(Q_d,Q₂)/2^d ≤ 7,
    liminf_{d→∞} sat(Q_d,Q₂)/2^d ≤ 11/2.

The second bound holds along d=2(2^t−1). The first uses unequal Hamming lengths paired with a remainder block; these bounds use the **strong**, square-free model. Johnson and Pinto, [*Saturated Subgraphs of the Hypercube*, arXiv:1406.1766v2](https://arxiv.org/pdf/1406.1766), Section 4 Theorem 3 and Remark 6, gave the earlier cited constants 10 and 6 along the same balanced subsequence. We reuse their parity-gated construction idea but replace the three extra cosets by two, check the missing hub edges explicitly, and vary the two factor lengths independently. Literature search for later strong-square upper constants found these primary reference bounds; no exhaustive priority assertion is made.

## 1. The factor gadget

Take r=2^t−1 with t≥2. Index its coordinate directions by the nonzero vectors of F₂^t. The syndrome of a cube vertex is the xor of its present coordinate labels, and changing coordinate i adds exactly its label. Every ordered pair of different syndromes is thus connected by one direction, giving a perfect matching between the corresponding cosets; no host edge has endpoints of the same syndrome. Every coset has 2^r/(r+1) vertices.

Choose two distinct nonzero labels a,b, and a linear form ℓ with ℓ(a)=ℓ(b)=1 (they are linearly independent over F₂). Write C for the syndrome-zero coset, D for the union of the a- and b-cosets, and J=C∪D. In a factor spanning graph H keep:
* every edge at syndrome 0;
* for each vertex of syndrome x outside {0,a,b}, its unique edge to a syndrome d(x) defined by d(x)=a if ℓ(x)=0, and d(x)=b if ℓ(x)=1.

All edges are incident with J. The sets C,D are individually independent in H. C dominates all vertices, and D dominates as well: an exterior vertex has its unique designated D neighbor, while a vertex of C has both D neighbors. There is no double counting between the displayed types, and locality of the second type makes each such edge counted once. Therefore

    |E(H)| = [r/(r+1) + 1−3/(r+1)]2^r = [2−4/(r+1)]2^r.        (1)

### No square in H

A host square has four distinct syndromes with xor zero, since its two directions have distinct nonzero labels. If all four sides were in H, J being a vertex cover would give two opposite vertices in J. They cannot both have syndrome zero. If they are both in D, at least one intermediate vertex is outside J (there is only one possible other center syndrome, 0), and that exterior vertex cannot be adjacent to two D vertices. If the opposite centers are 0 and d∈{a,b}, neither intermediate can be in D (D is independent), or at 0 by distinctness. Their exterior syndromes then differ by d, so their ℓ values are opposite. They cannot both have designated D syndrome d. This exhausts the possibilities.

### Every absent H-edge incident with J already has a three-edge witness

A missing edge incident with J cannot touch C (the full star is present). For the missing edge from a to b, the syndrome path a, a+b, 0, b has coordinate labels b, a+b, b, and all its edges are selected; use ℓ(a+b)=0 for the first edge. For a missing edge from exterior x to d∈{a,b}, necessarily d≠d(x). If x+d is outside {0,a,b}, take the syndrome path x, 0, x+d, d with direction labels x, x+d, x. Its last edge is selected because ℓ(x+d)≠ℓ(x), giving d(x+d)=d. If x+d is a center label, it must be the other of a,b: thus x=a+b, d(x)=a, and the missing edge is to b. Use the path a+b, a, 0, b, with directions b,a,b. Each specified path lifts from the given start vertex to the required endpoint: the xor of its direction labels is the desired single missing direction, and its repeated coordinate is the same (syndrome labels index unique cube directions). Each path has four distinct vertices. These proofs cover t=2 (r=3); its exterior syndrome is just a+b, and the generic exterior branch need not occur.

## 2. Product with two factor lengths and a remainder

Take dimensions r,s of the above form with r+s≤d, each at least 3. Write Q_d=Q_r×Q_s×Q_{d-r-s}. Use the factor gadget and center sets C₁,D₁,J₁ in the first factor and C₂,D₂,J₂ in the second. A vertex (x,y,z) is **double-centered** if x∈J₁ and y∈J₂. Construct a base graph F, and delete all edges meeting a double-centered vertex. Before deletion its edges are:

* Replicate H in the first factor for every fixed y,z and in the second factor for every fixed x,z.
* For each fixed x∈J₁, consider edges in the remaining coordinates (y,z). If x∈C₁ keep the edges whose *fixed bits* in these remaining coordinates have even weight; if x∈D₁ keep those with odd weight. Here the fixed bits mean that the single changing bit has been omitted. Similarly for each fixed y∈J₂ put the corresponding parity-gated edges in coordinates (x,z) using C₂,D₂.

There are no edges of the remainder block with both factors outside their center sets. Every retained edge has an endpoint with at least one center. The deletion makes every double-centered vertex isolated in F.

### F is square-free

A full square in F cannot meet a double-centered vertex. It must meet some factor center, since every edge does. If some first-factor value is centered on the square and some second-factor value is centered, then the product of these two values occurs among the four vertices of the square: if both factors vary their choices are independent on the square, and if one is fixed this is immediate. This would be a deleted double-centered vertex. Thus by symmetry we may assume the square contains a first-factor center and no second-factor center.

Classify the two varying directions:
* If both are in the first factor, all relevant edges are the factor H₁ edges, since there is no second-factor center. This contradicts §1.
* If neither is in the first factor, that factor is a fixed center. Opposite sides in either varying direction have opposite parity of the remaining fixed bits, due to the change in the other direction. Hence the parity gate cannot keep both.
* If exactly one is in the first factor, the two edges in the other varying direction require both first-factor values to be centers (no second-factor center is available). A first-factor side can then be present only as an H₁ edge from C₁ to D₁. But the two parallel other-factor edges have exactly the same parity of their fixed bits as measured outside the first factor. Their two center types require opposite parities, so both cannot be present.

These three cases allow any placement of the varying directions in the remainder.

### Every absent edge not meeting the double-center set is already saturated

Let the edge endpoints be outside the double-center set.

* If neither endpoint is centered, choose a factor among the first two in which that edge does not vary (either one can be used for remainder edges). Choose a neighboring center in that factor of the type C or D appropriate to the parity of the given edge outside this factor. Both dominating sets have a genuine H-spoke from its unchanged exterior value, by §1. Use the two corresponding factor spokes at the two endpoints, and the parity-gated copy of the edge at the chosen center. The opposite factor is exterior at both endpoints, so none of these three witnesses is deleted.
* If the edge varies in the first factor and hits a first-factor center, the second value is fixed and exterior (otherwise there is a double-center endpoint). Use the factor H₁'s missing-hub witness of §1 or the original edge if present. Every vertex in that factor path still has the opposite factor exterior. The same works for a second-factor edge hitting a second-factor center.
* The remaining case has a fixed center in one factor, and the edge varies elsewhere with the opposite factor exterior at both endpoints. Since the edge is missing, its parity is the opposite of what that center type retains. There is a neighboring center **of the other type** in the fixed factor: every D vertex has its 0-neighbor, and every C vertex has both a- and b-neighbors. Use one such spoke at each endpoint and then the parallel parity-gated edge at the other center. No double-center vertex is met. This also includes remainder directions with a fixed center.

These cases exhaust all missing nonexceptional edges: one coordinate changes, so a nonexceptional centered endpoint is either of the changing factor or an unchanged one. There is always a three-edge witness square for a missing edge of these types.

Complete F by scanning the host edges incident to a double-centered vertex. Add one if it does not create a square at that time. Any edge skipped already has a three-edge witness, which remains in the graph; we only add edges and make no deletions. The same persistence holds for all missing nonexceptional edges already covered. The resulting graph is therefore square-free and every remaining missing edge is saturated. This completion needs no knowledge of a minimum saturation graph.

## 3. Exact counting and the all-dimension switch

Put p=r+1, q=s+1 and N=2^d. The two sets of factor H edges cost at most (4−4/p−4/q)N by (1), before deletion. For one center in the first factor, the parity-restricted edges outside it number exactly (d−r)2^(d−r−2): in each direction half of the assignments to the remaining fixed bits have each parity. There are at least three outside coordinates, so this half-count is exact even in the smallest considered case. Multiplying by the first-factor center count 3·2^r/p, and adding the analogous second-factor term, costs at most

    (3/4)[(d−r)/p + (d−s)/q]N.

These are upper bounds, so potential duplicates or deletion only help. The double-center set has exactly 9N/(pq) vertices; there are at most d·9N/(pq) incident host edges to scan and add. Thus for all such dimensions the **finite bound** is

    sat(Q_d,Q₂)/N ≤ 4−4/p−4/q
                  + (3/4)[(d+1)(1/p+1/q)−2] + 9d/(pq).        (2)

For the balanced special dimensions d=2p−2 (p a power of 2) choose q=p. Then (2) is at most 11/2+17/(2p)−18/p².

For arbitrary d≥6, choose the unique power of two P≥4 with 2P−2≤d<4P−2. If d<3P−2 choose p=q=P; if d≥3P−2 choose p=2P,q=P. In the former case r+s=2P−2≤d and in the latter r+s=3P−2≤d, so the remainder block size is always nonnegative. Use the integer endpoints:
* For d≤3P−3, the parity cost is at most (3/4)(4−4/P)=3−3/P; the factor and correction totals give ≤7+16/P−27/P².
* For 3P−2≤d≤4P−3, the parity cost is at most (3/4)(4−3/P)=3−9/(4P); the factor and correction totals give ≤7+39/(4P)−27/(2P²).

In both cases the bound is ≤7+16/P. Since d<4P−2 implies P>d/4, the correction vanishes along all dimensions. The small factor t=2 is covered by §1, and the finitely many dimensions d<6 are immaterial. This proves the two asserted asymptotic upper bounds without claiming a common limit.

## 4. Johnson–Pinto's distinct separation question

In the same [paper](https://arxiv.org/pdf/1406.1766), §6 Question 2 (printed page 15 of the arXiv version), Johnson and Pinto ask, as their strongest comparison, whether the normalized strong square-saturation liminf is strictly larger than the normalized semi-saturation limsup. For squares a semi-saturated graph is an ordinary hypercube 3-spanner: all missing edges have a three-edge detour; existing squares are not prohibited. The previous stage here proves that semi-saturation has full normalized limit 3, and strong saturation has liminf at least 13/4. Thus it gives an affirmative **strict asymptotic comparison** in Question 2 (and eventual inequality), separate from Morrison–Noel–Scott's still-open square-saturation convergence question. The source comparison included the primary papers of Johnson–Pinto, Morrison–Noel–Scott, Duckworth–Zito and Gregor and searches for later C4 square-saturation bounds and 3-spanner asymptotics; no guarantee of literature priority is made.

The companion audit builds actual factor and product graphs, checks absence of all squares, checks every nonexceptional missing edge before completion, runs the greedy completion, then checks all remaining missing edges. It also tests the switching threshold integer arithmetic for powers of two far beyond the explicit graph dimensions. These are independent finite checks, not proofs of the bounds by extrapolation.

Official preflight on main `9088c13ec1d5373ec7c47209827462831863fa3f`: exact bounded-doubling H2 proof and further reduction absent. #167680 is sibling H1; search result #186127 concerns a different bootstrap-percolation problem (exact changed file checked). This addition remains on the same existing personal archive.
