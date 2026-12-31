# Yuster's transitive-triple packing in balanced cyclic blow-ups

Research-stage paper proof, 2026-12-31, dot + GPT-6.2 Sol (Max), Wider. This proves the exact packing number of specified tournament families, not the lower bound in every tournament. No Lean or stock-checker acceptance is claimed.

A tournament has exactly one oriented arc on every pair of distinct vertices. Let P(T) denote the maximum number of arc-disjoint transitive triples. Throughout, the three blocks A,B,C internally have arbitrary tournament orientations. A **cyclic blow-up** has all cross arcs oriented A→B→C→A. A **uniform three-block tournament** allows any constant orientation on each of the three block pairs; the quotient may be cyclic or transitive.

## 1. An exact extremal-family construction in every residue class

**Theorem.** Let n=3m+r with 0≤r<3. If a cyclic blow-up has its three block sizes differing by at most one, then

    P(T) = Σ_{X∈{A,B,C}} binom(|X|,2) = ceil(n(n−3)/6).

The construction of that many triples uses only constant orientation of each cross pair; thus it proves the same lower bound for uniform three-block tournaments. It uses each internal arc exactly once, and each selected triple has two vertices in one block and a witness vertex in a different block.

**Upper bound and rounding.** In a cyclic blow-up, a triple with one vertex per block is a directed 3-cycle. Every transitive triple thus uses at least one internal arc. The known upper bound of Yuster [2004, §4](https://math.haifa.ac.il/raphy/papers/tt3tour.pdf) counts these arcs. The sum is I=3m(m−1)/2+rm. Indeed n(n−3)/6=I+r(r−3)/6, and the last term is 0 or −1/3; thus its ceiling is I, including the trivial n≤2 cases. The question here is attaining that upper bound for **all** tournaments in this family, including the uneven cases.

**Witness rule.** Properly edge-color an undirected complete graph on a block, using vertices of a second block as colors. For each internal arc, take its endpoints and its assigned color as a triple. The two arcs from the endpoints to that external witness have the same direction relative to the block, so the triple is transitive regardless of the internal orientation. Distinct edges of the same color are disjoint; this is exactly what keeps those two-legged cross contributions arc-disjoint for this block pair. Arc-disjointness between different block pairs is automatic.

For m odd, both K_m and K_{m+1} admit proper edge colorings with m colors, so send the internal arcs of each block to its next block in a cyclic assignment of witnesses. This works even when the quotient directions are not cyclic, since the assignment order can be chosen independently of the arc directions. For completeness, K_k for odd k has the edge color x+y on distinct x,y in Z_k, with the unique color 2x absent at x. For even k use the k−1 round-robin perfect matchings: vertices {∞}∪Z_{k−1}, and round c pairs ∞ with c and pairs c+i with c−i for i=1,…,(k−2)/2. Distinct finite endpoints have a unique midpoint modulo k−1, so all edges occur once. At m=1 the odd coloring is empty on K₁ and the same prescription works on K₂.

The even m case requires exact spare-cross-edge control, since K_{m+1} (an odd clique) needs m+1 colors and a next block may have only m vertices. We use the following elementary refinement of the round-robin construction.

## 2. Prescribing all the absent colors in an even clique

Let m be positive even. There are m colors and m vertices. Prescribe exactly one missing color at each vertex, with every color prescribed at an even number of vertices. Then there is a proper m-edge-coloring of K_m in which these are exactly the absent colors.

To prove this, first set target counts d_c of vertices missing each color. They are nonnegative even integers summing to m. Start with m−1 perfect colors by round robin, and let a color d with a largest target be the empty color, missing at every vertex. At any stage each vertex misses exactly one color, because its incident edges have m−1 distinct colors. Move deficits from d to every other color c in turn, in steps of two. While c has a deficit count below its target, the current count of d is strictly larger than that of c: it is at least d's target plus the still unmet c target, and the target of d is at least that of c.

The subgraph of edges colored d or c consists of alternating paths and even cycles. A vertex missing d or c is a path endpoint (it has exactly one of the two colors); all others have degree two there. Since there are more endpoints missing d than missing c, some path has both endpoints missing d. Swapping the two edge colors along that path changes exactly these two vertices to missing c, and does not change other color deficits. Repeat until all counts match. Finally relabel the vertices by any bijection taking the groups of vertices missing c to their prescribed groups, separately for each c. This keeps properness and realizes the exact absent-color assignment. Conversely each color class is a matching, so the even count condition is necessary.

## 3. Even m and the two high/low stars

Write m=2k. Start with m old vertices in each block, marked h_X(j), l_X(j), j=1,…,k. Color the edges on each old block X with all m old vertices of the next block Y as witness colors, prescribing that both h_X(j),l_X(j) miss h_Y(j). All the prescribed counts are 2 or 0, so §2 applies. Use the witness rule. The only unused cross pairs between old X and the next old Y are exactly

    h_X(j) — h_Y(j),       l_X(j) — h_Y(j),       j=1,…,k.

They are the pairs not used as witness legs in the edge coloring. Old internal arcs have all been covered.

For r≥1 put a new vertex A* in A. If r=2 also put B* in B. Use, for each j, the following additional triples; omit the B* row when r=1:

    (A*, l_A(j), h_B(j)),     (A*, h_A(j), l_C(j));
    (B*, h_B(j), h_A(j)),     (B*, l_B(j), h_C(j)).

Every new internal arc of A* or B* occurs once in these lists. Each triple has exactly one old cross pair; the four old cross pairs belong to the unused list above (two different leaves in A−B, one inside the leftover C−A list and one in B−C). They are pairwise distinct. Each other cross pair in these triples has its new endpoint A* or B*, occurs once because the chosen witnesses are distinct in the relevant other block, and is not the edge A*B*. The two new endpoints never appear together. Thus there is neither an old nor a new arc conflict. The triples are transitive by constant orientation of the used block pair. This handles r=2 and, by omitting the B* row, r=1; r=0 already follows from the old packing. The case m=0 is empty.

## 4. Reversed cross arcs: lower bounds and an exact correction

Here the three blocks have the same size m. The reference cross orientation is the directed cycle, but some cross arcs are reversed. Internal orientations are still arbitrary, and a reversal is specified by the unordered cross pair which has the opposite of its reference direction.

For each pair in the cyclic witness assignment, if m is odd, suppose the reversed cross pairs **on that pair of blocks** form a partial matching. It can be completed to a perfect matching between the blocks; prescribe that full matching as the unused pairs for that block pair. This is possible since the absent colors 2x in the odd-clique coloring are all distinct; relabel colors to realize any specified bijection. If m is even, on each block pair suppose every source vertex in the cyclic witness assignment is incident to at most one reversed cross pair in that pair. Write k₀ for the number of reversed pairs there and o for the number of receiving (witness) labels with an odd number of reversed incident pairs. If k₀+o≤m, complete the forced missing-witness assignments by giving one unassigned source to each odd receiver, then assigning remaining sources in pairs to any receiver. The remainder is even because k₀ and o have the same parity. This produces an even deficit count at every witness label and does not change any forced assignment. Section 2 realizes it. In particular k₀≤m/2 suffices once the one-per-source hypothesis holds. For proper colorings with one unused witness per source these constraints are also the exact capacity conditions for avoiding the reversals: odd m gives a bijection, even m requires even receiver counts.

Run the witness construction with these assignments on the three pairs. Each selected triple uses only unchanged cross arcs, so the actual tournament still contains I=3 binom(m,2) arc-disjoint transitive triples. These diluted lower bounds do not claim a perturbed tournament has *only* I triples.

**Sharp version for a global matching of reversals.** Suppose that the q reversed cross pairs form a **single matching on all 3m vertices**, i.e. no vertex is incident with two reversals, even across different pairs of blocks. Impose q≤m for odd m, and q≤m/2 for even m. Then

    P(T) = 3 binom(m,2) + q.

For the upper bound, each transitive triple spanning the three blocks must contain at least one reversed cross pair, since without it the reference triple is cyclic. Arc-disjointness gives at most q such triples; every other TT uses a distinct internal arc. For the lower bound, set h=m if m is odd, and h=m/2 if m is even. Extend each reversal to a three-block triple using a third-block vertex not used by any reversal or other extension. This can be done separately in each part: if e_X reversed edges have endpoints in X, then q−e_X need a witness vertex in X; there are m−e_X free vertices, and the combined q vertices in X fit even within the h positions to be used shortly, since q≤h. The matching hypothesis makes all q extended triples vertex-disjoint. Fill them out to a list of h vertex-disjoint triples with one vertex per part by choosing h−q unused vertices in each part; index this list by j. Each of its first q triples has exactly one reversed arc, not just at least one, because its third vertex is not an endpoint of any reversal.

* For odd m=h, prescribe the cyclic perfect matchings from the whole list of h triples as the unused cross pairs. The witness-rule packing covers I triples and uses none of the free pairs. For even m=2h, use the h designated vertices in each part as h_X(j) and all remaining vertices as l_X(j) in the prescription of §3. Thus all three cross edges of each designated high triangle are free, with the same I-triple packing on the internal arcs.
* Add the first q designated triples to the packing. Reversing exactly one edge of a directed 3-cycle makes it transitive. Their pair sets are disjoint, and each pair is among the reserved cross pairs. This gives I+q, as asserted.

This exact correction uses a global matching, unlike the earlier lower bound with per-pair conditions. It is not an upper bound for the number of transitive triples without arc-disjointness.

## 5. Some transitive quotients even admit exact decompositions

These are direct corollaries, not needed for §1 or §4. When the quotient orientation on three blocks is transitive, any triangle across the three blocks is transitive.

With three equal odd blocks, choose identical-index unused cross matchings (the odd case above) and then add all m transversal triangles. This decomposes all arcs into transitive triples, a transitive Steiner triple system. With three equal even blocks, add all k high triangles of §3. Exactly three edges per index remain, from each low point to the next high point. They form a perfect matching on the 3m vertices. This is optimal: at an even-order tournament vertex the leave degree of a triangle packing is odd, so every vertex must be covered by a leave arc and at least n/2 arcs remain.

For m even and sizes (m+1,m,m), use §3 with A*. In addition add (h_A(j),h_B(j),h_C(j)) and (A*,l_B(j),h_C(j)) for each j. The six pairs used by these two triples are exactly the pairs left within that index after the old packing and the A* triples: A_h−B_h, A*−B_l, B_h−C_h, B_l−C_h, C_h−A_h, C_h−A*. Thus this case decomposes all arcs. For m even and (m+1,m+1,m), extend the third block by one arbitrary new vertex to obtain three odd equal blocks, decompose that tournament, and delete the added vertex. Surviving triples leave a perfect matching, since the triples formerly through the deleted vertex partition the other vertices into pairs. This is optimal for the same even-order leave parity reason. Nothing here claims exact Steiner-optimal packings in all other uneven transitive cases.

## Evidence and existing work

The source problem [Open Problem Garden](https://openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament) and Yuster's 2004 paper give the cyclic near-balanced upper-bound family. The paper there gives the inequality from internal-arc counting; the constructions here match it throughout that family and give a sharp perturbation formula, without claiming literature priority. Kabiya and Yuster's [general asymptotic work](https://math.haifa.ac.il/raphy/papers/tt3.pdf) is on arbitrary tournaments and is a distinct line of work. The official R2 reduces arbitrary tournaments by stars and four-vertex local exchanges; the structural three-block assumption here is not implied by either of its open leaves.

The companion program constructs the colorings, then independently checks every triple's directed outdegrees, arc disjointness, counts, coverage of all intended internal arcs, and empty or perfect-matching leaves when asserted. Its samples include every residue and parity, structured and independently mixed reversal samples, and varied internal orientations. The all-size arguments are the paper proofs, not the finite pilot.

Official preflight on main `77cef30f0b52ab8756ca424e7509ed0cf651d5b0`: exact statement only at the root, with R2 parent present; neither exact R2.H1 nor R2.H2 has a proof or further reduction. Open #224615/#289581 are proposed R1 branches, not this family. No exact-title match in the personal archive before this PR.
