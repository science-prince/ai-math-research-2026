# Arbitrary rank-three additions preserve a symmetric optimum

Suppose F is a truth set on the n-cube invariant under coordinate permutations and maximizes P, the number of prime Boolean intervals, among all such truth sets. If rank 3 is false, adjoining **any** collection A of rank-three sets cannot increase P. Bit complementation reflects this to rank n−3. There is no degree, sparsity or graph restriction. Together with the rank-two, chordal rank-one, and singleton results, this covers all ranks within distance 3 of either end. Symmetric-run DP shows every false rank of every symmetric optimum for n≤12 lies in this range. This is not a proof for central ranks or arbitrary changes, and is not a kernelized or official H2 proof.

## 1. Setup and exclusion of small exceptional profiles

The missing rank exists only for n≥3. The companion singleton theorem settles zero, one or two adjacent true runs when a neighbor is missing or at least one of the two runs has width zero. Otherwise put t=3, v=n−3, with neighboring true runs [a,2] and [4,4+r]. Shortening the lower run at its bottom would multiply its score by its width divided by a+1, so 3≥2(2−a) at a symmetric optimum. Its only nonzero width is therefore one: a=1. As before shortening the upper top forces v≥2r. Write d=C(v−1,r), K=r+2 and M=|A|.

Dropping rank 2 and filling rank 3 replaces [1,2] by singleton {1} and changes the upper run from [4,4+r] to [3,4+r]. The lower loss is n(n−2) and the upper gain is C(n,4) C(n−4,r)(3−r)/(r+1). This strictly improves the score for r=0 or 1 at n≥6 and for r=2 at n≥8, by evaluating the ratios at the indicated starts and observing each remaining factor increases. These calculations also preserve all other runs because rank 0 and the rank just above the right run are not changed. At r=0,n=4, rank t=3 is a reflected rank-one edit, already proved for any A since its Johnson graph is complete. For n=5 either r=0 or 1 gives total 25, below 32 from [0,0]∪[2,3]∪[5,5]. The leftover r=2,n=7 by v≥2r gives score 147, below the symmetric profile [0,1]∪[3,5]∪[7,7] with 218. Thus assume r≥3. When r=3,v=6 (n=9), the two runs have score 72+1260 with possibly singleton 9, at most 1333, below 1698 from [0,1]∪[3,6]∪[8,9]. When r=4,v=8 (n=11), score is at most 110+11550+11=11671 (last ≤11 at ranks 10,11), below 11770 from [1,2]∪[4,7]∪[9,10]. These are the only small exclusions used below.

## 2. Exact geometry and the common bound

Treat A as a 3-uniform hypergraph. For each fixed singleton i, its link graph G_i has edge jk iff ijk∈A. Each selected triple is one edge in each of its three links. A rank-two lower anchor S has degree h_S=#{X∈A:S⊆X}, identical to the vertex-degree of the other member in either of its two oriented links. Let N^L_1=#{S:h_S=1} and N^L_high=#{S:h_S≥K}; N^L_+=|∂⁻A| counts positive anchors. Let N_j be the number of rank-four upper anchors containing exactly j selected triples, for j=1,2,3,4.

The lower raw old losses are 2N^L_+, since there are two choices of bottom for an old interval with top S. New candidates ending at a selected triple are found in the three links of that triple, and in a link such a lower candidate rejects exactly if its graph edge belongs to a triangle: this is precisely a true crossing extension to a rank-four upper end. Thus the exact lower old-and-new change is M_0^Σ−2N^L_+, where M_0^Σ counts all edges in no triangle, summed over each link. M_0^Σ≤3M.

The upper raw difference (before upper endpoint rejections) is
    R=d[vM/(r+1)−Σ_j N_j],
using vM=Σ_j jN_j. In particular
    R≤−dMv(r−3)/(4(r+1)),                                      (1)
and at r=3 there is the exact identity
    R=−d(3N_1+2N_2+N_3)/4.                                   (2)

A crossing face's lower endpoint has rank two or one. At rank two a prime can only be a maximal anchored star: one choice for 2≤h_S<K, or C(h_S,K) choices for h_S≥K; some reject by extension farther down. Each full K-neighbor star invalidates K upper candidate faces, and any upper candidate can be invalidated by at most three such stars, one per downward relaxable coordinate of its minimum selected triple. This holds even if the crossing star itself is not prime. Therefore the total gain of rank-two-bottom crossing primes minus rejections of upper candidates is at most
    #{S:2≤h_S<K} − ((r−1)/3) Σ_S C(h_S,K).
A bottom-rank-one crossing face anchored at i is true exactly if its free coordinates form a clique of G_i, with size between 3 and r+3. Its primality is equivalent to inclusion maximality in this truncated clique family, because rank 0 is false and the upper side may extend only up to r+4. Denote the total number of these primes by P_2. Including the preceding lower losses yields
    Δ ≤ R + M_0^Σ − N^L_+ − N^L_1 − N^L_high
            − ((r−1)/3) Σ_S C(h_S,K) + P_2.                   (3)
No incidence term assumes that different anchors have disjoint neighborhoods.

## 3. Width at least four: the edge-chain improvement

Each largest clique of size r+3 of a link has r+3 full anchored star subfaces, and each such star can belong to at most two of these crossing faces (free one of the two lower fixed ones; the top remains fixed). Thus these largest cliques cost at most (2/(r+3)) Σ_S C(h_S,K), paid from the high-degree term of (3).

For the remaining shorter maximal cliques of one link, fix an edge. The other vertices of these cliques form an incomparable family on v possible vertices. The elementary random-chain inequality says Σ 1/C(v,k)≤1 over these cliques through the edge, where k is the number of other vertices: each possible k-set occurs with probability 1/C(v,k) and at most one family member can occur. Paying each j-clique by 1/C(j,2) at each of its edges gives the total over all links at most
    3M max_{1≤k≤r} C(v,k)/C(k+2,2).
This sharper maximum, rather than a sum, is important at r=4. It suffices to pay this and M_0^Σ≤3M from (1). Work per unit dM. For each k≤r the ratio C(v,k)/C(v−1,r) decreases with v (nth step ratio (v+1)(v−r)/(v(v+1−k))≤1), as does 3/d. The available coefficient v(r−3)/(4(r+1)) increases with v. For r=4 use v≥9 after exclusion: at v=9 the cost per M before dividing by d is 3+3(42/5)=141/5, less than available 63/2. For r≥5 reduce to v=2r. There the consecutive ratio of C(2r,k)/C(k+2,2) is (2r−k)/(k+3), so the maximum at k=r−1 divided by d equals 4/(r+1)^2. Consequently total cost per dM is ≤12/(r+1)^2+3/C(2r−1,r)≤1/3+1/42, whereas available ≥r(r−3)/(2(r+1))≥5/6. This proves (3) is nonpositive for r≥4.

## 4. Width three: allocate two independent deficiency budgets

Here v≥7 and d=C(v−1,3)≥20 by the excluded n=9 profile. We divide the slack in (2) into two halves.

First, sum a no-triangle-edge mark (X,i) over each selected triple X and link center i∈X such that X−i belongs to no triangle in G_i. In each rank-four anchor H containing X, let p=j−1 count the other selected triples of H. Among the three choices of i, every pair of available substitution directions yields a triangle in the corresponding link (the center i is the third element of X). Thus at most 3−C(j−1,2) choices can be globally marked. Counting v containing anchors per mark gives
    v M_0^Σ ≤ 3N_1+6N_2+6N_3 ≤ 6(3N_1+2N_2+N_3).
The first half of −R pays M_0^Σ since dv/48≥1.

For the other half, inside a link at a vertex of positive degree h define B(H') to be the sum of 1/(k+1) for each maximal clique of size k, 2≤k≤5, in its neighbor graph H', truncated at size 5. Write e for the number of missing edges in H'. We use the following simple unweighted local estimate:
    B(H') ≤ 1/2 + (1/2)1_{h≥5} + (1/3) C(h,5) + e/2.       (4)
Indeed the truncated maximal cliques are an antichain, giving the upper bound max_{k=2,3,4,5} C(h,k)/(k+1). For h≥8 this is ≤C(h,5)/3, checked at h=8 with all ratios to C(h,5) nonincreasing with h (binomial adjacent ratios). For h≤2 the claim is immediate. For h=3, either H' is complete and gives only its whole clique, or e≥1 and antichain bound ≤1; for h=4 the antichain bound ≤2 pays when e≥3. The number of ordinary maximal cliques of a graph with e missing edges is at most 2^e, since their complements are inclusion-minimal vertex covers of the missing-edge graph; choose one endpoint per missing edge. Every minimal cover can be realized by such choices, because each of its vertices has a neighbor outside the cover. Thus after separately allowing C(h,5)/6 for size-five cliques, the smaller maximal cliques cost at most 2^e/3. For h=4 and 0≤e≤2 this is within 1/2+e/2 (no size-five contribution). For h=5 and e≤3 use 1/6+2^e/3≤4/3+e/2, and for h=6 and e≤3 use 1+2^e/3≤3+e/2; for e≥4 the respective antichain bounds 10/3 and 5 pay. For h=7 and e≥2 use antichain bound 35/4≤8+e/2; e≤1 gives no ordinary maximal clique of size below 5, so C(7,5)/6≤8 suffices. This proves (4) without a computer.

Each prime clique of the link contributes its score 1 by splitting over its vertices; its per-vertex incidence is precisely counted by B(H'). Each positive rank-two anchor has two oriented links with the same h. Summing (4) over these representations gives
    P_2 ≤ N^L_++ N^L_high +(2/3)Σ_S C(h_S,5) + (1/2)B,
where B is the sum of missing-pair counts e across link-neighborhoods. The first three terms are paid exactly by the negative terms of (3) at r=3. To count B, a missing pair in the neighborhood of vertex b in link G_a requires that two of the triples of a rank-four set (the two containing a,b) are selected, and that the triple containing a and the two neighbors is not. A rank-four set of degree exactly two contributes two marks (one per choice of which of the two shared coordinates is the link center). A rank-four set of degree three contributes three marks, one per pair of selected triples (their intersection contains exactly one member of the missing triple). The other degrees contribute none. Thus B=2N_2+3N_3. The remaining half d(3N_1+2N_2+N_3)/8≥(2N_2+3N_3)/2 since d≥20. It pays the whole missing-pair contribution. This proves Δ≤0 for width three and completes the theorem.

A companion finite replay checks narrow-profile scores, local antichain/missing-pair estimates, and exact link-geometry identities against an independent ternary-face calculation. The all-dimensional argument does not rely on machine evidence. This stage credits the preceding rank-two, singleton, and chordal arguments and does not claim novelty priority.
