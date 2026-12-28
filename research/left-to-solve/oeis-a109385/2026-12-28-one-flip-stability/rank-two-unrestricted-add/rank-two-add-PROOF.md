# Arbitrary rank-two additions preserve a symmetric optimum

Let F⊆2^[n] maximize the number P(F) of prime Boolean intervals among coordinate-permutation-invariant truth sets. If rank t=2 is false, then P(F∪A)≤P(F) for **every** A⊆C([n],2), without degree, connectivity or chordality hypotheses. Complementing every coordinate reflects this to t=n−2. End ranks are singletons; at rank one the induced Johnson graph is complete, so the companion chordal theorem supplies its unrestricted result and reflects to t=n−1. Thus arbitrary single-rank additions within two ranks of either boundary are safe in every dimension. In n≤9 the companion exact symmetric dynamic program shows every false rank of every symmetric optimum falls into this range. This is not a theorem for arbitrary ranks, alterations of true ranks, or the unrestricted maximum. It is a paper argument and finite replay, not a kernelized H2 proof.

## 1. Setup and narrow profiles that cannot be optima

There is nothing to prove for nonexistent rank two. If no adjacent true rank exists, filling rank two gives isolated new primes, contradicting symmetric optimality. If exactly one exists, use the exact one-sided shadow interpolation (the face counts give M C(s,w+1)−C(s−1,w)|shadow(A)| for the direction with s available coordinates and width w; the shadow incidence bound is the proportional full-rank shadow). Assume both are true. Write the maximal true runs [a,1] and [3,r+3]; set ℓ=1−a∈{0,1}, v=n−2, d=C(v−1,r), and K=r+2. Shortening the upper run at its top would multiply its old contribution by r divided by the number of fixed zeros in its current prime shape plus one, namely v−r. Thus at an optimum v≥2r. The familiar exact contribution of a full run [a,b] is C(n,a)C(n−a,b−a).

* If r=0, drop rank 1, fill rank 2, and leave rank 0 at its old value. The pair of original runs scores n+C(n,3) whether a=0 or a=1. The new contribution is 3 C(n,3) plus 0 or 1 according to rank 0. It is larger for n≥4. For n=3 the old score is 4, less than the symmetric run [1,2]'s 6. No other run in the local replacement changes.
* If r=1, similarly remove rank 1, fill rank 2, and keep rank 0 as before, now obtaining run [2,4]. For n≥5, the gain before counting a possible singleton rank 0 is n(n−1)(n−2)(n−3)/12−n>0. For n=4 the old total is 8, less than [1,3]'s 12. Thus this too cannot occur at a symmetric optimum.
* If ℓ=1, r=2, v=4 (n=6), the old score is 66, below 92 from ranks {0,2,3,4,6}. If ℓ=1, r=3, v=6 (n=8), the old score is at most 569: contributions 8 and 560 from the indicated runs, with rank 7 false and at most singleton rank 8 left. The symmetric profile [0,1]∪[3,5]∪[7,8] has 576. Exclude these two small cases when they arise.

It suffices to assume r≥2; the narrow tests above are exact comparisons, not numerical assumptions.

## 2. Exact rank-two geometry

Regard A as the edges of a simple graph G on [n], with M edges and degrees d_i; let N_+ denote the number of nonisolated vertices. Let N_1,N_2,T count rank-three triples spanning respectively one, two, and three selected edges. Let E_J=Σ_i C(d_i,2) count Johnson edges among A, and let M_0 count graph edges in no triangle. Then
    v M=N_1+2N_2+3T,       E_J=N_2+3T,
    |∂⁺A|=vM−E_J+T,       |∂⁻A|=N_+.
The first equality counts opened rank-three triples per graph edge; the second uses the distinct common endpoint of a pair of selected graph edges, whose union is a single triple. The exact raw upper difference, before upper endpoint candidate rejections, is
    R=d [E_J−T−(v r/(r+1))M].
Since rank-three degrees are at most three, E_J−T=N_2+2T≤(2/3)vM; for r=2 there is the finer identity
    R=−d(2N_1+N_2)/3.
All intended differences are integral; the quotient is a binomial identity.

A crossing face has bottom of rank one or zero. If its bottom is vertex i, its top is i∪S, where S⊆N(i), with 2≤|S|≤K. Before potential extension down, it can be prime only if it is maximal up: this means S is all of N(i) for 2≤d_i<K, or |S|=K for d_i≥K. If ℓ=1, this face is rejected downward iff S is a graph clique; if ℓ=0 it is never rejected downward. Denote the actual total number rejected downward in this list by J_0 (zero if ℓ=0). When ℓ=1, crossing faces with bottom zero are exactly cliques of size≥3 and ≤r+3; the prime ones, counted by P_2, are their inclusion-maximal members in this truncated family. In particular their vertex sets form an antichain. For ℓ=0 take P_2=0.

The complete upward span of each full star with |S|=K invalidates K upper endpoint candidates [ij,i∪S], j∈S. Even if the star itself extends down, it is still a true extension of these candidates and invalidates them. An upper candidate begins at an edge xy, so a crossing extension can anchor only at x or y; therefore the number of rejected upper endpoint candidates is at least (K/2) Σ_i C(d_i,K). This is a genuine multiplicity bound, not a requirement of disjoint extensions. Let N_mid=#{i:2≤d_i<K}. The net of bottom-rank-one crossing primes and all upper candidate rejections is therefore at most
    N_mid − (r/2) Σ_i C(d_i,K) − J_0.                         (1)

If ℓ=0, the lower old-or-new difference is exactly −#{i:d_i≥2}: at degree zero the singleton survives, at degree one its unique new upward edge replaces it, and at higher degree all such edges are rejected by a crossing square. Hence N_mid in (1) is paid, R≤0 for r≥2, and P_2=0 proves stability.

If ℓ=1, the lower side initially has M new [∅,xy] candidates and N_+ old losses. Such a candidate is rejected exactly when some graph triangle contains xy, so the exact net is M_0−N_+. Adding (1) and the other counts gives
    Δ ≤ R+M_0−N_1^v−N_high−(r/2) Σ_i C(d_i,K)−J_0+P_2,       (2)
where N_1^v=#{i:d_i=1} and N_high=#{i:d_i≥K}. These superscripted singleton vertex degrees are distinct from the rank-three counts N_1,N_2.

## 3. Width r=2: neighbor-clique LYM and the wedge charge

Here v≥5 by the narrow exclusion, d=C(v−1,2)≥6, K=4. Split each P_2 prime of size j∈{3,4,5} into 1/j per vertex. For a vertex of degree h, the cliques containing it induce an antichain in the Boolean subsets of its h neighbors, of sizes 2,3,4. Along a uniformly random increasing chain in that neighbor set, at most one member occurs and a fixed k-subset has probability 1/C(h,k). Thus its allocated load is at most
    max_{k=2,3,4} C(h,k)/(k+1).
For h≥5 this maximum is ≤C(h,4): use (h−2)(h−3)≥4 for k=2 and C(h,3)/4=C(h,4)/(h−3) for k=3. At h=4 the maximum is two, paid by the high-vertex unit plus C(4,4)=1. Thus (2)'s high degree terms pay all load at h≥4.

At h=0 or 1 there is no clique load. If h=2 or 3 and the neighbor graph is complete, there is only one such maximal clique, and the corresponding maximal rank-one star rejects downward and pays its load out of J_0. If h=2 but not complete, no clique occurs. If h=3 and the neighborhood is not complete, clique load is at most 2/3, and one can mark a missing neighbor pair giving a rank-three triple with exactly two edges, centered at i. Two distinct centers cannot mark the same such triple, since a two-edge triple has a unique center.

The upper slack −R=d(2N_1+N_2)/3 pays both M_0 and the remaining low-degree load. To see it explicitly split it into two equal real halves. An edge not in a triangle occurs in v triples all of type one or two, hence vM_0≤N_1+2N_2≤2(2N_1+N_2), so its half pays at least dvM_0/12≥M_0. The other half pays at least d/6≥1 per marked triple, more than 2/3 per low-degree center. This exhausts every positive term in (2).

## 4. Width r≥3: edge counting pays all short cliques

The cliques of size r+3 in P_2 number at most Σ_i C(d_i,K)/(r+3), so are fully paid out of (r/2) Σ_i C(d_i,K). For all shorter cliques in P_2, count by their graph edges: for a j-clique each edge can be extended to at most C(v,j−2) possible j-sets, so their total is at most
    M Σ_{j=3}^{r+2} C(v,j−2)/C(j,2).                         (3)
It suffices to pay (3) and M_0≤M from the upper slack −R≥d M v(r−2)/(3(r+1)).

For r=3 and v≥7, the worst comparison after dividing by dM is at v=7. Indeed each ratio C(v,k)/C(v−1,r), k≤r, decreases with v: its next-to-current factor is (v+1)(v−r)/(v(v+1−k))≤1. Also 1/d decreases, whereas the available coefficient v(r−2)/(3(r+1)) increases. At v=7 the right slack per M is 35/3 and (3)/M+1 is 31/3. For r=4 and v≥8 the same argument reduces to v=8, where these quantities are 112/3 and 93/5. The smaller r=3,v=6 case was excluded above.

For r≥5, v≥2r gives each C(v,j−2)≤C(v,r)≤2d, and Σ_{j=3}^{r+2}1/C(j,2)=r/(r+2). Thus (3)≤2r d M/(r+2). The available coefficient minus this coefficient is at least
    2r(r−2)/(3(r+1)) − 2r/(r+2)
      = 2r(r²−3r−7)/(3(r+1)(r+2)) ≥ r/21 ≥ 5/21.
For the inequality use r²−3r−7≥3r²/25, equality at r=5 with increasing difference thereafter, and (r+1)(r+2)≤42r²/25. Since d≥C(9,5)=126, even 5d/21≥1, leaving enough for M_0. This proves (2) is nonpositive and completes the rank-two theorem.

## 5. Verification scope

The independent program implements both the graph geometry and a literal ternary-face subset transform. It computes the exact triangle count, star and clique prime terms, and counts rejected endpoint candidates directly from graph common-neighbor sets. Its low-dimensional all-family certificate, independent score spot checks, and high-dimensional constructed and sampled graph cases are evidence for the preceding proof. No random sample or large count is substituted for the all-dimensional arguments. The earlier exact single-rank candidate and the chordal/K=3 proofs are separate stages.
