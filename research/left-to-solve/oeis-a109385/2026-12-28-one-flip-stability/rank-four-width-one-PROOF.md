# Arbitrary rank-four edits and the complete width≤1 bridge class

Let F be a coordinate-permutation-invariant truth set maximizing the number of prime Boolean intervals among such truth sets. We establish two additions-only statements.

1. If the missing rank is 4 or n−4, adjoining any subset of that rank cannot increase the score.
2. At any missing rank, arbitrary additions are safe whenever either neighboring true run has width zero or one (or there is no true run on one side). In fact a width-one run at the lower side of a positive-width bridge at an optimum forces t≤4; the upper analogue reflects.

Thus previous rank 2/3 and chordal results now cover all distance-≤4 ranks, and the structural reduction narrows the remaining unrestricted single-rank question to bridges with both widths ≥2 and both rank distances ≥5. This is a paper proof, not an official proof of the general conjecture.

## 1. Narrow rank-four profiles

We may assume n≥8, since otherwise the reflected rank n−4≤3 was covered previously. The singleton theorem reduces to two positive neighboring runs. Write t=u=4, v=n−4, upper run [5,5+r], and lower run [a,3]. Its width is at most two by bottom-shortening, which would multiply its score by width/(a+1). If width is two, a=1 and shortening from [1,3] to [2,3] preserves its score exactly. Rank 0 was false by maximality of [1,3]; with rank 1 now removed, adding rank 0 gives an additional isolated prime, a contradiction. Thus the lower run is [2,3], of width one. As usual v≥2r.

Drop rank 3 and fill rank 4; lower loss is (n−3)C(n,2), upper gain is C(n,5)C(n−5,r)(4−r)/(r+1). Their ratio is
    ((n−2)(n−4)/60) C(n−5,r) (4−r)/(r+1).
It is >1 for r=0,1 when n≥8, for r=2 when n≥9, and for r=3 when n≥10, by evaluation at these thresholds and increase thereafter. For r=3 the threshold n≥10 is forced by v≥2r. At r=2,n=8 the old two runs [2,3],[5,7] score 168+168 and may have extra singleton 0, at most 337; [0,1]∪[3,5]∪[7,8] has 576. This eliminates all r<4.

## 2. Width-one link formula and upper deficiency

We state the common count for a lower run [u−2,u−1], an upper run [u+1,u+1+r] and arbitrary rank-u family A of M selected sets, then specialize to u=4,r≥4. Put d=C(v−1,r), K=r+2. For each Q of rank u−2 define a graph link on [n]−Q by including edge ij iff Q∪{i,j}∈A. Every member of A is an edge in exactly C(u,2) links. A rank-(u−1) anchor S has degree h_S in A, equal to its incidence at the distinguished vertex in each of its u−1 links. Write N^L_+, N^L_1, N^L_H for counts of anchors with respectively positive, unit, or ≥K degree. Write N_j for counts of rank-(u+1) upper anchors meeting A in exactly j of their possible u+1 members.

The exact lower old-and-new difference is M_0^Σ−(u−1)N^L_+, where M_0^Σ counts edges in no triangle over all links. Indeed each lower endpoint candidate is a link edge; extending up a single coordinate requires it to belong to a link triangle. The lower old prime with top S has u−1 possible bottoms and is lost precisely for positive h_S.

A crossing face with lower rank u−1 is a true star at S. Before any downward rejection, the maximal-upward candidates give one for 2≤h_S<K and C(h_S,K) for h_S≥K. Each full K-star invalidates K upper endpoint candidates, and each upper candidate can be invalidated by at most u stars (one per possible removal from its fixed-one set of size u). Crossing faces with lower rank u−2 correspond exactly to cliques of sizes 3 through r+3 in some link, and primes are maximal in this truncated family. Write their total as P_2. Combining counts yields
    Δ ≤ R+M_0^Σ−(u−2)N^L_+−N^L_1−N^L_H
               − (K/u−1) Σ_S C(h_S,K)+P_2,                   (1)
where the raw upper difference is
    R = d[vM/(r+1)−Σ_{j≥1}N_j]
      = −d M v(r−u)/[(u+1)(r+1)] − (d/(u+1)) Σ_{j≥1}(u+1−j)N_j.   (2)
The last equation uses vM=Σ jN_j. All candidate rejections are counted with explicit multiplicity, not assumed disjoint.

Let D=Σ (u+1−j)N_j. For each link edge (Q,X) in no triangle, every rank-(u+1) H containing X fails to have the two substitutions associated to that link simultaneously present. When H contains j selected members, at one of its selected X at most C(u,2)−C(j−1,2) such links can qualify. Thus
    v M_0^Σ ≤ Σ j[C(u,2)−C(j−1,2)]N_j ≤ u(u−1)D.
For the last inequality divide the summand for j≤u by (u+1−j), obtaining j(u+j−2)/2≤u(u−1); j=u+1 contributes zero. At u=4,r≥4, d≥35 and v≥8; half of the deficiency term dD/(u+1) in (2) therefore pays all of M_0^Σ (dv/[2(u+1)u(u−1)]≥1).

In the neighbor graph of a distinguished vertex i in a link G_Q, mark a missing pair of its neighbors. Such a mark corresponds to a rank-(u+1) set H containing two selected members whose common anchor is S=Q∪{i}, and a missing member obtained by deleting i from H. For each selected pair, each missing member of H deletes a point of their intersection S and yields one such oriented mark. Hence the exact total is
    B = Σ C(j,2)(u+1−j)N_j ≤ C(u,2)D.                         (3)
The second half of deficiency can therefore pay λB for λ≤d/[2(u+1)C(u,2)]=d/60 at u=4.

## 3. Widths four and five: verified local inequalities with elementary proofs

For each link vertex look at the graph H on its h neighbors, with e missing edges. Give each maximal clique of size k between 2 and K in this neighbor graph, truncated at K, weight 1/(k+1), and sum to obtain Ψ_K(H). This precisely charges every selected link prime of size k+1 equally to all its vertices. Each rank-(u−1) anchor S appears u−1=3 times. We prove:
    Ψ_6(H) ≤ 2/3 + (1/3)1_{h≥6} + C(h,6)/6 + e/2,
    Ψ_7(H) ≤ 2/3 + (1/3)1_{h≥7} + C(h,7)/4 + 2e.           (4)
For r=4 and 5 respectively, summing (4) pays P_2 using exactly the lower negative terms in (1), the high-star coefficient (K/u−1)Σ C(h_S,K), and λB of (3) with λ=1/2 or 2. Indeed d≥C(7,4)=35 or d≥C(9,5)=126, respectively, so d/60 covers the required λ. With M_0^Σ paid already, (1) is nonpositive.

Here are full proofs of both inequalities. Neighbor cliques form an antichain and ordinary random-chain LYM bounds Ψ_K by max_{2≤k≤K} C(h,k)/(k+1). For Ψ_6 at h≥11 this is ≤C(h,6)/6, and for Ψ_7 at h≥11 it is ≤C(h,7)/4: evaluate all k at h=11 and use that C(h,k)/C(h,K) decreases in h for k≤K. For small h, size-K cliques cost at most C(h,K)/(K+1). Presence of one missing edge rules out C(h−2,K−2) of these K-sets. Two distinct missing edges rule out at least 2C(h−2,K−2)−C(h−3,K−3), since a K-set containing both missing edges contains at least three specified vertices. Subtract these from the top-size allowance whenever used below.

The smaller maximal cliques are ordinary maximal cliques of H. Each has size at least h−e: every vertex outside a maximal clique needs a distinct missing edge to one inside. Their number is at most 2^e by the minimal vertex-cover argument in the rank-three proof. It is also at most G(h), the integer-break product recurrence G(0)=1, G(h)=max_{1≤a≤h} aG(h−a). To prove the bound, pass to maximal independent sets of the complement. Every such set includes some vertex x of the closed neighborhood of a minimum-degree vertex, a set of size a. For each x, remove its own closed neighborhood of size at least a; the other members form a maximal independent set in at most h−a vertices. The induction bound G is nondecreasing (add a factor 1), giving at most aG(h−a). Thus G(3..10) are 3,4,6,9,12,18,27,36. A shorter-clique bound is therefore min(G(h),2^e)/max(3,h−e+1), or zero when h−e≥K.

For K=6 the remaining cases are as follows.
* h=10: e=0 only allows top size, and e≥1 gives at most (210−70)/7+36/3=32 versus the base bound 36.
* h=9: for e≤1 there are no smaller cliques; for e≥2 the bound is (84−35)/7+27/3=16 ≤15+e/2.
* h=8: for e≤2 none are smaller; for e≥3 the bound is (28−20)/7+18/3=50/7 ≤17/3+3/2.
* h=7: e=0,1 give no smaller cliques, and e≥5 gives ≤2/7+12/3≤13/6+5/2. At e=2,3,4 use ≤2/7+12/(8−e), which is ≤13/6+e/2 in each case.
* h=6: if e=0 there is just the whole clique; if e≥1 no size-six clique exists. At e≥4 the ordinary bound is 9/3≤7/6+e/2, and at e=1,2,3 use 2^e/(7−e).
* h≤5: no size-six clique occurs. For h=5,e≥3 or h=4,e≥2 or h=3,e≥1, G(h)/3 already pays. For the remaining positive small e use 2^e/(h−e+1); at e=0 there is at most the whole clique. Degrees ≤2 are immediate.

For K=7 and h=10, top allowance 120/8 plus smaller bound 36/3 is 27≤31. For h=9, e≤1 means no smaller cliques, while e≥2 bounds by 36/8+27/3≤10+2e. For h=8, e≤1 also means none shorter, while e≥2 gives 8/8+18/3≤3+2e. At h=7,e≥2 use 1/8+12/3≤5/4+2e; e=1 gives at most two size-six ordinary cliques and no top, e=0 only top. For h≤6, e≥2 uses G(h)/3≤3, e=1 uses ≤2/3, and e=0 has only the possible whole clique. This proves (4) in all degrees.

## 4. Width six or more

Here we can simply use the uniform first term of (2). Largest P_2 cliques have r+3 full-star subfaces; any full star can belong to at most u−1=3 such maximal faces by choosing which fixed-one coordinate to free. Their total cost is ≤(3/(r+3)) Σ C(h_S,K), paid by the larger (K/4−1)Σ coefficient at r≥6. Shorter P_2 cliques at a fixed link edge have their other vertices in an antichain of subsets on v possible vertices. As in the rank-three proof, splitting each score across its edges bounds these by
    6M max_{1≤k≤r} C(v,k)/C(k+2,2).
After dividing by d, each ratio decreases with v and v≥2r; at v=2r the maximum occurs k=r−1 and is 4/(r+1)^2 (adjacent factor (2r−k)/(k+3)). Thus these costs and M_0^Σ≤6M total at most dM[24/(r+1)^2+6/d], bounded by the value at r=6, d=C(11,6). Available from (2) at least dM·2r(r−4)/[5(r+1)]≥dM·24/35, larger than 24/49+6/462. This completes rank four.

## 5. A structural localization of every width-one bridge

Now work at an arbitrary u=t, v=n−t. Suppose an optimal profile has left width one and right width r≥1. Let their old scores be L,R. If r<u, put s=u−r>0. Dropping t−1 and filling t replaces the left by its truncated run and expands the right; the left loss is L(1−1/(v+2)), upper gain R(u−r)/(r+1). Dropping t+1 and filling t expands the left, giving L(v−1)/2 gain and R(1−r/(u+2)) right loss. (Other runs remain separated by the removed rank or the unchanged outer gaps.) Hence
    (v−1)/2 ≤ (r+1)(s+2)/(s(r+s+2)) · (1−1/(v+2)).
For u≥5 this is impossible: if r≥3, the right side is <3(r+1)/(r+3) whereas (v−1)/2≥r−1/2, which is larger already at r=3 and thereafter. If r=2 then s≥3 gives RHS≤5/7<3/2; if r=1 then s≥4 gives RHS≤3/7<1/2. Thus u≥5 would force r≥u and v≥2u.

The width-one run is [u−2,u−1]. If rank u−4 is false, fill its preceding false rank u−3; this extends the run with no merge, increasing its score by factor (u−2)/2>1. Thus rank u−4 must be true. Let w be the width of its maximal run (ending at u−4). If w=0, the gap at u−3 has a singleton left run and width-one right run, whereas the singleton transfer theorem forces right width at least u−3≥2, contradiction. If w≥1, reflect all bits at that earlier gap. Its left run is now the width-one run, its new missing-rank size is u'=v+3≥5, and its right width is w. The just-proved width-transfer inequality forces w≥v+3, impossible since w≤u−4 but v≥2u. This rules out all u≥5, so rank four and earlier results prove unrestricted stability at every width-one bridge. The zero and one-sided cases were established in the separate theorem.

This is an additions-only neighborhood result. In higher dimensions a possible remaining single-rank improvement now requires both shoulder widths at least two and a central missing rank. Arbitrary edits at multiple ranks and full H2 are not proved.
