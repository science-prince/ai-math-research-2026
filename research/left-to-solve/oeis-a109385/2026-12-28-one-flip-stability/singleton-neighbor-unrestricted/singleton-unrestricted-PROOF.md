# Unrestricted filling of a missing rank beside a singleton true run

Let F maximize the prime-face count among the rank-symmetric truth sets of the n-cube. For a false rank t and arbitrary A⊆C([n],t), adjoining A never increases the count if there is at most one adjacent true rank, or if both neighboring true runs exist and at least one is a singleton. No local degree bound, sparsity, or graph condition is used. In particular, a possible improving single-rank addition to an optimum must bridge two true runs of strictly positive widths. This is paper mathematics with a separate exact replay, not a Lean proof or global solution.

The zero-adjacent case cannot occur at an optimum because filling rank t adds isolated vertices and changes no existing primes. If exactly one neighbor is true, reflect so it is t+1. Let r=b−t−1 for its maximal run [t+1,b], v=n−t and M=|A|. The exact difference is M C(v,r+1)−C(v−1,r)|∂⁺A|. A rank-(t+1) upper anchor has at most t+1 neighbors in A, so vM≤(t+1)|∂⁺A|, with equality for a full-rank addition. This bounds the change by M/C(n,t) times the full change, nonpositive by optimality. These cases cover end ranks, including n=0,1 where applicable.

## Both adjacent runs, exactly one of width zero

After reflection assume the lower run is the singleton {t−1} and upper run [t+1,t+1+r] has r≥1. Write u=t,v=n−t, and denote by L and R their positive prime scores. The exact score of a full maximal run [a,b] is C(n,a)C(n−a,b−a). All contemplated rank transfers below leave other runs unchanged: rank t−2 is false or outside, and the outer rank above the right run remains false or outside.

First, shortening the upper run at its top would multiply R by r/(v−r). Optimality forces v≥2r. If r<u, dropping t−1 and filling t enlarges the upper run downward; its score multiplies by (u+1)/(r+1). Therefore
    R/L ≤ (r+1)/(u−r).
Dropping t+1 and filling t instead lengthens the lower run upward, its score multiplies by v+1, and shortens the upper run at its bottom, its score multiplies by r/(u+2). Thus
    v ≤ (R/L)(1−r/(u+2)).
Put s=u−r≥1. Combining gives
    v ≤ (r+1)(s+2)/(s(r+s+2)) ≤ 3(r+1)/(r+3).
The last bound follows from (s+2)/s≤3 and r+s+2≥r+3. For r=1 the upper bound is 3/2<2; for r≥2 it is <3≤2r. Both contradict v≥2r, proving r≥u. The shortening factors also cover r=1, since the shortened right run is then a singleton. Both expansions enter the formerly empty rank t while the opposite run is separated by the removed true rank, so no extra merger has been assumed.

Now fix any A and let h_Y count its neighbors above each (t−1)-anchor Y. A crossing face has min rank t−1 (because rank t−2 is unavailable), hence its rank-t set consists precisely of neighbors above one anchor. Put K=r+2. If 2≤h_Y<K there is exactly one crossing prime based at Y, using all its selected neighbors. If h_Y≥K there are C(h_Y,K) based at Y, using K chosen neighbors and reaching the outer rank of the upper run. There is no room to extend down, so this classification is exact. Let H=#{Y:h_Y≥2}. The old singleton-or-new-incident-edge score contribution of the lower anchor drops by exactly one iff h_Y≥2, since at degree zero the old singleton persists, at degree one its unique new edge replaces it, and at higher degree every such edge can grow to a crossing square. Thus the lower-side change is −H.

Each full K-neighbor star corresponds to K upper-side candidate primes invalidated by the crossing extension. An upper candidate begins at a rank-t set of u coordinates; any crossing extension makes one of these coordinates free downwards, so at most u different anchors can invalidate that candidate. Therefore the crossing gain minus upper-side candidate rejections is at most
    #{Y:2≤h_Y<K} + (1−K/u) Σ_Y C(h_Y,K) ≤ H
since K=r+2≥u. This pays for the entire crossing gain from the lower-side loss. The raw upper change is C(v−1,r)[v M/(r+1)−|∂⁺A|], which is nonpositive by vM≤(u+1)|∂⁺A| and r≥u. Hence the total change is nonpositive. Notice the multiplicity argument works even if many full stars overlap, and it needs no bound on h_Y.

## Both runs singleton

For a fixed lower or upper anchor of degree h there is exactly one singleton-or-new-incident-edge prime iff h≤1 and no such prime otherwise. A crossing prime is precisely a two-face, one for every induced Johnson edge in A. Its two distinct anchors allow charging half its count to each. Thus each occupied or empty anchor contributes
    φ(h)=C(h,2)/2−1_{h≥2}
to the score change after this charging.

If u,v≥2, the full possible anchor degrees are v+1 and u+1 respectively, both at least three. For any such maximum K_0, φ(K_0)/K_0≥0, and φ(h)/h=(h−1)/4−1/h increases for h≥2, while φ(1)=0. Consequently φ(h)≤h φ(K_0)/K_0 for all h≥0. Summing over lower and upper anchors gives a bound by M/C(n,t) times the exact change for full-rank addition: each side's total degree is proportional to M, and equality holds at full rank. This is nonpositive at a symmetric optimum. If u=1, there is a unique lower anchor of degree M, and upper anchors of sizes zero, one or two; exactly C(M,2) upper anchors have degree two. The total change simplifies to −1_{M≥2}, irrespective of the rest of the true profile. The case v=1 reflects. Both neighbors existing ensures u,v≥1, so these are all boundary cases.

## Verification boundary

See the companion deterministic replay: exact symmetric dynamic programming checks the feasible direction inequalities and their width implication, and literal ternary-cube subset transforms verify the score count in small dimensions. The proof above does not rely on replacing an unrestricted count by a sampled one. This is directly complementary to the degree-three and chordal proofs, which treat some two-positive-width bridges.
