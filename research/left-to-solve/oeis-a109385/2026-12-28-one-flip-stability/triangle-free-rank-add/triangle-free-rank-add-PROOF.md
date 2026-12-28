# Arbitrarily many triangle-free additions in one rank

This is an exact prime-count stability theorem in a new restricted neighborhood, not a full proof of Knuth's symmetric-maximizer conjecture. The truth sets in the starting state are rank-symmetric. In the two-run bridge case they need not remain order-convex after the additions; the argument below counts interactions directly.

Let F be a rank-symmetric truth set on {0,1}^n, represent vertices as subsets of [n], and let t be a false rank. Let A be any subset of rank t, and replace F by F∪A. A complete rank interval [a,b] of true ranks contributes all subcubes [L,U] with |L|=a, |U|=b, L⊆U; here [L,U] means {X:L⊆X⊆U}. If F is prime-count optimal among symmetric truth sets and A induces no triangle in the Johnson graph J(n,t), then
    prime_count(F∪A) ≤ prime_count(F).
There is no restriction on |A|. When t has only one adjacent true rank, the same conclusion holds for arbitrary A, with a strict interpolation inequality.

## 1. One-sided additions: exact shadow formula and optimality for arbitrary A

Suppose t+1 is true in the run [t+1,b], and t−1 is false or out of range. Every new prime is [X,U] with X∈A and |U|=b: it cannot go below rank t, each minimum X is the unique rank-t vertex of this face, extending upwards as far as b remains true, and rank b+1 is unavailable. Every old loss is a face of the run [t+1,b] whose minimum is in the upper shadow ∂⁺A (rank t+1 sets containing an A vertex). A downward one-literal extension adds just one rank-t vertex, and no other old true run has an affected neighboring rank. Thus, for d=b−t−1,
    prime_count(F∪A)−prime_count(F)
       = |A| C(n−t,d+1) − |∂⁺A| C(n−t−1,d).
The exact incidence bound (n−t)|A|≤(t+1)|∂⁺A| gives
    prime_count(F∪A)
      ≤ (1−λ) prime_count(F)+λ prime_count(F∪rank_t),
    λ=|A|/C(n,t).
Indeed for all of rank t incidence is equality; both the gain term and the bound on the loss term are linear in |A|. For 0<|A|<C(n,t) the shadow bound is strict: equality would require every upper-shadow vertex to have all its rank-t subsets in A, closing A under every one-element exchange, but J(n,t) is connected. For singleton-sized ranks there is no proper nonempty intermediate A. The reflected argument holds when only t−1 is true. If neither neighbor is true, every added vertex is an isolated new prime, so a symmetric optimizer cannot have such a false rank.

## 2. Two-sided bridge: exact interaction formula for triangle-free A

Suppose the adjacent true runs are [a,t−1] and [t+1,b]. Write ℓ=t−1−a, r=b−t−1, u=t, v=n−t, c=C(u−1,ℓ), d=C(v−1,r), M=|A|, and E=the number of induced Johnson edges in A.

For a rank-(t−1) set Y, the members of A containing Y form a clique; for a rank-(t+1) set Z, the members of A contained in Z also form a clique. Each has size at most two. An induced edge {X,X'} has precisely one such lower set (the intersection) and one upper set (the union). Distinct edges cannot use the same lower or upper set because that would put at least three A vertices at the same anchor. It follows by exact incidence counting that the two shadows have sizes
    |∂⁻A|=uM−E,  |∂⁺A|=vM−E,
and 2E≤min(u,v)M.

Old primes from the lower run are lost iff their top is in ∂⁻A, contributing c(uM−E) losses (the only possible new one-literal extension is upward to a rank-t top). Upper losses are d(vM−E) by reflection. Outside these neighboring runs the old primes are unaffected.

A true face crossing t has min rank t−p and max rank t+q with p,q≥1. Its rank-t slice comprises all p-subsets of the p+q free coordinates. If p+q≥3 this slice contains a Johnson triangle. If q≥2 fix p−1 coordinates and vary one of at least three remaining coordinates. If q=1, p≥2, vary the omitted coordinate among three choices. Therefore a true crossing face has p=q=1 and corresponds exactly to a Johnson edge in A. Every such two-face is prime since all possible immediate extensions would still cross t and would have dimension at least three. There are E.

A new prime not crossing the rank must have A vertex X as maximum or as minimum. Potential lower-side primes are all [L,X] for |L|=a, giving M C(u,ℓ+1); a higher lower endpoint never gives a prime, since downward extension within the full lower run is true. A lower-side candidate is not prime iff it extends to a crossing face (going down would encounter false rank a−1, and rank t is already its max). When ℓ≥1 this is impossible, as the extension would have dimension≥3. When ℓ=0 it occurs iff the rank-(t−1) lower endpoint has two A neighbors, and then exactly its two edges stop being prime. The lost potential lower candidates are exactly 2E if ℓ=0 and zero otherwise. The upper argument is reflected.

Combining the disjoint categories gives the exact change
    Δ = −M[u·ℓ c/(ℓ+1)+v·r d/(r+1)]
        + E[c+d+1−2·1_(ℓ=0)−2·1_(r=0)].
The identity uses C(u,ℓ+1)=u c/(ℓ+1) and its upper analog; the underlying count is entirely integral. The face categories did not assume optimality.

## 3. Payback for symmetric optima

If ℓ=r=0, Δ=−E. If ℓ=0<r, the coefficient of E is d, and E≤vM/2≤v r M/(r+1); this gives Δ≤0. The r=0<ℓ case is reflected.

Let ℓ,r≥1. Rewrite
    Δ = E − c(uM−2E)/2 − d(vM−2E)/2
          − M[u(ℓ−1)c/(2(ℓ+1))+v(r−1)d/(2(r+1))].
All subtracted terms are nonnegative. The run-cap condition for a symmetric optimizer is width ≤ lower margin+1 and width ≤ upper margin+1. This follows independently by shortening the appropriate edge of the symmetric run: moving its bottom up one replaces its shape multiplicity by a factor width/(lower margin+1); moving its top down gives the upper analog. Either operation leaves other true runs untouched. Applied to the lower run, ℓ≤a+1=u−ℓ; hence u≥2ℓ. Applied to the upper side by reflection, v≥2r.

If ℓ≥2, then c=C(u−1,ℓ)≥C(2ℓ−1,ℓ)≥ℓ+1, so (ℓ−1)c/(ℓ+1)≥1. Its edge-margin subtraction alone is ≥uM/2≥E. Similarly if r≥2. Remains ℓ=r=1. If u≠v, let k=max(u,v), m=min(u,v). The larger side has its c or d equal to k−1; its first subtraction is at least (k−1)(k−m)M/2≥mM/2≥E.

Finally, the centered case ℓ=r=1 and u=v=t has the two runs [t−2,t−1] and [t+1,t+2], with t≥2. For t≥4, filling rank t merges these runs and multiplies their combined contribution by (t+1)t(t−1)/48>1, leaving all other runs unchanged. The baseline is not optimal. For t=2 the baseline count is 8 and symmetric truth ranks {0,2,3} give 13; for t=3 the baseline count is 60 and symmetric run [2,4] alone gives 90. In these small dimensions the neighboring inactive ranks leave no other runs. This exhausts the possible optimizer cases.

The centered arithmetic exception is necessary without optimality: let A consist of all sets choosing one coordinate from each of t disjoint pairs. The 2^t sets have an induced t-dimensional hypercube as their Johnson graph, hence are triangle-free and have E=t·2^(t−1). With these centered width-one runs, the exact gain is t·2^(t−1)>0. This is not a counterexample to the conjecture: that starting truth set is not a symmetric optimum, as shown above.

Independence extends to several edited ranks if unchanged false ranks separate their affected run neighborhoods. A face meets every rank between its minimum and maximum, so no old or new prime can pass a permanently false rank. An immediate extension across such a barrier is always false, before and after all edits. Thus the local score changes add, and the same nonincrease follows for isolated chambers with at most one edited false rank each.

The independent replay computes prime counts directly from ternary faces and checks the exact formula, one-sided interpolation, optimizer bound and the centered example. It is not a substitute for the preceding proof.

