# Sharp arbitrary truncated tails for every cap k when n >= 3k+1

Scope: an exact **asymmetric** result for any truth set supported on the low Hamming ranks [0,k]. There is no signed-diamond, centered-key, or proximity-to-symmetric assumption. It yields a full upper bound for arbitrary tails around an intact balanced central band in every dimension, but neither supplies such a band for a general maximizer nor settles unrestricted H2. This replaces the earlier finite k<=6 and centered-key routes in the range n>=3k+1. The analysis below is a proof; the exact finite arithmetic and chain-structure replay are independent certificates. Do not call this proof fully Lean formalized.

## 1. Statement and exact incidence reduction

Let M_j=C(j,floor(j/2)), a=ceil(k/2)-1, and
  B_n(k)=C(n,k) M_k+B_n(a-1) for k>=0,
with a zero tail if a-1<0. Equivalently the next inclusive cap is ceil(k/2)-2. For any F supported on ranks at most k, and n>=3k+1, we prove primeCount(F)<=B_n(k), with equality attained by the greedy symmetric tail. The k=0 case is at most one. The k=1 case has at most n: if the empty vertex is missing each present singleton is prime; if it is present, the present singleton edges are maximal, and when no singleton is present its only prime is the empty vertex. n>=1 suffices for this base.

A face is an interval [A,C] in the Boolean lattice, with head C. For a k-set b, restrict F to 2^b. Let q_b count local primes with head b, and p_b(j) local primes with head rank j. Assume k>=2, r=ceil(k/2), a=r-1. For any global prime [A,C] with head rank j<=k, its restriction to each 2^b, b⊇C, is still a prime (a larger true cube there would also be larger and true globally). Each is seen C(n-j,k-j) times. Conversely a local prime with head b is global, since a strict extension beyond 2^b would have head rank >k and therefore cannot be true. The same-head true extensions are all inside 2^b. So the local inequality
  sum_(a<=j<k) p_b(j)/C(n-j,k-j) <= M_k-q_b                    (1)
pays for all global heads in [a,k-1] from global deficits in heads at k. All remaining global heads <a survive the truncation of F to ranks <a. This gives the one-step bound with that lower tail; then induction computes B_n(k) because n>=3k+1 continues to hold for the smaller cap. The bound is attained by the full true band [r,k] and an independent lower tail through r-2, with rank r-1 false. Prime counts add on separated rank intervals because a cube contains all intermediate ranks, and the band has C(n,k) C(k,r)=C(n,k) M_k prime faces.

## 2. Two-head inequality on a local cube, including a deleted fiber

Fix b, and a j-set c⊂b with a<=j<k. Let H=b\c, h=k-j. Put q=q_b and let p_c count local primes whose head is exactly c. We prove
  p_c <= [M_j/C(j,r-1)] (M_k-q).                               (2)
All denominators are positive by j>=r-1. Special case h=1: C(j,r-1)=M_j, so (2) reads q+p_c<=M_k.

Choose a uniformly random maximal chain X_0⊂...⊂X_j=c in the ordinary coordinates c. For each fixed special subset Y⊆H, its row threshold τ_Y is the least t such that [X_t,c] is entirely true in that row; use j+1 for no such index. Restricting the lower endpoint upwards keeps the interval true, so thresholds have the claimed interpretation. If a genuine local prime with head c is visible on this chain, it has ordinary bottom X_t with t=τ_empty: an earlier true position would relax one fixed true bit in the ordinary coordinates. For each special singleton {e}, τ_{e}>t, because otherwise freeing this fixed false bit in H while keeping ordinary endpoints produces a strictly larger true cube. Distinct ordinary bottoms of primes at c form an antichain, so at most one such lower prime is visible per chain. Its visibility weight is C(j,t)≤M_j. Every fixed rank-t bottom is visited with probability 1/C(j,t), so its expected weight is exactly 1.

For a top prime with head b, suppose its ordinary bottom X_t lies on the chosen chain and its special bottom is S⊆H. The special face is [S,H]. Set T(S)=max_{Y⊇S} τ_Y, so necessarily t=T(S) by possible ordinary relaxation if it were later. T is antitone on S. If two visible top primes have S⊊S', then T(S)>T(S'): equality would make the second face extend by releasing a special fixed true bit (indeed the whole face with special bottom S is already true at that ordinary bottom). For a fixed S at most one ordinary bottom contributes. Hence expand each visible top prime with ordinary rank t into ALL C(j,t) ordinary subsets of that rank paired with S. The resulting pairs form an actual antichain in B_h × B_j: comparability of distinct special bottoms would require ordinary ranks to increase when they strictly decrease. The number of pairs is its visibility weight. The expected total top weight is exactly q. For any chain, the ordinary Sperner bound on the combined k-cube bounds the top weight by M_k.

On a chain where a head-c prime appears and h≥2, choose a special row Y attaining the maximum τ over all rows. It can be chosen nonempty (all singleton thresholds are strictly above the empty-row threshold). Choose e∈Y. Then T({e})=T(empty). No top prime can have special bottom exactly {e}, as it would be extensible if its ordinary position equals this common threshold; if the threshold is absent, there is no such prime anyway. Thus the expanded antichain in this event avoids the entire fiber whose special member is {e}. Importantly, the singleton e may depend on the ordinary chain; the same width bound applies to every choice.

For h≥2, (B_h minus a given rank-one singleton) × B_j has Sperner width exactly
  M_k-C(j,r-1).
Here is a constructive proof. A symmetric chain decomposition of Boolean lattices follows by induction from the corresponding product-of-two-chains construction: peel the chain across the bottom row and up the far column, and recurse on the remaining rectangle, whose start and end rank sum is unchanged. Therefore multiplying any two saturated chains yields symmetric chains centered at the sum of their centers. In a symmetric chain decomposition of B_h the chain containing rank zero meets exactly one rank-one vertex. Permute coordinates so it is not the singleton to be removed (h≥2). The selected singleton is then the bottom of a rank-one-to-rank-(h-1) chain. Removing it either deletes a singleton chain or shifts the surviving chain's center from h/2 to (h+1)/2. Product with a symmetric chain decomposition of B_j yields chains centered at k/2 or (k+1)/2. If k is even, both types meet r=k/2 (a half-integer-centered chain contains both adjacent integer ranks); if k is odd, both types meet r=(k+1)/2. Each chain meets it exactly once. The width is therefore at most, and by the layer itself equal to, the rank-r size with that singleton fiber removed, namely M_k-C(j,r-1).

For h=1, on the lower-prime-visible event τ_empty=t<τ_{singleton}. There is no top prime with special bottom singleton, because the span has the same threshold τ_{singleton}. The two possible visibility weights for top plus lower lie on two distinct ordinary ranks (or the top score is zero when the threshold is absent). Their sum is at most the two largest coefficients C(j,·), whose sum is M_k by binomial unimodality and Pascal with k=j+1. Off this event, the top alone is at most M_k. Taking expectation proves (2) for h=1. For h≥2 let P be the probability of the lower-visible event. The upper-score deficit is at least P C(j,r-1) and the lower score is at most P M_j. Expectations prove (2) exactly.

## 3. Exact summation for n>=3k+1

Sum (2) over the C(k,j) distinct heads c at rank j. Put h=k-j, N=n-k, a=r-1, H=k-a. The weighted coefficient multiplying (M_k-q_b) in (1) is bounded by
  sum_{h=1}^H A_h,    A_h = C(k,h) M_(k-h) / (C(N+h,h) C(k-h,a)).
This sum only decreases with N, so take N=2k+1. Since a is a central rank of the (k-1)-cube, A_1=k/(2k+2). For j=k-h,
  A_(h+1)/A_h = ceil(j/2) j / [(3k-j+2)(j-a)]                  (h<H).
To check it, cancel the first two binomial factors in the ratio, use j M_(j-1)/M_j=ceil(j/2), and use C(j,a)/C(j-1,a)=j/(j-a). These are exact identities, including the parity-sensitive central coefficient ratio.

Let beta_1=A_1, and at each step use the upper ratio
  R_h=j(j+1)/[2(3k-j+2)(j-a)]
to define beta_(h+1). Then A_h<=beta_h. For 4h<=k, R_h<=1/2: using a<=(k-1)/2 it is enough that
  (2k+h+2)(k-2h+1) - 2(k-h)(k-h+1)
    = h(k-4h)+2k-h+2 >= 0.
Hence for m=floor(k/4)+1, beta_m<=2^(-m) and the first m terms have sum at most 2A_1=k/(k+1) (when k>=64, m lies inside the range).

The sequence beta is nonincreasing and then nondecreasing, possibly with one of the two pieces empty. Indeed R_h<=1 iff Q(j)=2(3k-j+2)(j-a)-j(j+1)>=0. Q is a concave quadratic, so its nonnegative region is an interval; the initial j=k-1 is in it (the half-ratio test), and the successive j decrease. The tail beta terms from m through H are therefore at most max(beta_m,beta_H). The total envelope inflation at H compared to A_H is at most
  product_{j=a+1}^{k-1} (j+1)/j = k/(a+1)<=2
because (j+1)/(2 ceil(j/2))<= (j+1)/j. At the endpoint j=a,
  A_H = [C(k,H)/C(2k+1+H,H)] M_a
      <= (3/8)^H 2^a <= (3/4)^H.
For the first bound, express the binomial ratio as product (k-i)/(2k+2+i) and bound the numerator factors by their arithmetic-mean product. Their mean k-(H-1)/2<= (3k+1)/4, the denominator factors are all >=2k+2, and H>=a. Thus beta_H<=2(3/4)^H <= 2(3/4)^floor(k/2).

For k>=64, the total tail after the first m terms is at most
  k [2^(-m)+2(3/4)^floor(k/2)] < 1/(k+1).
The four base values k=64,65,66,67 are exact rational inequalities in the accompanying replay. Under k→k+4 the bracket decreases by at least a factor 9/16, and the normalizing factor k(k+1) grows by (k+4)(k+5)/(k(k+1)); their product factor is <=1 since 9(k+4)(k+5)<=16k(k+1) for k>=64. This proves the infinite tail comparison. For 2<=k<64 the accompanying program checks the sum of the defining binomial fractions exactly as a rational, not by floating point or using the envelope. Therefore sum A_h<1 in every dimension, proving (1).

## 4. Consequence for arbitrary tails around an intact balanced band

Suppose in some fixed orientation F contains every vertex in the balanced middle rank interval [a0,b0], contains none in the adjacent ranks a0-1 and b0+1 where these ranks exist, and is arbitrary elsewhere. Here w=floor(n/3), a0=floor((n+1)/3), n-b0=floor((n+2)/3) or the reflected choice, and b0-a0=w. Each prime cube lies entirely in the middle or one tail, because a cube realizes all intermediate ranks of its endpoints and cannot hit either false separating layer. The central contribution is its exact multinomial face count; the two tails are supported through a0-2 and n-b0-2 after reflecting the right tail. For any nonnegative such cap k, n>=3k+1 follows from a0,n-b0<=ceil(n/3). Applying the theorem to both tails gives the full symmetric bound in every n>=3, without assuming either tail symmetric or near an optimal profile. This does not assert that every high-scoring binate truth set contains such a middle band. Prior exact symmetric benchmark and existing weighted incidence tools are used; no priority claim is made.
