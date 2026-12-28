# Compensation for deleting holes from a full balanced-margin rank belt

Status: rigorous paper theorems; not the unrestricted A109385 conjecture and not official stock Lean verification. In the n=a+d+p Boolean lattice take the full belt B of ranks a through a+d, with a,p≥d. Denote the full score by W=C(n,a+d)C(a+d,a), the number of its d-dimensional maximal boxes. Delete any H⊆B. For each old d-box Q, let m_Q=|H∩Q|. Define N=∑_Q m_Q and P=∑_Q C(m_Q,2).

## 1. General hole-pair compensation

Every prime of B\H survives in every old box containing it. If a particular local prime has i fixed ones, j fixed zeros and s=i+j fixed coordinates inside its d-box, distribute weight w=1/[C(a+i,i)C(p+j,j)]. There are exactly C(a+i,i)C(p+j,j) boxes containing the corresponding global prime (choose the forced rank-a lower endpoint from the global lower support, and the rank-(a+d) upper endpoint from the global upper support by adding outside coordinates). Thus p(B\H) is at most the sum of local weighted masses L_Q. For d=0 the statement is immediate, and the following local argument assumes d≥1.

In a box with m>0 holes the full cube is false, hence every prime has s≥1. For each of its s fixed directions, relaxing that direction exposes at least one hole; that hole lies just outside this face, matching all other fixed coordinates. Witness holes in different directions are distinct, because an outside vertex cannot match all fixed coordinates except for either of two different individual coordinates. For each hole and direction that witnesses a prime, charge w/s. Every prime receives total charge at least w.

Fix a hole y and direction r. Any charged prime contains y with coordinate r flipped; its fixed set contains r, and its fixed values are uniquely prescribed by that one vertex. Its fixed sets with r removed form an antichain of subsets of the remaining d−1 coordinates, since containment among fixed sets would imply reverse containment of two distinct prime faces. The Boolean LYM inequality follows by uniform random maximal chains in the (d−1)-set lattice: an s−1-subset appears with reciprocal weight 1/C(d−1,s−1), and a chain meets an antichain at most once. The charge has
    w/s ≤ (i!j!)/(s(d+1)^s)
        ≤ (s−1)!/(d+1)^s
        ≤ 1/[(d+1) C(d−1,s−1)].
The first inequality uses a,p≥d, the second uses C(s,i)≥1, and the third follows from the product of s−1 falling factors starting at d−1. Sum over this antichain, then d directions and m holes, to obtain L_Q≤ md/(d+1).

If m≥1, the elementary inequality m≤1+C(m,2) gives L_Q≤1−m/(d+1)+C(m,2). For m=0 the local full cube has mass 1, so the inequality also holds. Summing yields
    p(B\H) ≤ W − N/(d+1) + P.
In particular N≥(d+1)P is an exact sufficient condition for any deletion set, regardless of its size, and captures compensation between boxes with excess mass and boxes seeing a single hole. The bound is vacuous for many dense deletions; do not treat it as unrestricted.

## 2. Consequence for geometrically separated deletions

Set n=3d and a=p=d. A hole of rank d+k lies in R_k=C(d+k,k)C(2d−k,d−k) old boxes. The consecutive ratio is [(d+k+1)(d−k)]/[(k+1)(2d−k)]; it is ≥1 iff d−1−2k≥0, so the minimum is an endpoint R_0=R_d=C(2d,d). Hence N≥t*C(2d,d) for t=|H|.

Suppose the pairwise Hamming distance is at least s=ceil(6d/7). For two holes at distance e≤d, any containing old d-box chooses d−e extra variable coordinates, so their common box count is at most C(3d−e,d−e)≤C(3d−s,d−s). For e>d it is zero. Thus P≤C(t,2)C(3d−s,d−s). Hamming balls of radius h=floor((s−1)/2) about all holes are disjoint in the full 3d-cube, by the triangle inequality, giving t≤2^(3d)/∑_{j≤h}C(3d,j).

These imply N≥(d+1)P for all sufficiently large d. To see this without any numerical approximation, use the ordinary Stirling exponential estimates for binomial coefficients (rounding only changes o(d) terms). The base-2 log per d of the upper bound on t is at most 3(1−H₂(1/7))+o(1), where H₂(x)=−x log₂ x−(1−x)log₂(1−x). The log per d of C(3d−s,d−s) is (15/7)H₂(1/15)+o(1). Their sum E is less than 2, since 2^[7(E−2)] = 2^11*3^33*5^15/7^35 < 1; explicit numerator 347441285409720187500000000000 < denominator 378818692265664781682717625943. Meanwhile C(2d,d)≥4^d/(2d+1). The polynomial factors d+1 and 2d+1 cannot overcome the strict exponential difference. This is a genuinely unbounded-separation family, not just a bound on a fixed number of edited vertices.

## 3. Large deletions inside a small subcube

Alternatively suppose all deleted vertices lie in one coordinate subcube with at most E variable coordinates, where 3(E−1)≤d+1. In each old box with holes let e≤E count coordinates whose values vary among its actual holes. Every prime that fixes a common coordinate opposite the holes is exactly the corresponding codimension-one facet, because that entire facet contains no hole. A prime cannot fix a common coordinate in the same direction as the holes: relaxing that coordinate admits only a parallel piece free of holes, so it would not be maximal. All other primes leave all common coordinates free, and correspond exactly to primes avoiding the projected holes in the variable e-cube. In that residual cube every coordinate takes both values among the holes, so there is neither a full-cube prime nor a codimension-one prime. If e=0 or 1, the residual true set is empty.

The d−e obvious facets contribute at most (d−e)/(d+1). For the residual faces, choose one uniformly random t∈[0,1], choose an initial e-cube vertex with independent Bernoulli(t) coordinates conditional on t, then free coordinates in uniformly random order. A prescribed face with i one-bits and j zero-bits fixed, s=i+j, has probability
    (∫₀¹ t^i(1−t)^j dt)/C(e,s)
    = 1/[(s+1) C(s,i) C(e,s)].
The integral equals i!j!/(s+1)! by elementary integration by parts. The ratio of our reciprocal binomial weight to this probability is at most (s+1)(e)_s/(d+1)^s, where (e)_s is the falling product. For s≥2 this is ≤3e(e−1)/(d+1)^2: use (e)_s≤e(e−1)e^(s−2) and the successive ratio bound [(s+2)/(s+1)]e/(d+1)≤1. For e≥3 the hypothesis implies e/(d+1)≤1/2; e=2 has only s=2 (and e≤d). Since the primes form an antichain, the path hits at most one and total probability is ≤1. Thus residual mass ≤3e(e−1)/(d+1)^2≤e/(d+1). Every old box with holes therefore has total mass ≤d/(d+1), and the global belt cannot improve. This also works if only the local condition on e holds box by box; a common ambient subcube is just a sufficient way to get it.

## 4. Larger monotone deletion sets

A separate unconditional special case is deleting H = B∩U where U is a down-set in some fixed orientation (coordinates may be complemented) of the ambient Boolean lattice. Restricting U to any old box and to its free coordinates is an oriented down-set. When the local hole set is nonempty, the remaining truth set is an oriented upset not containing its lowest point, whose primes each fix only oriented-true directions and correspond exactly to its nonempty minimal true supports. These supports are an antichain. If support size is s, actual fixed ones/zeros i+j=s satisfy C(a+i,i)C(p+j,j)≥C(d+i,i)C(d+j,j)≥C(d+s,s). The latter holds because C(d+r,r)/C(d+r−1,r−1)=(d+r)/r decreases with r, so splitting a product of s ratios into lengths i,j only increases it. By Boolean LYM the local weighted sum is at most max_{s≥1} C(d,s)/C(d+s,s)=d/(d+1), since the successive ratio for this quotient is (d−s)/(d+s+1)<1. Empty remaining truth set contributes zero. Hence any such deletion set of any cardinality is stable in the balanced-margin belt.
