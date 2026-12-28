# The sharp strict gap below half-Lubell

Let H be the nonempty hole set of a proper truth set in the n-cube, n≥1. Let W_n be the weighted prime count Σ_q 1/[2^s C(n,s)], where s is the number of fixed coordinates, and D_n=1−2 W_n. The preceding half-Lubell proof classifies D_n=0 as a singleton H, an antipodal pair for n≥2, or one parity class. Here we prove:

* If D_n>0 then D_n≥2^(1−n), equivalently W_n≤1/2−2^(−n). Equality at the gap is attained in every n by taking H to be one parity class and one additional vertex of the other parity. The remaining truth vertices are isolated and number 2^(n−1)−1.
* For n≥5 the sharp-gap examples are exactly these parity classes plus one hole. The proof of this additional classification uses the supplied exact finite certificate for the n=4 and n=5 transitions. The gap inequality itself is purely analytic, including all small dimensions.

These are results about normalized Lubell weight, not the unrestricted maximum-count conjecture, and there is no publication-priority claim.

## 1. Exact cofactor recurrence

For an order of coordinates, the sum of the vertex masses of its prefix primes is at most 1/2; averaging over orders gives W_n. Condition this average on the first coordinate i. Let F_b (b=0,1) be the two truth cofactors, m=n−1. If one cofactor is the whole m-cube, the corresponding facet is prime because H is nonempty; that facet’s parent is the whole n-cube, so the conditional deficit D_i=0. This includes the case that the other cofactor is empty.

If both cofactors are proper, no facet is a prefix prime at the first split. A prefix prime in side b is exactly a prefix prime q of F_b that is not an implicant of F_(1−b). In fact, freeing any of q's inherited fixed literals is obstructed already in F_b, while freeing the first split bit is obstructed iff q is not entirely true in the opposite side. If a cofactor is empty, it has no primes and contributes zero by the same rule. Thus with
    X_i = Σ_{b=0,1} Σ_{q prime of F_b, q ⊆ F_(1−b)} 1/[2^s C(m,s)]
we have the exact conditional deficit
    D_i = (D_m(F_0)+D_m(F_1))/2 + X_i,
    D_n = (1/n) Σ_i D_i.
Each summand is nonnegative. A term of X_i is present iff the corresponding prime misses all holes of the opposite side after identifying the two coordinate hyperplanes.

## 2. Constant coordinates on the hole set

If H is contained in one side of some coordinate, isolate all n−m constant coordinates. Write H={a}×H' under this split, with H' nonempty in the remaining m-cube. If m=0 the hole set is a singleton and D_n=0. Otherwise the primes of F are the n−m opposite-coordinate facets and the free lifts of the primes of the proper truth cofactor F'=cube_m\H'. To see exhaustiveness, a face with a fixed value opposite a constant hole-coordinate lies in that facet, so is prime only if it equals the facet. For any other true face, its projection to the varying coordinates misses H': its constant coordinates can be chosen equal to a, since none oppose a. Thus freeing all of them preserves implication, and the face is prime iff the lower projection is prime.

For s≥1,
    C(m,s)/C(n,s) ≤ m/n
by the product of s falling-factorial ratios. Hence D_n≥(m/n)D_m(F'). If the lower deficit is positive, induction gives
    D_n ≥ (m/n) 2^(1−m) ≥ 2^(1−n),
because m 2^(n−m)≥n for m≥1. This last inequality is strict when n≥3 and 1≤m<n: m 2^k ≥ m(1+k)≥m+k for k≥1, with equality here only if k=m=1. If the lower deficit is zero, H' cannot be a singleton, because every retained coordinate genuinely varies. When m=1 this rules out lower equality entirely: the only zero-deficit hole sets in the 1-cube are the singletons. When m≥2 the only remaining classes are an antipodal pair or a parity class. Their primes have a single codimension s≥2 (respectively s=2 and s=m; these coincide when m=2). Therefore
    D_n = m/n − C(m,s)/C(n,s)
        ≥ m/n − m(m−1)/(n(n−1))
        = m(n−m)/(n(n−1)) ≥ 1/n ≥ 2^(1−n).
The next-to-last inequality follows from m(n−m)≥n−1 for 1≤m<n. The last inequality is strict for n≥3. Thus no constant-coordinate example attains the sharp positive gap in n≥3.

## 3. Every coordinate varies: the cofactor equality pairs

The n=1 case is immediate: a singleton H is equality; the whole cube H gives D_1=1. In n=2 the four singleton holes and two antipodal hole pairs have D_2=0; adjacent hole pairs and three-hole sets have W_2=1/4, and four holes give W_2=0. This starts induction at n=3. Assume all coordinates vary on H, and H is not a zero-deficit equality case. Then each side has a hole, so both cofactors are proper. If either cofactor has positive deficit, induction gives D_i≥2^(1−n); strictly more if both are positive or if X_i>0 in the one-positive case.

It remains to show X_i≥2^(−m) for both cofactors of zero deficit. Here m≥2 and the types of their hole sets are S (one vertex), A (antipodal pair), and P (one parity class). When m=2, A=P so use only S and P. Exactly inspect the following cases:

* S–S: if the two vertices are complements, H would be a full-cube antipodal pair, excluded. Otherwise they agree on some coordinate. The two opposite facets for this coordinate, one per side, are true across the split. They contribute 1/m>2^(−m).
* S–A (m≥3): a single hole in the S side cannot hit both disjoint prime faces of A corresponding to the same unordered coordinate pair. At least one from every pair contributes, total at least 1/4>2^(−m).
* S–P: the P side has 2^(m−1) true singleton primes, at most one of which meets the single S hole. So at least 2^(m−1)−1 contribute. For m=2 this is at least 2^(−m) in total; for m≥3 it is strictly larger.
* A–A (m≥3): choose representatives u,v of their antipodal pairs. The m≥3 bits of u xor v cannot all be pairwise different, so some two bits coincide. The two A-prime assignments on that pair each differ from u in exactly one of the two coordinates. Neither assignment is attained by either of the two opposite holes (whose two coordinates differ from u in zero or two places). Both contribute, for a total at least 1/[m(m−1)]>2^(−m). The strict inequality follows from 2^3>3·2 and 2(m−1)≥m+1 for m≥3.
* A–P (m≥3): at most two of the 2^(m−1) true singleton primes of P meet the opposite A holes; at least two contribute, strictly more than 2^(−m).
* P–P: opposite parities on the two sides would form one full-cube parity class H, excluded. Equal parities have all true singleton primes shared, mass 1 in total.

For m≥3 all nonzero both-equality cases give strict D_i>2^(−m). When m=2, the possibly non-strict S–P lower bound above is sufficient. Thus for a non-equality H every coordinate in this no-constant case gives D_i≥2^(1−n), proving the sharp gap after averaging. The parity-plus-hole examples show sharpness directly, independent of the recurrence.

## 4. Classifying sharp-gap cases for n≥5

For n≥4, the previous proof shows that an H attaining D_n=2^(1−n) has no constant coordinate and, on *every* coordinate, exactly one cofactor of deficit zero and one of deficit 2^(2−n), with X_i=0. This follows because every D_i is at least the target, both-positive or both-equality cases are strict when m≥3, and a positive X_i is also strict when one cofactor is positive. Thus for n=5 it suffices to inspect a finite set of cofactor pairs on coordinate 0, complete by this necessary condition: enumerate all 2^16 truth tables in dimension 4, select the 26 zero-deficit and 32 minimal-positive-deficit tables, and join each pair in both orders. Exact ternary-face evaluation of the resulting 1,664 distinct tables in dimension 5 leaves exactly 32 sharp-gap cases, all parity-plus-one-hole. The companion replay performs this calculation from first principles.

Now induct n≥6. On any fixed coordinate the strict cofactor is, by induction, a parity class plus one additional hole. For any other coordinate j, both sides of this strict cofactor contain at least 2^(n−3) holes. Therefore the zero-deficit cofactor for j also contains at least this many holes, by taking its intersection with the strict cofactor on the fixed first coordinate. This number exceeds two, so the zero-deficit cofactor for every such j must be of parity type P. Any two zero-deficit sides for different coordinates intersect in a codimension-two coordinate face. If one is parity, that intersection contains exactly 2^(n−3) holes; a singleton or antipodal pair on the other side could have at most one in that intersection. Thus the zero-deficit cofactor for the first coordinate must also be parity.

Independently flip coordinates to make each good side x_i=0. These flips preserve primes, codimensions, and full-cube parity classes up to exchange. The parity labels on the good sides must agree, because on their pairwise intersections the two induced parity classes would otherwise be disjoint and nonempty. Thus H matches a full-cube parity class on every vertex other than the unique all-ones vertex, outside all good sides. If H is not that parity class, it must be either that parity plus the missing extra vertex or parity minus that vertex. The minus case is impossible: in any good side, the true singleton vertex with the same other bits as the all-ones vertex is a prime; its corresponding vertex in the opposite side is now true because the hole was removed. This gives X_i>0. Therefore only parity plus one additional hole remains.

The replay also independently verifies the cofactor recurrence and gap for all truth tables through n=4, performs the exhaustive filtered n=5 transition, and checks structured/seeded wider samples. No such finite assertion is used in §§1–3.

