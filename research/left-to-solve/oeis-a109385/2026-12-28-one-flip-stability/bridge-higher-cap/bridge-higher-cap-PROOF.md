# A higher-degree criterion for safe bridge-rank additions

Notation is as in the companion triangle-free addition proof. The two adjacent true runs are [a,t−1], [t+1,b], of widths ℓ=t−1−a, r=b−t−1. Set u=t, v=n−t, c=C(u−1,ℓ), d=C(v−1,r), M=|A|. Add any family A of t-sets. Suppose the lower and upper neighbor degrees are at most K≥2:
    |{X∈A:L⊆X}|≤K for every |L|=t−1,
    |{X∈A:X⊆U}|≤K for every |U|=t+1.
This is local and does not bound M. In particular it accepts arbitrarily many Johnson triangles for K≥3. Let E be the number of induced Johnson edges in A.

For 1≤p≤min(ℓ+1,K−1), 1≤q≤min(r+1,K−1), define
    B(p,q,K)=C(K−2,p−1) C(K−2,q−1) / [p q C(p+q,p)].
The prime-count change is at most
    Δ ≤ −M[u c(1/K−1/(ℓ+1))+v d(1/K−1/(r+1))]
         + 2 E Σ_{p,q} B(p,q,K),                            (1)
and 2E≤M(K−1)min(u,v). Thus (1) is a completely explicit sufficient comparison for any rank-symmetric starting state. At a symmetric optimum it gives each of the following convenient unconditional regimes:
    min(ℓ,r) ≥ K−1 and max(ℓ,r) ≥ K+1 for every K≥2;
    min(ℓ,r) ≥ K−1 and max(ℓ,r) ≥ K for K≥10;
    min(ℓ,r) ≥ K for K≥8.
In each case Δ≤0.
This is partial one-rank stability, not the global conjecture. No computer calculation is needed for (1) or (2).

## Proof of the incidence criterion

Old primes can disappear only in the two neighboring runs. As before, their losses are exactly c|∂⁻A| and d|∂⁺A|, since immediate relaxation toward rank t adds exactly a unique new endpoint and any old maximal face outside the two runs has no rank-t immediate extension. Every selected t-set has u lower neighbors and v upper neighbors, so under the cap the two shadows have sizes at least uM/K and vM/K. New primes with rank t as endpoint number at most M C(u,ℓ+1)+M C(v,r+1); any endpoint candidate not stretching through the corresponding whole run is not prime, and allowing extra cross extensions can only reduce the count.

For X∈A, form a bipartite swap graph G_X on X and its complement, with i∈X joined to j∉X iff X−{i}+{j}∈A. Every left degree is ≤K−1 because its neighbors and X share a common rank-(t−1) subset. The right cap follows from a common rank-(t+1) superset. The sum over X of the edge count of G_X is exactly 2E, and each G_X has at most (K−1)min(u,v) edges.

Consider any crossing true face [L,U] with |L|=t−p, |U|=t+q. It has precisely C(p+q,p) rank-t vertices X. For each such X, the removed coordinates I=X\L (size p) and added coordinates J=U\X (size q) form a complete bipartite graph in G_X: every one-step cross-swap remains a rank-t vertex in the true face. In particular p,q≤K−1. The two neighboring true runs impose the other caps p≤ℓ+1 and q≤r+1. For a fixed X with a distinguished swap edge (i,j), there are at most C(K−2,p−1) C(K−2,q−1) possible ordered pairs of coordinate sets (I,J) extending the edge, obtained by choosing further vertices of I among the other neighbors of j and further vertices of J among the other neighbors of i. For each completed (I,J), X determines the face uniquely. Conversely a true face of this shape marks p q distinguished swap edges at every one of its C(p+q,p) eligible X vertices. This bounds its total multiplicity by 2E B(p,q,K). Summation over p,q bounds all crossing true faces, hence their maximal subfamily, without disjointness assumptions across shapes. The other terms give (1).

## The integral and the sharper thresholds

For the sum over all 1≤p,q≤K−1, use the elementary beta integral
    1/[p q C(p+q,p)]
      = ∫_{x,y≥0, x+y≤1} x^(p−1) y^(q−1) dx dy.
Integrate first over y and apply one-variable repeated integration by parts, obtaining (p−1)!(q−1)!/(p+q)!. The finite binomial theorem therefore gives the full charge multiplier
    Y_K := (K−1) Σ B(p,q,K)
         = (K−1) ∫_{x,y≥0, x+y≤1} [ (1+x)(1+y) ]^(K−2) dx dy.
The integrand's base is at most (1+(x+y)/2)^2≤9/4, by (x−y)^2≥0. Hence
    Y_(K+1)/Y_K ≤ (9/4) K/(K−1).
Equation (1) is bounded above by
    −M[u c(1/K−1/(ℓ+1))+v d(1/K−1/(r+1))]
       + M min(u,v) Y_K.

At a symmetric optimum the run cap gives u≥2ℓ and v≥2r, as in the companion note. If both widths are ≥K−1, each bracketed loss coefficient is nonnegative. For a side of width ≥K, its coefficient is at least
    X_K := C(2K−1,K)/[K(K+1)].
For width ≥K+1, it is at least
    Z_K := 2 C(2K+1,K+1)/[K(K+2)].
These follow by monotonicity of C(2w−1,w) in w and of 1/K−1/(w+1) when w≥K. Their exact successive ratios are
    X_(K+1)/X_K = 2K(2K+1)/[(K+1)(K+2)],
    Z_(K+1)/Z_K = 2K(2K+3)/[(K+1)(K+3)].
Both are at least (9/4)K/(K−1) for K≥6. Cross-multiplying reduces the first to 7K²−35K−26≥0 and the second to 7K²−28K−51≥0. Each polynomial is positive at K=6 and increasing thereafter.

The following rational small checks then suffice:
    K             2         3         4         5           6
    Y_K          1/2       7/4      283/60   3237/280   11377/420
    Z_K          20/8      70/15    252/24    924/35    3432/48.
They show Z_K≥Y_K for K=2..6 and hence every K≥2. At K=10, X_10=92378/110 > Y_10=304094371/437580, and at K=8, 2 X_8=2·6435/72 > Y_8=1118885/8008; both propagate by the same ratio. The rational Y values come directly from their finite two-index sums. Thus a single sufficiently long side pays for min(u,v)Y_K in the first two regimes, while the combined two terms pay in the third.

This criterion counts possible crossing true faces rather than relying on absence of any squares or a choice of orientation. It does not assume the full-cube weighted half-Lubell inequality, which remains a separate result.

