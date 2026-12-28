# Asymptotic exact optimum with logarithmically many distinguished coordinates

Scope: a restricted A109385 result. This is a paper theorem, not a Lean
result or an official verdict. It does not settle unrestricted H2.
This stronger version supersedes the α<1/3 version: the central
difference proof now uses a relative remainder rather than independent
per-face absolute remainders.

Let n tend to infinity and let k=k(n) be a nonnegative integer with
k·3^k=o(n). Distinguish k of the n cube coordinates. The theorem below
holds for all sufficiently large members of any such family. In
particular it is uniform for k≤α log_3 n for each fixed 0<α<1.
Suppose that upon fixing those k coordinates arbitrarily, the cofactor
on the remaining m=n−k coordinates depends only on their Hamming rank.
The 2^k rank profiles are completely independent. Then the prime
count is at most S(n), the optimum for fully symmetric functions, with
equality exactly when the function becomes a symmetric optimum after
negating some of the distinguished coordinates. In particular this
applies for every fixed k once n is large. The case k=0 is immediate.
There is no claim of an effective small cutoff, or of this property
when k grows arbitrarily fast with n.

We use the previously proved sharp arbitrary low-support theorem:
when n≥3h+1, the largest prime count of any truth table supported on
ranks ≤h is B_n(h), attained by a symmetric profile. Its equality
classification (proved in the one-coordinate result using the strict
deficit coefficient and the connected middle-layer inclusion graph)
says every optimizer of this isolated tail is symmetric. Put B_n(h)=0
for h<0.

## 1. Decomposition by the special face

Identify each special vertex with a subset of the k distinguished
coordinates. For a special face Q=[u,v], let f_Q be the intersection
(pointwise AND) of the ordinary rank profiles for all vertices in Q.
Write W_m(l,h)=m!/[l!(h−l)!(m−h)!], and M_m=max W_m, the coefficient
of a balanced triple (three parts differ by at most one).

Every full prime with special part Q projects to an ordinary prime of
f_Q. A maximal true rank run I=[l,h] of f_Q supplies all W_m(l,h)
ordinary primes with endpoints at its two extreme ranks. This entire
run is suppressed in the score for Q iff an immediate strictly larger
special face P⊃Q has f_P true on I. Indeed extending the special face
does not change the ordinary face, and its ordinary vertices realize
every rank of I. A nonmaximal ordinary face is not prime anyway, and an
extension in any coordinate is enough to exclude a proposed prime.
This proves exact additivity over Q and over its unsuppressed runs.
There are K=3^k choices of Q.

Put μ=floor(m/2). For each Q no more than one run contains μ. The
total contribution of its other runs is at most 6T_m(μ), where

    T_m(h)=binom(m,h) binom(h,floor(h/2)).

Indeed an interval avoiding μ ends on one side or, after reflection,
ends on the other at rank ≤μ; each possible end contributes at most
T_m(h). For h≤μ the downward ratios are ≤2/3 (the central binomial
ratio is 1/2 at even h, ≤2/3 at odd h≥3, and the combined ratio
at h=1 is 1/m). Sum a geometric series for each side.

Uniformly in m, T_m(floor(m/2))/M_m=O(ρ^m) for some absolute ρ<1.
For an exact proof, compare m→m+6. The three factorial arguments of
T_m(floor(m/2)) increment by 3,1,2 (in either order for the last
two) and are asymptotic to m/2,m/4,m/4. Each balanced argument of
M_m increases by 2 and is asymptotic to m/3. The factorial ratio
along each of the finitely many residues tends to 512/729<1, proving
geometric decay. Thus the total tail over all K faces is

    O(K ρ^m M_m) = o(M_m/m)

uniformly along any family with k·3^k=o(n), since then K=o(n) and m∼n.

## 2. Near-best scores force every centered type and bounded deviations

Restrict attention to a function with P(F)≥M_n, since S(n)≥M_n. The
ratio M_{j+1}/M_j equals (j+1)/(floor(j/3)+1) and lies in
[3(1−2/(j+1)),3]: adding to a smallest component gives the next
balanced triple. By multiplying and using the elementary bound
product(1−e_i)≥1−sum(e_i),

    M_n/M_m ≥ K(1−2k/(m+1)).

Consequently, the sum of all contributing median runs, each of weight
at most M_m, has total deficit ≤3Kk M_m/m for all sufficiently
large n; here k≥1 and the just-proved exponential tails are much
smaller than Kk M_m/m. Since Kk/m→0, all K such runs exist and
contribute, and each of their ordinary multinomial shapes has

    W_m/M_m ≥ 1−3Kk/m.

Their shape components all differ from m/3 by O(sqrt(Kk)) with an
absolute implicit constant. To see this, let R be the maximum minus
the minimum of the three components. If R≥8, perform floor(R/4)
balancing unit moves, always from a maximal q to a minimal p.
The current range is at least R/2: a move decreases range by no
more than two. The logarithmic increase at each step is

    log(q/(p+1)) ≥ (q−p−1)/q ≥ 3R/(8m).

There are at least R/8 such steps. Hence
log(M_m/W_m)≥3R²/(64m). But the displayed near-best ratio gives
log(M_m/W_m)≤6Kk/m for large n since −log(1−e)≤2e when e≤1/2.
Thus R²≤128Kk; for R<8 this bound holds as well.

## 3. All essential special faces force one common orientation

For a special vertex s, its ordinary median run is [L_s,H_s].
The median run for special face Q is exactly

    I_Q=[max_{s∈Q} L_s, min_{s∈Q} H_s],

because the constituent runs contain their common median and stop
immediately outside their endpoints. Every I_Q contributes by §2,
so a face's median interval differs strictly from that of each
immediate larger special face.

In any positive-dimensional special face P, take an L-maximizer v
and an H-minimizer u. They cannot agree in any freely varying special
coordinate of P: the facet fixing that common value would then
contain both, and would have exactly the same median interval as P.
Therefore every such pair is antipodal in P. This also forces each
extremizer to be unique (choose an extremizer of the other kind and
use its unique antipode). For a special edge, L and H consequently
change strictly in the same direction. For a special square, the
unique L-maximizer and H-minimizer are opposite. Its two edges at
the H-minimizer point outwards, and its two edges at the L-maximizer
point inwards, so parallel edges have consistent orientation in that
square. All parallel edges of the whole cube are connected by square
moves (flip the other fixed coordinates one at a time). It follows
that, after some special coordinate negations, both L and H strictly
increase along every coordinate, by at least one integer. In this
temporary orientation the median interval of [u,v] is [L_v,H_u].

## 4. Strict energy cost of a nonconstant lifted shape

Take a random special face Q=[u,v] uniformly; equivalently each
special coordinate independently is fixed to 0, fixed to 1, or
free, each with probability 1/3. Put Z=k−|v|, O=|u|, D=|v|−|u|;
these are the counts of those meanings. Define

    A(v)=L_v+Z,   C(u)=m−H_u+O,   B=n−A−C.

Then A is integer nondecreasing in v and C is integer nonincreasing
in u. The ordinary shape of I_Q is exactly

    (L_v,H_u−L_v,m−H_u)=(A−Z,B−D,C−O).

Let a,b,c denote A,B,C minus n/3, and z,d,o denote Z,D,O minus k/3.
Both triples sum to zero. The ordinary squared deviation from m/3 is
the squared norm of (a−z,b−d,c−o). Its expectation is

    E[a²+b²+c²] + E[z²+d²+o²]
        −2 E[a(Z−D)+c(O−D)].

Let e(n) be the minimum of a²+b²+c² on integer triples summing to n,
attained exactly at balanced triples; the strict gap away from that
condition is at least 2 by a balancing move. Thus the first term is
at least e(n). The mixed term is nonpositive before multiplication
by −2. In fact, condition on v: the coordinates not in v are fixed
zero, those in v are fixed one or free equiprobably; therefore
E[Z−D|v]=k−3|v|/2. As v is product Bernoulli(2/3), this gives

    E[a(Z−D)]=−3 Cov(A(v),|v|)/2 ≤0.

Similarly u is product Bernoulli(1/3), with
E[O−D|u]=3|u|/2−k/2, giving the term
3 Cov(C(u),|u|)/2≤0. The signs and their exact gaps follow directly
from the independent-coordinate identity

    Cov(G(X),|X|)
       = sum_j p(1−p) E_{X without j}[G(X_{j=1})−G(X_{j=0})].

For a nonconstant integer monotone map, some difference has absolute
value at least 1 and all have the same sign. Every configuration of
the other k−1 bits has probability at least 3^{−(k−1)}, and
p(1−p)=2/9. Thus if A or C is nonconstant, its contribution to the
energy beyond the bound is at least 3·(2/3^{k+1})=2/K. If A,C are
constant but the triple is not balanced, the first term instead has
a gap of at least 2. Therefore compared with constant balanced
A,B,C, every nonideal profile has an expected squared-deviation
penalty at least 2/K.

## 5. Relative remainder: from energy to exact multinomial domination

It is insufficient here to add independent absolute Taylor errors
over K faces. We compare to a well-chosen *single* balanced global
shape and control the remainder difference by the exact energy gap.

Write X_Q=(A(v),B(u,v),C(u)) and

    G(Q)=||X_Q−(n/3,n/3,n/3)||²−e(n) ≥0,
    H=E G+3(cov(A(v),|v|)−cov(C(u),|u|)).

Thus H is exactly the energy gap established in §4, independent of
which constant balanced comparison is chosen. It is ≥2/K when the
profile is nonideal.

### Choosing the balanced comparison by L¹ concentration

For a monotone map g under a product Bernoulli(p) distribution, its
independent copies V,V′ satisfy

    E |g(V)−g(V′)| ≤ 2 |cov(g(V),|V|)|.

Replace the bits of V by those of V′ one at a time and apply the
triangle inequality. The mean absolute change when replacing bit j
is 2p(1−p) times the mean absolute j-edge increment. All increments
have the same sign; the covariance identity from §4 proves the bound.
This works for both directions of monotonicity.

Since B=n−A−C, two independent full faces satisfy

    E ||X_Q−X_Q′||_1 ≤ 4(cov(A(v),|v|)−cov(C(u),|u|)).

For every Q′, balance X_Q′ by unit transfers from a maximal
component to a minimal one until all parts differ by at most one,
to obtain a balanced integer shape J_Q′. Each move reduces squared
deviation by at least 2 and changes L¹ distance by at most 2, so
||X_Q′−J_Q′||_1≤G(Q′). Averaging the triangle inequality over Q′
gives a choice of one fixed balanced X* such that, with
Δ_Q=X_Q−X* and ℓ_Q=||Δ_Q||_1,

    E ℓ_Q ≤ (7/3)H.

Because the centered components of X* have absolute value at
most 2/3,

    ||Δ_Q||² ≤ G(Q)+(4/3)ℓ_Q.

Indeed expanding the squared deviation of X*+Δ gives the identity
||Δ||² = G−2〈X*−(n/3,...),Δ〉. As ℓ_Q²≤3||Δ_Q||², this yields
E ℓ_Q²=O(H). Also max ℓ_Q²=O(Kk) by the shape bounds in §2,
since X_Q is an ordinary shape plus three special counts, each
bounded by k, and k≤sqrt(Kk).

### Exact local difference of the remainder

Let r=floor(m/3), let q be an ordinary multinomial shape, and put

    Φ(q)=W_m(q)/M_m−1+[||q−(m/3,m/3,m/3)||²−e(m)]/(2r).

For adjacent q′=q+e_i−e_j with q_j>0, write s=q_j−q_i−1.
The factorial ratio is W_m(q′)/W_m(q)=1+s/(q_i+1);
the squared-deviation difference is −2s. Hence the exact identity

    Φ(q′)−Φ(q) = s[(W_m(q)/M_m)/(q_i+1)−1/r]                 (*)

holds, rather than an approximation.

If all components differ from r by at most U, with U²/r=o(1)
uniformly in the shapes considered, then
|W_m(q)/M_m−1|=O((U+1)²/r). For completeness, for |t|≤U expand
log((r+t)!/r!) as t log r+O((|t|+1)²/r), by summing
log(1+j/r) over the finite product or its inverse. In the
balanced comparison the sum of the t_j is the same, so the
linear log term cancels. Since the remaining exponent is o(1),
exponentiation yields the claimed bound with an absolute constant.
Here q_i+1≥r/2 for large n, so (*) is then O((U+1)³/r²).

Compare, for each Q, q_Q=X_Q−(Z,D,O) with
q*_Q=X*−(Z,D,O), using ℓ_Q/2 unit transfers from excessive to
deficient components. No intermediate component leaves the range
between its two endpoint values. The projection q*_Q of the balanced global shape is within
O(k+1) of r, so along the path U=O(k+ℓ_Q+1);
uniformly also U²/r=O(Kk/m)=o(1). The local identity therefore gives

    |Φ(q_Q)−Φ(q*_Q)| ≤
        O(((k+1)³ℓ_Q + ℓ_Q^4)/r²).

Here the constants are absolute; the estimate follows from
(ε+η)³≤4(ε³+η³) for ε,η≥0. Moreover E ℓ_Q^4≤
(max ℓ_Q²) E ℓ_Q²=O(KkH). Thus the total remainder difference over
all K faces is

    O(K H[(k+1)³+Kk]/r²) = o(K H/r),

since k·3^k=o(n), m∼n, and (k+1)³/m→0 (k=O(log n)).
This is a *relative* control even when H is as small as 2/K.

For the constant balanced X*, the exact sum of the K multinomial
terms equals M_n: assign the three labels, with full balanced
multiplicities X*, on the special positions in each of the K
possible ways and then on the ordinary positions. This partitions
the multinomial configurations, and all remaining counts are
nonnegative when n is large. The exact leading squared-deviation
difference between the actual and this balanced choice is KH.
Thus if the actual central profile is nonideal, its total central
weight is at most

    M_n − M_m[KH/(2r)−o(KH/r)] ≤ M_n−M_m/(2r),

where H≥2/K was used. The noncentral remainder is o(M_m/r) by §1
and cannot restore P(F)≥M_n. This contradiction forces A,C constant
with (A,B,C) balanced.

## 6. Exact tail closure and equality

In the temporary common orientation one has
L_v=A−k+|v|, H_v=n−C−k+|v|. Negate every special coordinate in
this orientation so that the new special vertex weight is k−|v|.
Then the primary ordinary run is exactly [A−|s|,n−C−|s|] on
every new special vertex s. Thus the n-dimensional truth table
has a complete middle band [A,n−C] and both adjacent ranks are
entirely false, by maximality of each primary cofactor run. Since
special coordinate negations preserve the prime count, we can apply
the isolated-tail bound in this orientation.

Each nonnegative tail cap h=A−2 or C−2 satisfies n≥3h+1,
as A,C≤ceil(n/3). The total score is therefore no greater than
M_n+B_n(A−2)+B_n(C−2). A symmetric function attains this particular
bound by taking the same isolated middle band and the two optimal
symmetric tails. Hence the bound is at most S(n). If P(F)=S(n),
both tails attain the relevant B_n equality bounds, so are
themselves symmetric in their full rank caps by the sharp-tail
rigidity stated above. The whole F is therefore symmetric in
this orientation. Conversely any such coordinate-negation image
of a symmetric optimum has S(n) primes.

None of this constrains within-layer truth patterns on the m
ordinary coordinates. The condition k·3^k=o(n), and in particular ordinary permutation
symmetry except for those distinguished coordinates, is essential
to the scope of this result.
