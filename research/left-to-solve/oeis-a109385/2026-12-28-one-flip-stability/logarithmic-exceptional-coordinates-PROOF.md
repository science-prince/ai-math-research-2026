# Asymptotic exact optimum with logarithmically many distinguished coordinates

Scope: a restricted A109385 result. This is a paper theorem, not a Lean
result or an official verdict. It does not settle unrestricted H2.

Fix any real 0<α<1/3. For all sufficiently large n (uniformly in
every integer k≤α log_3 n), distinguish k of the n cube coordinates.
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

uniformly in the stated logarithmic range.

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

## 5. From energy to exact multinomial domination

Let r=floor(m/3). The ordinary shape components of every actual
median term from §2 are r+t_j for |t_j|≤O(sqrt(Kk)); the constant
balanced comparison has deviations O(k), covered by the same bound.
The three t_j sum to m−3r in every term. For bounded by R_0 in
absolute value, with R_0=O(sqrt(Kk)) and n in the stated range,
the elementary finite-product expansion is uniform:

    log((r+t)!/r!) = t log r + t(t+1)/(2r)
                         + O((|t|+1)^3/r²).

For t≥0 expand log(1+j/r), j=1,…,t; for t<0 expand the inverse
product at j=0,…,−t−1, with the same coefficient. Since R_0/r→0,
the quadratic log remainder is uniform. Normalizing the three-factor
multinomial by its balanced value and exponentiating (the exponent
is O(R_0²/r)=o(1)) gives

    W_m/M_m = 1−[Σ(q_j−m/3)²−e(m)]/(2r)
                  + O((R_0+1)^4/r²).

Here the linear sum of all t_j cancels, as does the shift from
r to m/3 in the squared-deviation difference. The implicit constants
of the expansions are absolute once R_0/r≤1/2 and R_0²/r small.
The error summed over all K faces is

    O(K³ k²/m²) = o(1/m),

since K=3^k≤n^α and 3α<1. For ideal constant balanced A,B,C the
exact sum of the K multinomial terms is M_n: assign the three labels
(zero/one/free) on the k distinguished coordinate positions in
all ways, and complete the remaining counts (A−Z,B−D,C−O) on the
ordinary m positions. This partitions the ways of assigning the
full balanced counts. All remaining counts are nonnegative for
these n. No Taylor approximation is being made to this value itself.

The energy penalty ≥2/K from §4 therefore depresses a nonideal
central sum by at least

    M_m [1/r − o(1/r)] ≥ M_m/(2r)

for sufficiently large n. All noncentral terms together contribute
o(M_m/r), too little to compensate. This contradicts P(F)≥M_n.
It follows that A,C are constant with (A,B,C) balanced.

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
ordinary coordinates. The logarithmic restriction, and in particular
an ordinary permutation symmetry except for those special
coordinates, is essential to the scope of this result.
