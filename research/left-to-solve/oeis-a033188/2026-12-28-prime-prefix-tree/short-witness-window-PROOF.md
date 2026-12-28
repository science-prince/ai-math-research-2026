# Polylogarithmic prime-witness windows for the exact A033188 modular criterion

## Statement and exact scope

For a prime p let D_p = ∏_{ell prime, ell < p} ell. A witness to the
registered modular claim for (p,j), 1≤j<p, is a prime r with
p<r<p+D_p such that no integer s in [1,r-p] satisfies s D_p j ≡ p (mod r).

Fix A>0 and C>2(A+1). Uniformly through X, the number of primes p≤X for
which some multiplier 1≤j<p has no witness in (p,p+(log p)^C] is

    O_{A,C}( π(X)/(log log X)^A ).

In particular, for every fixed C>2, almost all prime rows have such a
short witness for every multiplier. The witness prime is allowed to vary
with j. This controls the size of an actual witness rather than only
showing that exceptional rows for the all-prime AP have density zero.
It does not prove that every prime row admits witnesses, or that prime
progressions of prescribed difference exist. This is a paper proof, not
a Lean or official checker result. No claim of priority.

Use Wilson's conjecture source https://oeis.org/A033188 and exact
registered predicate in reductions/oeis-a033188.R1.H2.R1.lean (upstream
blob 837b00201a1100f1742949be04887adcd998319b). Credit the prior local
DENSITY.md/RATE.md of the science-prince A033188 research archive for
the cross-row affine elimination and full-window density analysis.
The new parts are the short-witness bad-row formulation, an improved
divisor interpolation bound without a small-offset split, and the
polylogarithmic-window tradeoff.

## 1. Local hypotheses suffice for affine elimination

For p≥5 one has D_p≥p, since D_p≥6 and if D_p<p any prime divisor of
D_p-1 would be <p and therefore divide both D_p and D_p-1. Thus every
prime in (p,p+H] is eligible whenever H<p.

Take primes p=p_0<...<p_h=q consecutive in the prime list, h≥1,
q≤p+H. Suppose both rows are bad in the following limited sense:
there are k,l with 1≤k<p, 1≤l<q, such that for every prime
r∈(q,p+H] there are positive s≤a=r-p and t≤b=r-q with

    s D_p k ≡ p (mod r),     t D_q l ≡ q (mod r).

We do not assume that either full AP is prime. Write Δ=q-p>0,
b=a-Δ, W=H^(h+2), and assume 20 H W^3 < p. Then there exists a fixed
integer N, 1≤N≤100 H^4 W^4, such that each such prime r has some
positive s≤a satisfying a^2 | N s.

Indeed D_q=D_p∏_{i=0}^{h-1} p_i, so multiply the second congruence
by sk and use the first to obtain

    p^2 l t ∏_{i=1}^{h-1} p_i ≡ qks (mod r).

Substituting p≡-a, q≡-b and p_i≡-(r-p_i) gives

    M l + B k = (p+a)c,
    M=(-1)^(h-1) a^2 t ∏_{i=1}^{h-1}(r-p_i),   B=(a-Δ)s.

Here each r yields an integer c, |M|≤W, 0<B≤H^2≤W and
|c|≤2W, since k,l<r. Also a^2 divides M.

If there are no such rows use N=1. If all coefficient pairs (M,B)
are parallel, select one (M_0,B_0). For every row we have
a^2 | M B_0 = M_0(a-Δ)s. Multiply by a+Δ to obtain a^2 | M_0 Δ^2 s.
Choose N=|M_0| Δ^2; it is positive and fits the bound.

Otherwise choose rows 1,2 with w=M_1 B_2-M_2 B_1≠0. Cramer's rule yields

    w k = K p+K_0,       w l= L p+L_0,
    K=M_1 c_2-M_2 c_1,   K_0=M_1 a_2 c_2-M_2 a_1 c_1,
    L=c_1 B_2-c_2 B_1,   L_0=a_1 c_1 B_2-a_2 c_2 B_1.

We have |w|≤2W^2<p, |K|,|L|≤4W^2 and |K_0|,|L_0|≤4HW^2.
Also K_0≠0: otherwise the prime p divides wk although 0<|w|<p
and 0<k<p. Substitute these identities into any row multiplied by w:

    (M L+B K-w c)p + (M L_0+B K_0-a w c)=0.

The second coefficient has absolute value ≤12 H W^3<p. Being
divisible by p it vanishes; then the first coefficient also vanishes.
Subtract a times the first from the second to get
M(L_0-aL)+B(K_0-aK)=0. Since a^2 divides M,

    a^2 | s F(a),   F(z)=(z-Δ)(K_0-zK).

The product F(a)F(-a) is even as a polynomial in a and has constant
term Δ^2 K_0^2, so a^2 | s Δ^2 K_0^2. Take N=Δ^2 K_0^2, positive
and at most 16H^4W^4. This proves the local lemma, using only the short
candidate windows, not the existence or nonexistence of any AP.

## 2. Uniform count with exact interpolation

For a given N and a qualifying a with 1≤a≤H, let g=gcd(a,N). The
integer a^2/gcd(a^2,N) divides s, by cancelling the gcd in
a^2 | N s. Since gcd(a^2,N)≤g^2 (compare each prime valuation),
we have a^2≤s g^2≤a g^2. Therefore a≤g^2 and g divides a.
For every divisor g of N, the possible positive multiples of g
satisfying both a≤H and a≤g^2 number at most min(H/g,g).

For any fixed real 0<σ<1 we have the elementary pointwise bound

    min(H/g,g) ≤ H^(1-σ/2) g^(-1+σ).

When g≤sqrt H this is g^(2-σ)≤H^(1-σ/2); for g≥sqrt H it is
H^(σ/2)≤g^σ. Consequently the number of distinct offsets is at most

    H^(1-σ/2) ∑_{g|N} g^(-1+σ)
    ≤ H^(1-σ/2) ∏_{ell|N prime}(1-ell^(-1+σ))^(-1)
    ≤ H^(1-σ/2) exp(O_σ((1+log N)^σ)).                 (*)

For the last estimate put T=max(2,log N). The logarithm of the product
is O_σ(∑_{ell|N} ell^(-1+σ)), by a uniform bound for -log(1-u)/u on
0≤u≤2^(-1+σ)<1. For ell≤T, the sum over all positive integers ≤T is
O_σ(T^σ) by integral comparison. For ell>T there are at most
log N/log 2 different prime factors and each contributes at most
T^(-1+σ); this is also O_σ(T^σ). No local prime-distribution input
is needed.

## 3. Partition and the claimed window

Let Y=log X, L=log Y, H=floor((Y/2)^C), and d=floor(L^A).
Use consecutive intervals of width at most H to partition the
integers in (sqrt X,X]. Every p in a block can use all later primes
in it as its test primes: r-p≤H≤(log p)^C, and H<p≤D_p.
If p and q are both bad and within d places in prime order, the
local lemma applies because

    log(20 H (H^(h+2))^3) ≤ log 20+(3d+7)log H=o(Y).

The resulting N has log N≤log 100+(4d+12)log H=O_{A,C}(L^(A+1)).
Choose σ strictly between 2/C and 1/(A+1); this is possible precisely
under the stated inequality on C. Then the suffix after q contains
at most

    R=H^(1-σ/2) exp(O_{A,C,σ}(L^((A+1)σ)))

primes, by (*) and injectivity r↦r-p. Here the big-O can be replaced
by one fixed constant large enough for all blocks.

Discard the last 1+ceil R primes of each block, or all if shorter.
Among the remaining primes, no two bad rows occur at prime-list
distance≤d, because there were more than R primes after the later
one in its original block. Thus their count per block is at most
the original number of primes divided by d+1, plus one. Accounting
for block ends and p≤sqrt X gives

    #bad(p≤X) ≤ π(X)/(d+1) + O((X/H+1)(1+R)+sqrt X).

By the prime number theorem (a Chebyshev lower bound suffices here),
the relative error is bounded by O(Y/H + (Y/H)R + o(L^-A)). Since
(A+1)σ<1 and Cσ/2>1, one has (Y/H)R=exp((1-Cσ/2+o(1))L)=o(L^-A).
This proves the short-window bound. It also quantifies the role of
the gap exponent: a fixed C>2 admits any positive A<C/2-1. No
information about how many primes are in a specific short interval
was assumed; blocks with small suffixes are paid for by the count.
