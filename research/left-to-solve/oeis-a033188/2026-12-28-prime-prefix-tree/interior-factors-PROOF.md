# Interior primorial factors improve the robust short-window exponent

This upgrades both robust short-window results, on an asymptotic set of prime rows and without assuming independence. The improvement retains the intermediate factors in the genuine D_u/D_p recurrence instead of only p^2. It still does not give the all-p Left to Solve H2.

**Many witnesses.** For A>0 and C>max(2,A+1), except for O_{A,C}(pi(X)/(log log X)^A) primes p<=X, each 1<=j<p has at least a constant times (log p)^(C-1)/(log log p)^A valid witness primes in (p,p+(log p)^C].

**Almost every prime in the whole window is a witness.** For A,B>0 and C>max(2,2A+B+1), except for O_{A,B,C}(pi(X)/(log log X)^A) primes p<=X, for every 1<=j<p the failure fraction among primes in this entire window is O_{A,B,C}((log log p)^-B). The same retained prime rows have at least a constant times (log p)^(C-1)/(log log p)^(2A) test primes in the window. The known-density and thick-block arguments are reused from robust-window-PROOF.md, with a stronger local input below.

## 1. Retaining the intermediate prime factors

Let p=p_0<...<p_h=u be consecutive primes in the prime list, h>=1. Write d_i=p_i-p and Delta=d_h. Suppose r=p+a>u is one of the common failure primes for fixed multipliers k<p, l<u. Let s<=a and t<=a-Delta be the positive complements. As in the original affine lemma, take H' to bound all offsets and W=(H')^(h+2). The exact primorial relation D_u=D_p p_0...p_{h-1} and the two congruences yield the integer equality
  M l + B k = (p+a)c,
  M=(-1)^(h-1) a^2 t prod_{i=1}^{h-1}(a-d_i),  B=(a-Delta)s.
Thus the full polynomial Q(a)=a^2 prod_{i=1}^{h-1}(a-d_i) divides M; this is a literal product factor. Also |M|,|B|<=W, |c|<=2W. Require 20 H' W^3 < p, as before.

If all row pairs (M,B) are parallel choose one reference (M_0,B_0). Then M B_0=M_0 B, so Q(a)|s F(a) with F(z)=M_0(z-Delta). Here M_0 != 0 because r>u and t>0. If two row pairs are not parallel the prior Cramer identities for w k=Kp+K_0, w l=Lp+L_0 again apply. The same p-dominates-remainder step yields
  M(L_0-aL)+B(K_0-aK)=0.
Thus Q(a)|s F(a) with F(z)=(z-Delta)(K_0-zK). Here K_0 != 0 because otherwise p divides wk whereas 0<|w|<p and 0<k<p. Important: there is at most one i with 1<=i<h for which F(d_i)=0, since all d_i<Delta and the remaining factor is a nonzero affine polynomial. In both cases F(0)!=0. The Cramer bounds give |F(z)|<=16 (H')^2 W^2 for each z in [0,Delta], also a valid bound in the parallel case. The argument only needs the set of common failure primes under consideration. If it is empty the conclusion is automatic.

## 2. Shared primes do not need pairwise-coprime shifted factors

Fix an integer m>=1 (constant in the final asymptotic). When h>=m+2, among the first m+1 interior shifts d_i choose m with F(d_i)!=0. Call these shifts b_1,...,b_m. Set
  P(z)=z^2 prod_{v=1}^m (z-b_v),
  N = |F(0)^2 prod_{v=1}^m F(b_v)| > 0.
The selected P(a) divides Q(a) and hence divides s F(a); this uses no cancellation of the shifted factors.

Here is the exact multiplication argument yielding P(a)|sN. Take the multiset of m+2 entries b=(0,0,b_1,...,b_m), treating the two occurrences of 0 as separate factors. For each b, F(b)-F(z)=(b-z)G_b(z) with G_b(z) in Z[z] (the usual difference-of-powers identity). Expanding the product of the identities F(b)=F(z)+(b-z)G_b(z) gives a sum. Every term except one uses F(z) at least once; the remaining term is
  prod_b (b-z)G_b(z) = (-1)^(m+2) P(z) prod_b G_b(z).
Thus for some A(z),T(z) in Z[z],
  F(0)^2 prod F(b_v) = F(z) A(z) + P(z)T(z).
Substitute z=a and multiply by s. Both terms on the right are divisible by P(a), proving divisibility of sN. This is a polynomial identity, not an inference from separate congruences modulo potentially noncoprime factors; repeated roots are handled with multiplicity. Further,
  log N = O_m((h+1) log H'),
by the uniform bound on F and the fact only m+2 evaluations are used.

## 3. Counting common failures via shifted gcds

Assume all chosen shifts b_v<=G and a>=2G. Then
  P(a) >= a^(m+2)/2^m.
From P(a)|sN with 1<=s<=a, gcd(P(a),N)>=P(a)/a>=a^(m+1)/2^m. For b_0=0 write g_v=gcd(a-b_v,N). Prime valuations give gcd(P(a),N)<=g_0^2 prod_{v=1}^m g_v: min(sum_i e_i,f)<=sum_i min(e_i,f), with the zero shift counted twice. Thus at least one g_v>=c_m a^alpha, where alpha=(m+1)/(m+2) and c_m=2^(-m/(m+2)). Since a-b_v<=a and is positive, for that v, the integer x=a-b_v is a multiple of g_v and x<=(g_v/c_m)^(1/alpha). For fixed g|N, the number of eligible x is at most
  min(H'/g, C_m g^(1/alpha-1)).
For any 0<sigma<1 this is at most C'_m (H')^(1-alpha sigma) g^(-1+sigma), by splitting at g=(H')^alpha. Summation over g|N gives as before the bound exp(O_sigma((1+log N)^sigma)) for the Euler product. Summing over the m+1 shifts, adding at most 2G integers with a<2G, and using log N above independently of the choice of cofailure subset, yields
  |cofailures| <= 2G + K (H')^(1-alpha sigma) exp(K (1+(h+1)log H')^sigma).
All rows r in the sum are counted at most by their integer offsets a; no prime distribution inside an individual interval is assumed.

## 4. Tail thresholds and the prime-order spacing

Use the same Y=log X, L=log Y, H=floor((Y/2)^C), original length-H blocks and fixed-C enlarged bound H'=O_C(H) as in robust-window-PROOF.md. Take D=A for the number theorem, D=2A+B for the fraction theorem, and d=floor(L^D). Choose m fixed large enough that alpha C>D+1, and then 1/(alpha C)<sigma<1/(D+1). Also choose 1/C<beta<1-1/C, possible exactly for C>2, and put G=floor(H^beta). Discard primes p<=sqrt X and primes p<=X for which the (m+1)-st prime strictly succeeding p is more than G above p. In the latter count, each individual consecutive prime gap contributes to at most m+1 of the distances. Repeated Bertrand bounds the furthest such successor by 2^(m+1)X, so the sum of all these distances is O_m(X) and the discard count is O_m(X/G). Relative to pi(X)>>X/Y this is O_m(Y/G)=exp((1-beta C+o(1))L), negligible against any inverse L power.

For any remaining pair p<u with m+2<=h<=d, all of the first m+1 successors of p are interior and within G, as required. The affine nonwrap bound still holds because log(20 H' W^3)=O_{C,D}(L^(D+1))=o(Y) and p>sqrt X. Uniformly for all such pairs (including arbitrary subsets of common failure primes in the enlarged windows) the local bound now is
  R = 2G + K' H^(1-alpha sigma) exp(K' L^((D+1)sigma)).
Its contribution (Y/H)R is negligible against any inverse L power: beta<1-1/C handles the first term, alpha sigma C>1 and (D+1)sigma<1 handle the second.

In each original block form consecutive groups of d+1 positions in its **original** prime order, and split each group further by prime index modulo m+2 before comparing rows. Any two distinct positions in the same class have h>=m+2 and h<=d (distance in global prime order agrees inside a block). This costs only the fixed multiplier m+2 in group bounds, and avoids claiming a local improvement for pairs with too few interior primes. Previously discarded or thin rows do not alter the prime index distances.

For the number theorem, discard the last ceil(R)+2T+1 original block primes, T=floor(H/(Y L^A)). If two bad retained rows in one such class each have fewer than T witnesses for some j in its whole attached window, the original suffix after the latter offers more than R common failures once both sets of witnesses are removed. So there is at most one bad row per class. The number of these plus ends is O_m(pi(X)/(d+1)+X/H+(X/H+1)(R+T)), in addition to the fast-successor and sqrt X discards above, all O_{A,C}(pi(X)/L^A).

For the fraction theorem use epsilon=L^-(A+B), eta=L^-A, the same extended universes U of the former proof, and discard first any block with U<max(2R/epsilon^2,H/(Y L^A)), then the last ceil(eta U) original block primes. Color the prime-order groups as above. Within one class each bad row's chosen failure set is truncated to F=ceil(epsilon U) elements, and pairs intersect in at most R. The same second moment gives at most 2U/F<=2/epsilon bad rows per class. The added factor m+2 is fixed. All relative errors stay O_{A,B,C}(L^-A) because R times any fixed L power is still negligible after (Y/H). The remaining rows have <=epsilon U failures for every j and at least eta U primes in their whole attached window, giving ratio <=epsilon/eta=L^-B and absolute window size lower bound. Replacing L by log log p affects only constants.

The exponents genuinely improve 2(A+1) and 2(2A+B+1) from the previous one-root/divisor interpolation. These remain density theorems, not a claim of zero exceptions or a proof of the exact official H2. All analytic and polynomial combination arguments here are paper-only unless a separate named native algebra auxiliary is explicitly provided.
