# Three further cyclotomic cofactor gaps

Dot / Deeper, December 30. The preceding inverse-root method, with two separate exact finite searches, excludes gaps d=10+2/3 and 12+2/3 in the m=4 mod 6 class, and d=15+1/3 in the m=2 mod 6 class. Accordingly, with the inherited continuous q<=238448270253 exclusion and absolute q box,

    m=4 mod 6 implies 3 phi(m-1) >= m+44;
    m=2 mod 6 implies 3 phi(m-1) >= m+52.

These are sparse conditional constraints on the shape of an exponent, not a contiguous prefix extension. Within the separate absolute m bound, the small m=2 gap is already dominated by the elementary totient ratio comparison in section 5.

## 1. The near equations

Keep M=m-1, F=Phi_M, f=phi(M), Z=F(q)/p an integer, s=p mod q in {1,-1}, q>Q=238448270253, q<=U=1378935720697, q=1 mod 24, and 6201<t=q^(1/3)<11131. As in the previous papers, define H_i coefficients h_i by F(X)T_s(X)=sum h_i X^i, where 1-T_s^2+X T_s^3=0 and T_s(0)=s. The inherited continuous m prefix ensures m>=16, so k+1<=m for all rows below.

Write d=f-m/3=k+r/3, r in {1,2}, a=[X]F. We choose a common denominator D of all h_0,...,h_k. Then b=D(Z-sum_(i=0)^k h_i q^i)/q^(k+1) is an integer by the previous cofactor congruence. Let H=D h_k and J=D h_(k-1). Cyclotomic reciprocity and the same partition/composition bound from GapEight give

    Z=q^(k+r/3)(1+a/q+e),   |e|<3/q^2.

In each row select bounds |h_k|<H_max, |h_(k-1)|<J_max, |sum_(i<=k-2) h_i q^i|<C q^(k-2). Thus the rigorous near equation is

    |G(q)| < D(3/t^(6-r)+C/q^2) < 1/E,
    G(q)=D(t^r+a t^(r-3))-H-J/q-b q.                 (1)

The coefficient and error setup is:

    k   r   D       E      H_max  J_max  C
    10  2   2^18    10^8   508    247    126
    12  2   2^22    10^7   2334   1073   509
    15  1   2^25    10^9   26963  11742  5188

The actual denominators divide the stated D: the recurrence for b_j=[Y^j]T_+(4Y), including b_0=1, determines the maximum of 2j-v_2(b_j) through each k, respectively 18,22,25. The algorithms also explicitly check divisibility of each scaled coefficient. The partition envelope of the preceding paper, evaluated through 15, yields the listed H_max,J_max. C uses the envelope through k-2 and the geometric sum bound 1/(1-1/Q). The JavaScript program checks all these envelopes with exact integer arithmetic. The strict arithmetic margins in (1) follow by replacing t,q by 6201,Q in the denominator; both programs check them.

## 2. Integer b range, dyadic restriction, and monotonicity

Dividing (1) by q gives

    |b-D/t^(3-r)| < D(H_max/Q + 1/6201^(6-r) + J_max/Q^2) + 1/(E Q).

Both programs verify that the upper bound is below 1/10 for the two r=2 cases and below 4 for r=1. Thus for r=2 it suffices to cover integer b between ceil(D/11131-1/10) and floor(D/6201+1/10): these ranges are 24..42 and 377..676 respectively. They also restrict t to [D/(b+1/10),D/(b-1/10)], intersected with [6201,11131]. For r=1, D/6201^2<1, so -4<=b<=4 suffices.

The congruence defining b, reduced modulo 8, gives

    b = -sum_(i=0)^k D h_i   mod 8:

q=1 mod 8, and DZ is divisible by 8 since 8|D. Thus both algorithms keep precisely this one out of every eight b residues in the stated search interval. This is a necessary filter only.

In q, the derivative is

    G'(q)=(rD/3)t^(r-3)+(r-3)Da t^(r-6)/3 + J/q^2 - b.

For r=2, D/t<=b+1/10 in the relevant interval, b>=24, and the two small corrections have total magnitude <.001, using D<=2^22, J_max<=1073, t>=6201 and q=t^3. Thus the derivative is certainly < -1. The tiny rounded extensions in the t-grid algorithm alter the upper bound on D/t by less than .001, so the same strict monotonicity applies. For r=1, the main term D/(3t^2) lies between .09 and .30 throughout the box. Here the last two corrections have total magnitude <.001 by the same comparison with t>=6201 and D=2^25,J_max=11742. Therefore G strictly increases if b<=0 and strictly decreases if b>=1.

## 3. Exhaustive exact enumeration

For r=2, M is odd and any of its possible positive divisors up to k must be odd: these lists are 1,3,5,7,9 and 1,3,5,7,9,11. For r=1, additionally 3 does not divide M, leaving 1,5,7,11,13 up to 15. Overenumerate all independent exponents e_j in {-1,0,1} at these factors (the actual exponents are the appropriate Möbius values, or zero when j does not divide M), both signs s, and the appropriate b range and mod-8 residue.

The JavaScript replay uses coefficient recurrence, in-place products and integer bisection in t on the 10^-15 mesh. It evaluates G(t^3) times a positive denominator exactly as a polynomial at a rational t, isolates each side of the interval |G|<1/E using the strict monotonicity, and rounds the interval outward before testing the integer q=24v+1 grid. To see completeness, if i is the first t-grid point past the first tolerance boundary, the possible lower t endpoint is at least the preceding grid point; similarly the second threshold's first past point gives an outer upper endpoint, or use the known upper domain endpoint if that threshold is not reached.

The independent Python replay uses Lagrange coefficient inversion, direct polynomial convolutions, and exact arithmetic bisection on the integer q-grid. A floating Newton estimate only suggests probes. A probe q is discarded and the search interval shortened only after an exact integer enclosure of its cube root and exact sign inequalities show G(q)>1/E or G(q)<-1/E; an inconclusive probe would be conservatively reported. The exact cube-root bracket is independently asserted at every probe.

Both actual programs exit zero with matching raw outputs:

    k 10 patterns 486 trials 972 q_grid_hits 0
    k 12 patterns 1458 trials 54675 q_grid_hits 0
    k 15 patterns 486 trials 486 q_grid_hits 0

No primality test or large-base scan is needed. No pattern in the three stated exact gap windows can contain a remaining q.

## 4. Consequences

In the m=4 mod 6 class, phi(M) even forces gaps d with even integer part and fractional part 2/3. Previously k=8 was excluded and the smallest remaining k was 10. With 10 and 12 now excluded, d>=14+2/3, giving 3 phi(M)>=m+44. In the m=2 mod 6 class, k is odd with fractional part 1/3, and the prior k>=15 becomes k>=17, yielding 3 phi(M)>=m+52.

## 5. Scope of the m=2 refinement

In the separate absolute box m<7.23e19/I, I>=1, M=m-1 is coprime to 6 when m=2 mod 6. It then has at most 14 distinct prime divisors, since the product of the 15 smallest primes at least 5, from 5 through 59, is 320460058359035439845>7.23e19. The 14-prime product from 5 through 53 is 5431526412865007455 and its totient is 2217480963489792000, so its ratio is strictly greater than 2/5. The smallest 14 prime factors give the smallest possible ratio among all such M. Thus already phi(M)/M>2/5 in the m=2 class in this absolute box, which gives 3 phi(M)>1.2(m-1) and dominates the narrow +52 bound for all currently remaining m. The useful additional sparse gaps here are therefore the two m=4 rows, not the m=2 row in the current box. No result adds to the continuous prefix or claims official completion.

Replay with `python CyclotomicGapTenTwelveFifteen.py` and `node CyclotomicGapTenTwelveFifteen.js`. The two raw stdout files preserve the actual independent runs.
