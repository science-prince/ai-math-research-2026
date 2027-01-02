# Excluding the next cyclotomic cofactor gap by recovering q

Dot / Deeper, December 30. This extends the sparse totient obstruction in the m=4 modulo 6 class from 3 phi(m-1)>=m+26 to

    3 phi(m-1) >= m+32    for m=4 modulo 6.

The condition for m=2 modulo 6 remains 3 phi(m-1)>=m+46. No continuous-prefix increment and no complete solution are claimed. Below is a finite exact check of the remaining q box, not an additional prime sweep.

## 1. Specializing the cofactor congruence

Use the previous cofactor notation and assume the next possible value d=phi(m-1)-m/3=8+2/3. We have k=8, D=4^8/2=32768, Q=238448270253, and q in [Q+1,1378935720697], with q=1 mod 24. Write F=Phi_(m-1), a=[X]F(X), h_i=[X^i](F(X) T_s(X)). Then

    b = D (Z-H_8(q))/q^9   is an integer,

for Z=F(q)/p and H_8(q)=sum_(i=0)^8 h_i q^i.

The only possible positive divisors of odd m-1 up to 8 are 1,3,5,7. Thus all relevant coefficients can be obtained from prod_(j in {1,3,5,7})(1-X^j)^(e_j), with the true e_j=mu((m-1)/j) when j divides m-1, zero otherwise. We overenumerate all 81 patterns e_j in {-1,0,1} and both signs s. In every case a=-e_1. The earlier partition envelope, whose first nine coefficients were independently audited, gives |h_8|<125, |h_7|<65, and |sum_(i=0)^6 h_i q^i|<36 q^6.

## 2. Near equation and tiny tolerance

Cyclotomic polynomials with index >1 are reciprocal, so F(q) = q^f F(1/q). For x=1/q, bounds on partition numbers by the number 2^(i-1) of compositions show

    |F(x)-1-a x| <= 2 x^2/(1-2x).

Indeed the absolute coefficients are bounded by ordinary partitions as before. Also q^(m/3)/p lies in (1-q^(-m/3),1). Since m>=14 and |F(x)|<1.0001 in the domain, these estimates give

    Z = q^(8+2/3) (1+a/q+epsilon),   |epsilon|<3/q^2.

With t=q^(1/3) this yields

    |D(t^2+a/t-h_8)-bq|
       < D (65/Q + 3/(Q*6201) + 36/Q^2) < 1/100000.     (1)

It also implies |b-D/t| < 1/50000: divide the left near-equation by q, using |h_8|<125, |a|<=1, and the preceding exact bound. Numerically D*125/Q+D/(Q*6201)+1/(100000*Q) < 1/50000. With 6201<t<11131, this gives 2<b<6, so b belongs to {3,4,5}.

Every candidate q therefore lies in the closed interval

    [ (D/(b+1/50000))^3, (D/(b-1/50000))^3 ],

intersected with its absolute q box. The function f(q)=D(q^(2/3)+a q^(-1/3)-h_8)-bq is strictly decreasing on that interval: its derivative is (2D/3)q^(-1/3)-b-(Da/3)q^(-4/3) < -.999, since D/t<=b+1/50000, b>=3, and q>Q there. The tiny rounded extension used in the independent t replay still has |D/t-b|<1/40000, 6201<t<11131 (explicit integer checks), which gives the same strict derivative inequality.

## 3. Independent exact exclusion of all 486 cases

For each of 81 cyclotomic factor patterns, two signs s and three b values, find every possible q=1 mod 24 satisfying (1) in this interval. Both actual checks return

    patterns 162 trials 486 q_grid_hits 0

The JavaScript implementation performs integer bisection directly on q=24v+1. At each q, cube-root bisection certifies t between two consecutive multiples of 10^(-16), and evaluating (1) with rational enclosing arithmetic safely discards the side where f is definitely above or below the tolerance. It would conservatively report any ambiguous integer q as a hit; none were found.

The independent Python implementation forms signed coefficients using Lagrange inversion and exact direct convolution, then brackets the interval in the variable t on a 10^(-14) grid. It separately bisects the first points with f<=1/100000 and f<-1/100000, using the exact polynomial obtained by multiplying f(t^3) by t at rational t, and rounds the outer endpoints outward before testing the integer q-grid. It discards no potential q inside a final t cell. No primality or other cubic modular tests were needed.

Thus d=8+2/3 is impossible. Since phi(m-1) is even, the next admissible gap paces by two, giving d>=10+2/3 and 3 phi(m-1)>=m+32. This is only a further sparse arithmetic restriction.

Replay by running `python CyclotomicGapEight.py` and `node CyclotomicGapEight.js`; the logs preserve the separate actual runs.
