# Sharp rational stopping envelopes and logarithmic coefficient tails for MAGM

**Scope.** An adjacent theorem for original queue #39, MO-130638. The exact
registered finite telescope already appeared in our [official PR #284648](https://github.com/lefttosolve2/open-math-agents/pull/284648)
and [personal PR #124](https://github.com/science-prince/ai-math-research-2026/pull/124).
Do not submit it again. The error equation and sharp polynomial brackets
are prior [personal PR #333](https://github.com/science-prince/ai-math-research-2026/pull/333).
Elliptic integral identities and the Stieltjes theory of the elliptic ratio
are classical (see SOURCES.md). Here they give explicit optimal *rational*
envelopes for that same stopping error, a reflection of the full difference
table, and its logarithmic and joint near-endpoint asymptotic regimes.
No literature priority claim. These are paper theorems, supported by strict
Lean checks of the finite algebra and independent exact replay.

## 1. Normalization and positive density

Use the prior #333 notation: shifted positive square roots `x>=y>0`,
gap `d=x^2-y^2`, relative imbalance `r=(x-y)/(x+y)`, upper coordinate
`xi`, and the modified iteration's common endpoint limit `L`. Then
`xi-L=d U(r)`. The function `U` is the continuous solution on [0,1] of

    U(r) = 1/2 + (r/2) U(Phi(r)),
    Phi(r) = (1-sqrt(1-r^2))/(1+sqrt(1-r^2)).

Prior #333 gives U(1)=1 and shows that U is 1/2 plus strictly positive
odd Taylor coefficients summing to 1/2. Thus the same series defines a
continuous function on the closed complex unit disk. Set

    V(z) = (U(sqrt(z))-1/2)/sqrt(z)
         = sum_{n>=0} v_n z^n
         = (1/2) U((1-sqrt(1-z))/(1+sqrt(1-z))).

The first square-root formula is initially for 0<z<1; the series removes
the apparent branch at 0. In the last formula the principal sqrt(1-z)
has positive real part off [1,infinity), so its displayed Cayley transform
has modulus <1. Hence the last formula extends V holomorphically to the
slit plane. It is bounded there and tends uniformly to zero as |z| goes
to infinity: the transform tends to -1 and U(-1)=0. In particular there
is no constant arc contribution in a slit-plane Cauchy formula.

Write K(m), E(m) for Legendre's complete integrals with *parameter* m
(the modulus used in DLMF is sqrt(m)). The modified upper limit minus
its initial shift, with squared coordinates (x^2,y^2), equals
`x^2 E(k^2)/K(k^2)` for `k^2=1-y^2/x^2` by the classical AGM series
[DLMF 19.8.6](https://dlmf.nist.gov/19.8.E6). Indeed the finite shift
invariant gives the decrement sum in #124; its nth difference
`x_n^2-y_n^2` equals the squared AGM correction, including n=0.
Take x=1+r, y=1-r. Classical descending Landen with k=2 sqrt(r)/(1+r)
gives K(k^2)=(1+r)K(r^2) and
E(k^2)=(2E(r^2)-(1-r^2)K(r^2))/(1+r). Subtract the limit from x^2
and divide by 4r to obtain

    V(z) = (1-E(z)/K(z))/(2z) = 1/2 - (1-z)K'(z)/K(z).

The derivatives and Landen identity are [DLMF §19.4](https://dlmf.nist.gov/19.4)
and [19.8.12](https://dlmf.nist.gov/19.8.E12). The equality extends
throughout the slit plane by the identity theorem: the defining
integral of K uses the principal root, and its integrand has positive
real part, so K does not vanish there.

For real x>1, put m=1/x, A=K(m), B=K(1-m). One has
`K(x+i0)=x^(-1/2)(A+iB)`. To see the sign and normalization, write
the defining integral in u=sin(theta), split at sqrt(m), substitute
u=sqrt(m)v below the split, and u^2=1-(1-m)v^2 above it. The root on
the upper side of the z-cut has negative imaginary part, so the
reciprocal is positive imaginary above the split. Dominated convergence
in the original integral follows by comparison with
`|1-xu^2|^(-1/2)(1-u^2)^(-1/2)`. These boundary formulas locally
extend analytically across each x>1 from the upper side (subtract the
holomorphic formula near x and use Schwarz reflection of the zero
boundary values), so they can be differentiated there.

Differentiating in m and using Legendre's relation gives

    A B_m' - B A_m' = (AB - A E(1-m) - B E(m))/(2m(1-m))
                    = -pi/(4m(1-m)).

Since dm/dx=-1/x^2, this gives exactly
`Im V(x+i0)=pi/[4(A^2+B^2)]`. Lower values are conjugate.
The small circle at 1 in the slit-contour integral vanishes by
boundedness, the large circle by V=o(1); the jump of the two boundary
values gives `V(z)= (1/pi) integral_1^infty Im V(x+i0)/(x-z) dx`.
For convergence directly, the jump is O(1/log^2 x) at infinity by
[DLMF §19.12](https://dlmf.nist.gov/19.12). With s=1/x the result is

$$
 V(z)=\int_0^1\frac{\rho(s)}{1-sz}\,ds,\qquad
 \rho(s)=\frac{1}{4s\{K(s)^2+K(1-s)^2\}}.
$$

Consequently the integral is a positive Hausdorff moment representation:
`v_n=integral s^n rho(s) ds`. The density is strictly positive on
(0,1), and the measure is finite. At 0 or 1 it is not an atom.
The classical hypergeometric Stieltjes framework including E/K is
credited to [Belevitch (1982)](https://doi.org/10.1137/0513073);
we use this independently derived representation, not a priority claim.

## 2. Reflected finite differences and coefficient asymptotics

Let `D_(n,k)=sum_{j=0}^k (-1)^j binom(k,j) v_(n+j)`. The density
implies `D_(n,k)=integral s^n(1-s)^k rho(s) ds>0` for n,k>=0.
The identity `s rho(s)=(1-s)rho(1-s)` yields the exact reflection

    D_(n,k) = D_(k+1,n-1)    (n>=1).

In particular every even v_(2j), j>=1, is a fixed alternating binomial
linear combination of v_1 through v_(2j-1), divided by 2.
The positive density also gives strict log-convexity by
Cauchy-Schwarz, and every finite Hankel form is positive definite.

For a fixed k>=0 and n tending to infinity, put
`ell_n=log(16n)`, `a_k=H_k-gamma` and `b_k=pi^2/6-H_k^(2)`;
the two harmonic sums vanish at k=0. Then

$$
 D_{n,k}=\frac{k!}{n^{k+1}}\left\{
 \frac1{\ell_n^2}+\frac{2a_k}{\ell_n^3}
 +\frac{3(a_k^2+b_k)-\pi^2}{\ell_n^4}
 +O_k(\ell_n^{-5})\right\}.
$$

Here is the error argument, not just formal coefficient matching.
For x=1-s small, DLMF 19.12 gives
`K(1-x)=log(16/x)/2 + O(x log(16/x))` and
`K(x)=pi/2+O(x)`. Thus

    rho(1-x) = (1+O(x))/(log(16/x)^2+pi^2).

The part x>=delta for fixed small delta is exponentially small since
rho is integrable on [0,1]. Put y=nx on the rest. The pieces
y<n^(-1/3) and y>n^(1/3) are negligible to any prescribed logarithmic
order after multiplying by n^(k+1): the small end is O(n^(-(k+1)/3)),
and for the large end (1-y/n)^n<=exp(-y) while rho is bounded for
small x. On the middle range (1-y/n)^n can be replaced by exp(-y)
with error O(y^2 exp(-c y)/n) for some c>0, and the relative O(x) error
is O(y/n). Expand `[(ell_n-log y)^2+pi^2]^(-1)` to fourth order:
the coefficients are 1, 2 log y, 3(log y)^2-pi^2, and the remaining
terms are bounded by O((1+|log y|)^3 ell_n^-5) on that range.
The latter is integrable against `y^k exp(-y)`. The first three
log moments equal gamma-function derivatives at k+1; differentiating
the gamma integral gives k!, k! a_k, k!(a_k^2+b_k). This proves the
formula. For example,

    v_n = n^-1 [ell_n^-2 - 2 gamma ell_n^-3
                 + (3 gamma^2-pi^2/2) ell_n^-4 + O(ell_n^-5)].

Summing by integral comparison (the derivative errors contribute at
most O(n^-1 ell_n^-2)) gives the omitted mass at z=1:

    S_N := sum_{n>=N} v_n
         = ell_N^-1 - gamma ell_N^-2
            + (gamma^2-pi^2/6) ell_N^-3 + O(ell_N^-4).

## 3. The Taylor-tail endpoint changes scale

Define `R_N(z)=sum_{n>=N} v_n z^n`. For fixed lambda>0,

$$
 \ell_N^2 R_N(1-\lambda/N)\longrightarrow
 E_1(\lambda)=\int_\lambda^\infty e^{-t}\,dt/t.
$$

Indeed $R_N(z)=z^N\int_0^1 s^N\rho(s)/(1-zs)\,ds$. With
y=N(1-s), the denominator becomes
`(lambda+y-lambda*y/N)/N` and the same endpoint estimate and
truncation as above give the limit
`exp(-lambda) integral_0^infty exp(-y)/(lambda+y) dy`.
All estimates hold uniformly for lambda in a compact positive interval.

For fixed beta>1 and lambda>0 a different scale occurs:

$$
 \ell_N R_N(1-\lambda N^{-\beta})\longrightarrow 1-1/\beta.
$$

For 0<epsilon<beta-1, terms up to N^(beta-epsilon) have weights
z^n tending uniformly to 1; terms beyond N^(beta+epsilon) are
exponentially suppressed, by positivity and S_N<=1/2.
Apply the asymptotic of S_N and sandwich between the sums through
these two cutoffs, then let epsilon tend to zero. This also is
uniform for lambda in a compact positive interval. At beta=1 the
first formula implies limit zero on the ell_N scale, and at beta<1
`R_N(z)<=z^N S_N` gives the same zero limit. At the exact endpoint
z=1 the limit is one. This resolves the range where a Taylor
truncation has logarithmically slow, rather than ordinary geometric,
error decay.

## 4. Optimal two-node rational certificates

Fix N>=0 and known prefix through v_(N-1). Let
`S=S_N, a=v_N, d=v_(N+1)`, and form
`b=d/a`, `c=(S-a-d)/(S-a)`. Positivity and strict
Cauchy-Schwarz give 0<b<c<1. In fact, for the measure
`d nu(s)=s^N rho(s)/(1-s) ds`, put
`m_0=S, m_1=S-a, m_2=S-a-d`; then
`m_1 (m_0-m_1)(c-b)=m_0 m_2-m_1^2>0`.
For 0<=z<1, the following are sharp envelopes:

$$
 \frac{a}{1-zb}\ \le\ \frac{R_N(z)}{z^N}\ \le\
 a+\frac{zd}{1-zc}.
$$

At z=0 use the continuous interpretation for the ratio.
For the lower bound, view the tail as the average of
`(1-zs)^(-1)` under the measure `s^N rho(s)ds` of mass a
and mean b, and apply convexity. For the upper bound write it
as `a+z integral s [(1-s)/(1-zs)] d nu`. The function in
brackets is concave, and the measure s d nu has mass m_1 and
mean c. Jensen yields the stated upper bound. The positive
remainders are exactly the identities audited in MAGMMoments.lean
after clearing denominators. The inequalities are strict for
the actual positive density when 0<z<1.

They are optimal given only the three moments of nu, among all
positive measures on [0,1]. The right two-node measure on b,1
with weights a/(1-b) and S-a/(1-b) attains the lower envelope
(the weight at 1 contributes zero for z<1). The left two-node
measure on 0,c with weights S-m_1/c and m_1/c
attains the upper one. All weights are positive by the strict
moment determinant and 0<b<c<1, and directly matching
m_0,m_1,m_2 proves admissibility. The lower infimal tightness
as a limiting bound also holds when the competing measures
cannot have an atom at 1: move that node to t<1 close to 1,
replace b by `(t m_1-m_2)/(t m_0-m_1)`, solve for weights by the
first two moments, and use continuity and equality of the
second moment (the nodes solve the needed quadratic identity).
At z=1 the actual tail is exactly S; the extension of the upper
envelope attains it, and the lower bound still holds by continuity.

For a numerical stopping interval replace the tail in
`U(r)=1/2+r (sum_{j<N}v_j z^j + R_N(z))`, z=r^2,
and put the upper error bound at the lower limit endpoint
`xi-d_gap U(r)`, where `d_gap=x^2-y^2` is distinct from
the coefficient d above. The interval width is exactly

$$
 d_{\rm gap}\,\frac{d(c-b) r^{2N+5}}{(1-br^2)(1-cr^2)}.
$$

The prior #333 polynomial certificate for these same prefix
coefficients has width `d_gap (S-a) r^(2N+1)`.
The new lower bound is at least the former lower bound and
the new upper bound at most the former upper bound, since
the one is increasing from a and the other increasing to S.
The rational envelope matches two more powers of z in its
width; unlike the exact polynomial certificate, its constants
also use v_(N+1). At r=0 the endpoints agree, and at r=1
use the exact known limit from #333. The functions used are
monotone in r, so if r is certified only in [r_lo,r_hi] one
can safely evaluate the lower U bound at r_lo and the upper
at r_hi. This changes only enclosures, not the underlying real
iteration. At N=4 and r=1/100, the new width divided by the former
width is exactly 209083746/3502806930668611661, about 5.97e-11;
the common physical gap cancels. The replay computes this ratio by
exact fractions, not floating-point estimates.

## 5. Verification boundary

The infinite measure, sharpness among measures and asymptotic
arguments above are paper scope. MAGMMoments.lean verifies the
stated rational algebraic identities and coefficient examples
without external axioms. replay.py independently checks the
hypergeometric quotient against the purely recursive Landen
series, the reflected difference table and Hankel tests, sharp
finite-moment extremizers, and outward-rounded direct MAGM
triple iteration against the rational stopping intervals.
No official checker or PR was claimed for this adjacent result.
