# A five-phase column moment bound: \(q<590^3\)

**Theorem (paper, same hypothesis as the existing 645 result).** Let \(p>q\) be odd primes and \(m\ge14\) be even. If \(p^3-p=q^m-q\), then
\[
q<590^3=205379000.
\]
This archive gives a complete mathematical argument with two independent
exact rational replays of the endpoint bounds, not a new Lean closed
chain. The last actual analytic Lean theorem remains \(q<645^3\)
([source and 707 audits](../20261231-cubic-645-full-verified-analytic/README.md)).
The old independently complete Lean finite prefix is still 576 q-grid
lanes. No new q interval was swept, no external runner was started, and
this is not an official submission.

## 1. Cubic scale, logs and the integer unit

Suppose \(t=q^{1/3}\ge590\), \(x=\log t>x_0=6.38012\). The cubic
\(P(X)=X^3-X+q\) is irreducible over \(\mathbb Q\): an integer
root would make the even integer \(X^3-X\) equal to the odd integer
\(-q\). Let its real root be \(\beta=-u\). Then \(t<u<t+1/(3t)\),
because \(u-t=u/(u^2+ut+t^2)\), and the other two roots have
modulus \(\sqrt{u^2-1}>t-1/t\). The equation gives
\((p-1)^3<q^m<p^3\), hence \(t^m<p<t^m+1\).

Since \(q\mid p(p-1)(p+1)\) and \(p\ne q\), choose \(s=\pm1\)
with \(p\equiv s\pmod q\). Set \(\eta=\beta-s\),
\(E=\beta^2+s\beta\), so \(\eta E=-q\).
In the order \(\mathbb Z[\beta]\), the quotient by the ideal
\((p-\beta)\) is \(\mathbb Z/(P(p))=\mathbb Z/(q^m)\).
As \(q\mid p-s\), this quotient kills \(\eta^m\). Thus
\[
U=\frac{(\beta-s)^m}{p-\beta}\in\mathbb Z[\beta],\qquad N(U)=1.
\]
The norm proves \(U\) is a unit even in this order (its integral
multiplication matrix has determinant 1). Under the ring evaluation
\(\beta\mapsto0\bmod q\) the denominator evaluates to \(s\) and the
even numerator to 1, so both \(U\) and \(U^{-1}\) evaluate to \(s\).
Put \(\alpha_1=U^3\), \(\alpha_2=(\beta-s)^3/(-q)=\eta^2/E\);
both have norm 1. On each embedding \(i\), use the exact small logs
\[
\ell_i=2\operatorname{Log}(1-s/\beta_i)-\operatorname{Log}(1+s/\beta_i),
\quad
\lambda_i=3\operatorname{Log}(1-\beta_i/p)+\log(p^3/q^m).
\]
Their exponentials are respectively \(\alpha_{2,i}\) and
\((p-\beta_i)^3/q^m\), and \(\alpha_{1,i}=\exp(m\ell_i-\lambda_i)\).
The complex logs are their power series about 1. From
\(\left|\operatorname{Log}(1+z)\right|\le |z|/(1-|z|)\), one has
\[
|\ell_i|<3.006/t,\quad
|\lambda_i|<5t^{1-m}<.001,\quad
|\ell_{\mathbb R}|>1/t.
\]
For the first estimate use \(3/(1-1/590-1/590^2)<3.006\).
For the second use \(u/t<1.001,\ u/p<.01,\ 3u/(p-u)<4t^{1-m}\),
and \(0<\log(p^3/q^m)<2t^{-2m}<t^{1-m}\). For the third,
\(\ell_{\mathbb R}=2\log(1+s/u)-\log(1-s/u)\); for the two signs
the absolute value exceeds \(2/(u+1)\) or \(2/u\), both \(>1/t\).

The real value \(U\) is positive and is not 1. Let \(\gamma\) be
\(U\) or \(U^{-1}\) with real value \(>1\). Its complex embedding
moduli are \(\gamma^{-1/2}\); \(N(\gamma-s)\) is a nonzero integer
divisible by \(q\) (reduction at \(\beta=0\) gives a zero factor of
the norm). Thus \(q\le N(\gamma-s)<8\gamma\), which gives
\(\gamma>16\), then \(N(\gamma-s)<2\gamma\). Since \(\log2<.7\)
and \(3\log\gamma=|m\ell_{\mathbb R}-\lambda_{\mathbb R}|\),
\[
 m>\frac{t}{3.006}(9x-2.101)>m_0=10856. \tag{1}
\]

## 2. Five phases, rank and the same minor

All terminating decimals here are exact rationals. Choose
\[
 L=5,\ \rho=13.95,\ \mu=.55,\ c_0=7.255,\ r_0=5.3301,\ s_0=.1297,
\quad K=\lceil mx/c_0\rceil,\quad N=5K,
\quad R=\lceil r_0x\rceil,\quad S_2=\lceil s_0m\rceil,\quad S=S_2+4 .
\]
With \(r_+=r_0+1/x_0\), \(s_+=s_0+5/m_0\) and \(Q_0=r_+s_+c_0/5\), the exact checks give
\(K>K_0=9546,\ R\ge35,\ R<6x,\ N<mx,\ S<s_+m<m\),
\(r_0s_0c_0>5\), and
\[
 RS_2>5(K-1),\qquad 1<Q_0,\qquad Q=RS/N<Q_0.
\]
The matrix rows are \((k,l)\in[0,K)\times[0,5)\), and the
column entries at \((r,w)\in[0,R)\times[0,S)\) are
\(\binom{rm+w}{k}\alpha_1^{lr}\alpha_2^{lw}\).

Here is why rank is unaffected by the odd number of phases. A row
relation groups into polynomials \(P_l\) of degree \(<K\) by the
binomial basis. Keep the \(d\le5\) nonzero polynomials. Each base
position \((r,w)\in[0,R)\times[0,S_2)\) admits shifts \(a=0,\ldots,d-1\)
in \(w\); none leaves \(S=S_2+4\). The matrix polynomial with entries
\(P_l(X+a)(\alpha_2^l)^a\) then has at \(X=rm+w\) a nonzero right
null vector with coordinates \(\alpha_1^{lr}\alpha_2^{lw}\). Its
leading coefficient is a nonzero product of polynomial leading
coefficients times a Vandermonde: the real \(\alpha_2\) is positive
and not 1, so its powers are distinct. Its degree is at most
\(d(K-1)\). However \(S_2\le m\) makes all the \(RS_2\) actual nodes
\(rm+w\) distinct, and \(RS_2>5(K-1)\). This contradiction proves
full row rank. Choose an actual nonzero \(N\)-column minor \(\Delta\).
Apply the three embeddings to that one minor, not three independently
selected minors. This also exactly matches the generic \(\{K,L\}\)
rank stack previously kernel checked.

For \(\tau_a=l_a-2\), the weights are \(-2,-1,0,1,2\), each with
multiplicity \(K\). Let \(F_B(n)=\sum_{j<n}\lfloor j/B\rfloor\).
Among distinct selected columns, each first coordinate occurs at most
\(S\) times, so the sum of any \(n\) first coordinates is at least
\(F_S(n)\) (sort, then use \(x_j\ge\lfloor j/S\rfloor\)).
Reflection gives the upper bound \(n(R-1)-F_S(n)\).
For \(n=uS+v\) the identity
\(2S F_S(n)=n^2-Sn+v(S-v)\) gives a lower bound \(n^2-Sn\).
Writing the five signed weights as the sum of the top-minus-bottom
one band and top-minus-bottom two bands gives, for every permutation
\(\pi\) of the selected columns,
\[
 S\left|\sum_a\tau_a r_{\pi(a)}\right|
 \le 3KRS-5K^2 .
\]
The swapped version uses \(R,w\). Let \(g=.6-.2/Q_0<.41\);
since \(Q<Q_0\), the two permutation sums are bounded by
\(G_1=gNR\), \(G_2=gNS\), respectively. The exponent spread of
\(\alpha_2\) in \(\Delta\) is at most \(2G_2\). Factor the minimum
\(\alpha_2\) exponent out (norm 1), and clear the remaining
denominators by \(E^D\), where \(D\) is that integer spread. As
\(N(E)=q^2\), the resulting nonzero integral norm gives
\[
 |N(\Delta)|\ge q^{-2D}\ge q^{-4G_2}. \tag{2}
\]

## 3. The new linear-plus-quadratic column potential

Let \(W=(R-1)m+(S-1)\), \(z_j=(r_jm+w_j-W/2)/m\),
\(v_j=|2mz_j/W|\), \(P_0=(K-1)N/2\), and
\[
 b_0=(W/2)\left(\prod_{k=1}^{K-1} k!\right)^{-2/[K(K-1)]}.
\]
Use the same triangular change in each \(l\) block from the binomial
basis to \((X-W/2)^k/k!\). The centered determinant is
\[
 F_i(Z,Y)=\det\left[
  (mZz_j)^{k_a}/k_a!\ \cdot
  \exp(Z\tau_a m\ell_i z_j-Y\tau_a r_j\lambda_i)
  \right]_{a,j}.
\]
The exact central factor is
\[\Delta_i=\exp(2(\sum_jr_j)(m\ell_i-\lambda_i)+2(\sum_jw_j)\ell_i)F_i(1,1).\]
Indeed the extra row-centering constants have product 1 by
\(\sum_a\tau_a=0\). The central factor shown has modulus product 1
across all three embeddings by the two norm-one identities.
Any nonzero \(Z^D Y^C\) coefficient has \(N\) distinct pairs
\((d,c)\) from the expansion of the rows
\((z_j^d r_j^c)_j\). If \(h_c\) is the count with second index \(c\),
then \(D\ge\sum_c h_c(h_c-1)/2\). Completing squares for \(c=0,1\),
with centers \((1+\mu)N/2,(1-\mu)N/2\), and using
\(\mu c\ge(1+\mu)/2\) for \(c\ge2\), yields
\[
 D+\mu NC\ge H=(\sigma N^2-N)/2,\qquad
 \sigma=1-(1-\mu)^2/2=719/800 .
\]
It does not require \(L\) even. At Taylor radii \(\rho,\rho^{\mu N}\)
the first exponential divided by \(NK/2\), together with its column
power, is bounded rowwise by \(2(k/K)\log v+A|\tau|v\),
where \(A=2.7591\) because
\(\rho|\ell_i|W/K<\rho(3.006)c_0(r_0+s_+/x_0)/590<A\).

The improvement is to reserve the **nonnegative column penalty**
\(a v+b v^2\), with \(a=3.45,b=1.93\), instead of a pure
quadratic. For \(\tau=0,1,2\) and \(d\in[0,1]\), put
\[
 u_\tau(d)=\sup_{0<v\le1}(2d\log v+(A\tau-a)v-bv^2).
\]
For any chosen \(v_0>0\) the logarithm tangent gives the explicit
upper bound
\[
 2d(\log v_0-1)+ \max_{0\le v\le1}(Bv-bv^2),\qquad
 B=A\tau-a+2d/v_0.
\]
The last maximum is \(0,B^2/(4b),B-b\) in the intervals
\(B\le0,\ 0<B<2b,\ B\ge2b\). Both replays check every one of the 63
stored rational bounds at \(d=j/20\) using independent exact
logarithm tails. The supremum is convex in \(d\) (affine functions
before the supremum), so its node majorants interpolate above it.
The verified node tables are nonincreasing. The mean over \(k/K\)
is at most the trapezoid integral of the majorant plus the endpoint
spread divided by \(K_0\) (decreasing Riemann sums). The weights
across magnitudes \(0,1,2\) are \(1/5,2/5,2/5\). This bounds the
total normalized row term by the rational sum in the replays.

For the column term, over the entire rectangle write
\(v=|(1-\theta)X+\theta Y|\), where \(X=2r/(R-1)-1\) and
\(Y=2w/(S-1)-1\) are centered uniformly spaced grids and
\(\theta=(S-1)/W<s_+/(35-1)=\theta_0<1/2\).
Direct paired summation gives
\(\operatorname{mean}|X|=R/(2(R-1))\) if \(R\) is even and
\((R+1)/(2R)\) if odd; hence it lies between \(1/2\) and
\(35/(2\cdot34)\). The triangle inequality and \(|Y|\le1\)
then give \(\operatorname{mean}v\le E_0=35/(2\cdot34)+\theta_0/2\).
Cross terms in the square average vanish, and
\(\operatorname{mean} X^2=(R+1)/(3(R-1))\le D_0=36/(3\cdot34)\).
Using \(\operatorname{mean}Y^2\le1\), the total square average is
at most \(D_0\), because \((1-\theta)^2D_0+\theta^2\le D_0\)
for \(D_0\ge1/3\), \(0\le\theta\le1/2\).
Every selected column is distinct, \(a v+bv^2\ge0\), and \(RS/N<Q_0\).
Its normalized selected column sum is at most
\(Q_0(aE_0+bD_0)\). Write \(J\) for this plus the row term.
A zero column coordinate with positive row degree contributes a
zero permutation term; at degree zero use continuity.

## 4. Uniform Taylor error and exact strict terminal comparison

Let \(a_*=7.248>\mu L\log\rho\). Since \(5G_1<13mx^2\), for
nonzero \(\lambda_i\) the log of the other exponential magnitude
budget satisfies
\[
 \log(\rho^{\mu N}|\lambda_i|G_1)
 <a_*+3+(1-(1-a_*/c_0)m)x+\log m+2\log x.
\]
For zero \(\lambda_i\) the budget is zero already. The exact
checks show \((1-a_*/c_0)m_0>6.7\), \(\log m_0<1.5x_0\),
\(2\log x<x\) for \(x\ge x_0>4\), and
\(a_*+3+(2+1.5-6.7)x_0<0\).
The decreasing function \(\log m/m\) gives a uniform negative bound,
so the cost of this Taylor factor is \(<e\).

Use the finite permutation formula followed by the absolutely
convergent bivariate majorant and the weighted vanishing:
\[
 |F_i(1,1)|\le \rho^{-H}N!\,\rho^{P_0} b_0^{P_0}
                    \exp((NK/2)J+1).
\]
Product over the same minor and comparison with (2) yield
\[
(\sigma L-1)\log \rho\ \le\
 \frac{2\log N}{K}+\frac{2}{NK}
 +\frac{K-1}{K}\log b_0+J+\frac{8G_2 x}{NK}. \tag{3}
\]
For reference, summing \(\log k!\ge k\log k-k+1\), and bounding
\(\sum_{k<K} k\log k\) below by
\(\int_1^K u\log u\,du-K\log K\), gives
\(\log b_0\le\log(W/(2K))+1.5+(\log K+.5)/K\);
the bound follows algebraically using
\(\log K\le 2(K-1)\).
Use \(W/(2K)<c_0(r_0+s_+/x_0)/2\) and decrease the small
\(\log K/K\) type terms to \(K_0\). The proposed upper bound on the
factorial term is positive, so it also bounds the term in (3)
multiplied by \((K-1)/K\). The norm term in (3) is at most
\(8g c_0 s_+\).

The exact Python atanh-tail replay and the exact Node
\(-\log(1-h)\)-tail replay independently verify
\[
 \text{RHS of (3)}<9.205<9.2076<(\sigma L-1)\log\rho .
\]
The separated strict margin is 0.0026 after including the factorial,
finite Riemann-sum loss, Taylor exponential error, and norm debt.
The 63 nodes concern only the fixed convex row potential: the exact
trapezoid bound extends to every row degree, and (1) and each bound
using \(x_0,m_0,K_0,R\ge35\) apply on the complete half-line
\(t\ge590\). Thus the contradiction is not a sampling in \(t\) or \(m\).

For the eligible grid \(q=25+24j<205379000\) there are exactly
\(8,557,458\) initial lanes, \(2,623,213\) fewer (about \(23.46\%\))
than below \(645^3\). The old 576-lane Lean finite proof remains
unchanged. Neither the reduced range nor the earlier first-billion
external sweep is a single complete registered Lean proof.
