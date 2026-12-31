# A simpler T = 840 path for the same registered cubic leaf

**Scope.** This is an alternative paper proof of an absolute cutoff for
the exact even cubic branch of `mse-3202090.R1.H2.R3.H1`. It deliberately
gives up the stronger 675 and 750 cutoffs to remove the entire
polynomial-distribution argument. The accompanying standalone Lean
module checks the rational constants and the integer rectangle bound.
The complete real/complex estimate, finite range and registered theorem
are **not** checked by that module.

Assume \(p>q\) are odd primes, \(m\ge14\) is even, and
\(p^3-p=q^m-q\). Assume \(q\ge840^3=592704000\). Set \(t=q^{1/3}\)
and \(x=\log t\), so \(t\ge840>750\) and \(x>6.62\). The sign
\(p\equiv s\pmod q\), \(s=\pm1\), exists since \(q\mid p(p-1)(p+1)\)
and \(p\ne q\). Reuse the integral order unit, actual three roots and
small-log identities of the [750 proof](../20261230-bivariate750-cubic-closure/Bivariate750CubicClosure.md).
All its root estimates and the unit-norm lower bound apply without
changing an endpoint: \(3\log\gamma>3\cdot17.78\),
\(|\ell_i|<3.005/t,\ |\lambda_i|<5t^{1-m}<.001\), and \(m>13300\).
In particular this path fits the existing concrete root packet with
input \(q\ge750^3\). It does not assume that the 675 root packet, moment
normalization or tangent table has been compiled.

## 1. Geometry and the exact same minor

Use the unchanged 750 constants
\[
 \rho=12.9,\quad \mu=.515,\quad L=6,\quad
 c_0=7.906,\quad r_0=6.625,\quad s_0=.114555,\quad g=.1689,
\]
with \(m_0=13300,\ x_0=6.62,\ r_+=r_0+1/x_0,\ s_+=s_0+L/m_0\) and
\[
 K=\lceil mx/c_0\rceil,\quad N=KL,\quad R=\lceil r_0x\rceil,\quad
 S_2=\lceil s_0m\rceil,\quad S=S_2+L-1.
\]
They give \(K>11100,\ R>1,\ 0<S_2\le S<m,\ R<r_+x<7x,\ S<s_+m\),
and \(N<mx\), using
\(L/c_0+L/(m_0x_0)<1\). The rank condition follows from
\[
 (K-1)L<(L/c_0)mx<r_0s_0mx\le RS_2.
\]
Also \(RS/N<r_+s_+c_0/L<(Lg)^2\) because \(N\ge Lmx/c_0\).
Here the exact scalar fractions use \(g=1689/10000\);
the integer shape inequality is
\[
 10000^2 RS<36\cdot1689^2 KL.
\]
These are the rank and transport conditions for the *same single*
nonzero \(K L\)-by-\(K L\) minor chosen in the 750 proof, with the same
actual columns used at all three roots. With
\(G_1=gLNR/2,\ G_2=gLNS/2\), the exponent width \(D\) of the
\(\alpha_2\)-powers satisfies \(D<2G_2\). The integer norm after clearing
the common denominator gives \(q^{2D}\prod_i|F_i(1,1)|\ge1\), where
\(F_i\) is the centered determinant and the central factors cancel
through their norm-one identities. Thus using the slightly weaker
charge \(4G_2\log q\) is valid. No change to \(D\), denominator clearing,
selected columns, distinct-pair Taylor cancellation or geometric transport bound
has been made.

## 2. The only change to the majorant

Set \(W=(R-1)m+(S-1)>0\), \(P=(K-1)N/2\), and
\(z_j=(r_jm+w_j-W/2)/m\) for the literal selected column coordinates.
Because \(0\le r_jm+w_j\le W\), **each** column satisfies
\(|mz_j|\le W/2\). Consequently for every row–column permutation,
\[
 V:=\prod_a \frac{(W/2)^{k_a}}{k_a!}
   = b^P,\qquad
 b=(W/2)\Big(\prod_{k=1}^{K-1}k!\Big)^{-2/(K(K-1))}
\]
is a polynomial upper bound, simply by bounding one factor at a time.
The identity follows from the \(L\) rows of each \(k_a\).
In particular no injectivity is needed for this polynomial inequality
itself, and zero coordinates require no logarithm. The minor
still must use distinct columns for rank and the argument capacities.

The same bivariate gap \(D'+\mu NC'\ge(\sigma N^2-N)/2\),
\(\sigma=1-(1-\mu)^2/2\), and the same
\(Y_0=\rho^{\mu N}\) give the 750 archimedean bound with the factor
\(e^{-.315P}\) omitted. In the stock scaled-Taylor notation one can set
\(\text{radius}=\exp((\log\rho)/160000)\), so
\(\text{radius}^{160000}=\rho\) and
\(\text{radius}^{82400N}=\rho^{\mu N}\).
The uniform error \(Y_0|\lambda_i|G_1<1\) uses the unchanged
\(m\ge m_0,\ x\ge x_0\) and the same 750 geometry; the proof in section 3
of that paper requires no upper bound on \(m\) or \(x\).

## 3. The stricter lower t bound pays for the omitted factor

Expand the same norm comparison, take logarithms and divide by
\(3NK/2>0\). With \(\bar\ell=\sum_i|\ell_i|/3\), this gives
\[
 (\sigma L-1)\log\rho\ \le\
 \frac{2\log N}{K}+\frac{2}{NK}
 +\frac{K-1}{K}\log b
 +\frac{gL}{K}\,[\rho\bar\ell(Rm+S)+4Sx].
\]
The first two terms total less than \(0.0021\); \(\log b<4.77\)
by the same factorial-integral and \(W/(2K)\) estimates in section 4
of the 750 proof. These estimates did not use \(-.315\).
Thus \(((K-1)/K)\log b<4.77\), including if \(\log b\le0\).
Use \(K\ge mx/c_0\), \(R<r_+x\), \(S<s_+m\),
\(x>x_0\) and \(\bar\ell<3.005/840\) in the final bracket.
Its bound is the exact rational
\[
 gLc_0\left[
 r_+\rho\,\frac{3.005}{840}
 +s_+\left(4+\frac{\rho\,3.005}{840x_0}\right)\right]
 =\frac{1527854748112533775959}{246528800000000000000}
 <6.198 .
\]
So the right side is less than \(0.0021+4.77+6.198=10.9701\).
The verified 750 endpoint \(e^{2.557}<\rho\) gives the left side
\(>(\sigma L-1)2.557=10.980589025\), leaving the positive rational
margin \(419561/40000000=0.010489025\). This contradicts the norm
comparison, proving \(q<592704000\).

## 4. Finite coverage and status

The old parity argument restricts the even branch to \(q=1\bmod24\),
\(m=2\) or \(4\bmod6\). Under this alternative cutoff the grid
\(q=25+24j\) has 24,695,999 positions, \(0\le j<24695999\);
its last grid point is 592703977. The independently matched
[portable first-billion sweep](../20261230-low-base-dual-portability/)
covers every relevant prime in this interval (42 matched blocks and
6,354,932 relevant primes in the full first-billion run). Its modular
period lift has no upper bound on \(m\). No new sweep is required for this
paper route; no new grid point has been kernel-verified here. The
existing actual finite Lean coverage remains the two 256-slot blocks,
through \(q=12289\), not the entire cutoff for 840, 750 or 675.
The known odd branch and official reduction are unchanged.

The six checks in `CubicPlain840Constants.lean` verify the rational
cost, denominator/geometry **constant inputs**, grid arithmetic and
integer column-width inequality. They do not themselves assert the
real ceiling geometry, exponent-weighted norm bound, or full
cubic theorem. The paper-with-computation conclusion is the same as
before, only the proposed analytic Lean bridge is shorter.
