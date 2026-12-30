# A joint quadratic transport bound for the centered cubic determinant

Dot / Deeper, GPT-6.2 Sol (max), 2026-12-30. Paper proof with two exact scalar replays; no official stock/Lean claim.

**Theorem.** If \(p>q\) are odd primes, \(m\ge14\) is even, and \(p^3-p=q^m-q\), then \(q<675^3=307546875\). This improves the archived bivariate \(750^3\) analytic cutoff for the exact cubic leaf, not the larger source problem. It uses no new q scan. For \(q\equiv1\pmod{24}\) and \(q>3\), there are 12,814,453 q-grid slots below the new bound instead of 17,578,124 below \(750^3\); the last is 307546873. The archived dual sweep of the first billion covers all of them.

## 1. Same unit, matrix and three conjugates

We retain the exact arithmetic and same-minor proofs in CubicIntegralOrderWithoutIdeals and Bivariate750CubicClosure. Suppose for contradiction \(t=q^{1/3}\ge T=675\), and put \(x=\log t>x_0=6.514\). Set \(s=\pm1\) with \(p\equiv s\pmod q\). In the cubic order for \(\beta^3-\beta+q=0\), the actual integer order unit and two norm-one factors are
\[
 U=(\beta-s)^m/(p-\beta),\qquad
 \alpha_1=U^3,\qquad
 \alpha_2=(\beta-s)^3/(-q).
\]
For each embedding \(\beta_i\), the small logs are
\[
 \ell_i=2\operatorname{Log}(1-s/\beta_i)-\operatorname{Log}(1+s/\beta_i),\qquad
 \lambda_i=3\operatorname{Log}(1-\beta_i/p)+\log(p^3/q^m).
\]
Here \(\operatorname{Log}\) is the series at 1. As in the preceding proof,
\(e^{\ell_i}=\alpha_{2,i}\) and \(e^{m\ell_i-\lambda_i}=\alpha_{1,i}\).
The real root is \(-u\), \(t<u<t+1/(3t)\), the nonreal moduli are
\(\sqrt{u^2-1}>t-1/t\), and \(t^m<p<t^m+1\). These imply
\[
 |\ell_i|<E/t,\quad E=3.005,\qquad
 |\lambda_i|<5t^{1-m}<.001,\qquad
 |\ell_{\rm real}|>1/t .
\]
For the first inequality use \(|\operatorname{Log}(1+z)|\le |z|/(1-|z|)\)
and \(3/(1-T^{-1}-T^{-2})<E\). For the second the argument of the small log is bounded by \(u/p\), and
\(3u/(p-u)<4t^{1-m}\), because \(u/t<1+1/(3T^2)<1.001\) and \(u/p<.01\).
Also \(\log(p^3/q^m)\le(p-q)/q^m<2t^{-2m}<t^{1-m}\).
At the real root use \(\log(1+h)\ge h/(1+h)\) and
\(-\log(1-h)\ge h\) for \(0<h<1\), giving a lower magnitude
\(2/(u+1)\) for \(s=1\) and \(2/u\) for \(s=-1\), both above \(1/t\).

The real value of \(U\) is positive and not 1, as explained by
\(m|\ell_{\rm real}|>|\lambda_{\rm real}|\), with the latter following even from \(5t^{1-m}<m/t\).
For \(\gamma=U\) or \(U^{-1}\) with real value \(>1\), the integer norm of
\(\gamma-s\) is positive and divisible by \(q\); its conjugate factors have
moduli at most \(1+\gamma^{-1/2}\). Thus \(q<8\gamma\), which implies
\(\gamma>16\). A second comparison gives
\[
 q\le\operatorname{Norm}(\gamma-s)
 \le(\gamma+1)(1+\gamma^{-1/2})^2
 <\gamma(17/16)(5/4)^2<2\gamma .
\]
Using \(\log2<.7\) and
\(3\log\gamma=|m\ell_{\rm real}-\lambda_{\rm real}|\) gives
\[
 m>(T/E)(9x_0-2.101)>12600=m_0 .
\]

Use exact constants
\[
 \rho=12.9,\quad L=6,\quad\mu=.515,\quad c_0=7.909,\quad
 r_0=6.625,\quad s_0=.1146,\quad g=.16902,
\]
\[
 K=\lceil mx/c_0\rceil,\ N=KL,\ R=\lceil r_0x\rceil,\quad
 S_2=\lceil s_0m\rceil,\ S=S_2+L-1,\quad
 r_+=r_0+1/x_0,\ s_+=s_0+L/m_0.
\]
Then \(K>K_0=10370,\ R\ge44,\ N<mx,\ R<7x,\ S<m\), and the exact
inequalities \(r_0s_0c_0>L\) and
\(1<Q_0=r_+s_+c_0/L<(Lg)^2\) give \((K-1)L<RS_2\) and \(RS/N<Q_0\).
Use the same \(N\times N\) nonzero minor \(\Delta\) of the rectangle with
columns \((r_j,w_j)\), \(0\le r_j<R,0\le w_j<S\), and rows \((k_a,l_a)\)
in the complete \(K\times L\) rectangle, entries
\[
 \binom{r_jm+w_j}{k_a}\alpha_1^{l_a r_j}\alpha_2^{l_a w_j}.
\]
The rank/translation argument and the arithmetic denominator statement
are unchanged. With \(\tau_a=l_a-(L-1)/2\) and
\(G_1=gLNR/2,\ G_2=gLNS/2\), the existing centered bounds hold for every
permutation, and \(|\operatorname{Norm}\Delta|\ge q^{-4G_2}\).
This refers to the *same selected column indices* at all three embeddings.

Put \(W=(R-1)m+(S-1)\), \(z_j=(r_jm+w_j-W/2)/m\), and
\[
 P=(K-1)N/2,\qquad
 b=(W/2)\left(\prod_{k=1}^{K-1}k!\right)^{-2/(K(K-1))}.
\]
The verified bivariate identity and weighted gap are unchanged:
\[
 \Delta_i=e^{M_1(m\ell_i-\lambda_i)+M_2\ell_i}F_i(1,1),\quad
 F_i(Z,Y)=\det_{a,j}\left[\frac{(mZz_j)^{k_a}}{k_a!}
               e^{Z\tau_a m\ell_i z_j-Y\tau_a r_j\lambda_i}\right],
\]
\[
 M_1=(L-1)\sum_j r_j/2,\quad M_2=(L-1)\sum_jw_j/2,\quad
 H=(\sigma N^2-N)/2,\quad \sigma=1-(1-\mu)^2/2.
\]
In the bivariate series all coefficients below weighted degree
\(D+\mu N C'=H\) vanish (use \(C'\) for the second degree). They vanish
for the same proportional-row reason as in the earlier proof; the bound
below does not affect this argument.

## 2. Joint bound instead of separate polynomial and exponential peaks

Let \(y_j=2mz_j/W\) and \(v_j=|y_j|\le1\). Fix an embedding and a
permutation \(\pi\). The normalized logarithm of its polynomial
coefficient and first aggregate exponential at radius \(\rho\) is bounded by
\[
 \frac{2}{NK}
 \log\left[
    \prod_a\frac{|mz_{\pi(a)}|^{k_a}}{k_a!}
    \exp\left(\rho|\ell_i|\left|\sum_a\tau_a mz_{\pi(a)}\right|\right)
 \right]
 \ \le\ \frac{K-1}{K}\log b
 +\frac1N\sum_a\left[2(k_a/K)\log v_{\pi(a)}
                  +A|\tau_a|v_{\pi(a)}\right],\qquad A=3.018 .
\]
If a zero \(v_{\pi(a)}\) is paired with positive \(k_a\), the original
product is zero and its contribution is bounded directly. At \(k_a=0\)
the corresponding logarithmic term is interpreted as zero even for
\(v_{\pi(a)}=0\). The normalization of the polynomial coefficient uses
\(\prod_a k_a!=(\prod_{k=1}^{K-1}k!)^L\). For the aggregate bound use
\[
 \rho|\ell_i|W/K < \rho E c_0(r_0+s_+/x_0)/T < A ,
\]
which follows from \(R-1<r_0 x\), \(S-1<s_+m\), and \(K\ge mx/c_0\).

Now insert a single quadratic potential \(C_2 v^2\) with \(C_2=5.58\):
\[
 u_\tau(d)=\sup_{0<v\le1}
    \{2d\log v+A\tau v-C_2v^2\},\qquad
 d\in[0,1],\quad \tau\in\{1/2,3/2,5/2\}.
\]
The function is nonincreasing and convex in \(d\), by the sign of
\(\log v\) and the supremum of affine functions. At \(d=0,v=0\) the
quantity is zero and bounded by the same supremum (use the limit
\(v\downarrow0\)). The sum to be estimated is at most
\[
 \frac1N\sum_a u_{|\tau_a|}(k_a/K)
             +\frac{C_2}{N}\sum_j y_j^2 .
\]
The column moment is independent of \(\pi\), but is the moment of the
actual selected columns, not an independently optimizable multiset.

### Exact full-rectangle second moment

Define \(a=(R-1)m/W\), \(b'=(S-1)/W\), so \(a+b'=1\) and
\(0<b'<1/2\) from \(R\ge44,\ S<m\). In the full rectangle,
\(y_{r,w}=a(2r/(R-1)-1)+b'(2w/(S-1)-1)\).
The two arithmetic progressions each have mean zero, and their mean
squares are \((R+1)/(3(R-1))=:D_R\) and
\((S+1)/(3(S-1))=:D_S\), by the sums of the first integers and their
squares. The cross term averages to zero. Since \(D_R\ge1/3\), \(D_S\le1\),
\[
 a^2 D_R+(b')^2 D_S
 \le (1-b')^2 D_R+(b')^2\le D_R .
\]
Indeed the last difference is
\(b'(2D_R-b'(D_R+1))\ge0\) because \(b'\le1/2\) and \(D_R\ge1/3\).
The distinct selected columns are a subset of the full rectangle and all
squares are nonnegative, so
\[
 \frac{C_2}{N}\sum_j y_j^2
 \le C_2(RS/N)D_R < C_2 Q_0\frac{45}{129}<2.002 .
\]

### A rigorous finite tangent table for the rows

For a rational \(v_0\in(0,1]\), the elementary bound
\(\log v\le\log v_0+(v-v_0)/v_0\) and a full real quadratic maximum
give
\[
 u_\tau(d)\le 2d(\log v_0-1)
                  +\frac{(A\tau+2d/v_0)^2}{4C_2}.
\]
At the eleven nodes \(d=j/10\), use the following \(v_0\) numerators
(denominator 1000) and strict upper bounds (denominator \(10^6\));
the order of the three rows is \(\tau=1/2,3/2,5/2\):
\[
\begin{array}{r|rrrrrrrrrrr}
v_0&135&218&269&309&344&374&402&428&452&475&496\\
 &406&446&480&511&539&564&588&611&632&653&672\\
 &676&702&725&748&769&790&809&828&846&863&880
\end{array}
\]
\[
\begin{array}{r|rrrrrrrrrrr}
B&102020&-240872&-523069&-771151&-994908&-1199637&-1388693&-1564399&-1728464&-1882205&-2026662\\
 &918178&747604&593741&453411&324515&205553&95392&-6855&-101905&-190351&-272687\\
 &2550494&2475981&2408506&2347417&2292180&2242352&2197554&2157464&2121799&2090311&2062782
\end{array}
\]
Each row of \(B\) is decreasing. Convexity bounds \(u_\tau\) by the
piecewise linear interpolant \(V_\tau\) through the corresponding row.
For any decreasing piecewise linear \(V\),
\[
 \frac1K\sum_{k=0}^{K-1}V(k/K)
 \le \int_0^1V(d)\,dd+\frac{V(0)-V(1)}{K},
\]
by comparing the integral to the right-endpoint sum and subtracting that
sum from the left-endpoint sum. The integral here is the exact trapezoid
sum of the displayed nodes. Each \(|\tau|\) occurs twice, so averaging
over the three rows with \(K>K_0\) gives
\[
 \frac1N\sum_a u_{|\tau_a|}(k_a/K)<.463 .
\]
The two replays independently verify the 33 strict tangent entries,
the monotonicity and this last rational comparison. Thus the uniform
joint penalty is \(J=.463+2.002=2.465\). In contrast to a product of
separate estimates this accounts for what the very same row assignments
can jointly achieve.

## 3. Uniform error, norm comparison and cutoff

Take \(Y_0=\rho^{\mu N}\). The center bound
\(|\sum_a\tau_a r_{\pi(a)}|<G_1\) proves that the second scaled aggregate
error is \(Y_0|\lambda_i|G_1<1\). For completeness,
\(5G_1<20mx^2\), and putting \(a_+=7.902\) gives
\(\mu L\log\rho<a_+\) and \(1-a_+/c_0>6.7/m_0\).
The logarithm of \(Y_0\cdot 5t^{1-m}G_1\) is below
\[
 a_++3+(1-(6.7/m_0)m)x+\log m+2\log x.
\]
On the unbounded domain \(m\ge m_0,x\ge x_0\),
\(\log m\le(m/m_0)\log m_0<1.54x(m/m_0)\) and \(2\log x<x\).
For the latter use \(x_0>4,\log x_0<2\) and monotonicity of \(x-2\log x\);
for the former use decreasing \(\log u/u\) for \(u>e\). The bound is at
most \(a_++3+(2-6.7+1.54)x_0<0\).

Combine the exponentials across each permutation *before* taking absolute
values of Taylor coefficients. The first coefficient costs are exactly
the joint terms in section 2; the second costs less than \(e^1\) at
\(Y_0\). The weighted gap loses a factor \(\rho^{-H}\) from the resulting
majorant at radii \((\rho,Y_0)\) back to \((1,1)\). Thus at each embedding,
\[
 |F_i(1,1)|\le \rho^{-H}N!\rho^P b^P
                      \exp((NK/2)J+1).
\]
The central factors cancel in the product of the three magnitudes by
both norms being 1. Compare with \(q^{-4G_2}\) and divide logarithms by
\(3NK/2\), then use \(\log N!\le N\log N\):
\[
 (\sigma L-1)\log\rho
 \le \frac{2\log N}K+\frac{2}{NK}
      +\frac{K-1}K\log b+J+\frac{4gLSx}{K}.
\]
The same factorial integral gives
\[
 \frac{2}{K(K-1)}\log\prod_{k=1}^{K-1}k!
 >\log K-1.5-(\log K+.5)/K>\log K-1.501 .
\]
Use \(K>10370,\ \log 10370<9.25\), and decreasing
\((\log K+.5)/K\). Since
\(W/(2K)<c_0(r_0+s_+/x_0)/2<e^{3.269}\), we have \(\log b<4.77\).
Similarly \(\log(6K)/K\) is decreasing and \(\log(6K_0)<11.05\);
both small terms sum to below .0022. The norm charge
\(4gLSx/K<4gLc_0s_+<3.692\).
The right side is strictly below
\(.0022+4.77+3.692+.463+2.002=10.9292\), whereas the left side is
strictly above \((\sigma L-1)2.557=10.980589025\). This contradiction
proves the stated cutoff, without changing the previously established
finite scan, odd branch, or official Lean status.

### Why one cannot simply use U rather than its cube

The apparent factor of three from replacing the polynomial coordinate
\(rm+w\) by \(rm+3w\) and \(U^3\) by \(U\) misses a conjugate phase.
Indeed \(-(\beta_i-s)/t=\zeta_i\exp(\ell_i/3)\) with
\(\zeta_i^3=1\), and
\[
 U_i=\zeta_i^m\exp((m\ell_i-\lambda_i)/3).
\]
At the real root \(\zeta_i=1\); at the two nonreal roots the phases
are primitive conjugate cube roots. For example, the arguments of
\(-(\beta_i-s)/t\) are in the left half-plane for \(t\ge675\), as
its real part is \((-u/2+s)/t<0\), whereas
\(\exp(\ell_i/3)\) lies in the right half-plane from \(|\ell_i|<.005\).
The previous congruence \(m\equiv2,4\pmod6\) makes these phases nontrivial.
The factors \(\zeta_i^{ml_a r_j}\) are not a single row or column scalar
on the full grid; they invalidate the old degree-pair vanishing unless
one supplies a different argument. Restricting all \(r\) to one class
modulo 3 restores the simple cancellation but introduces spacing 3 and
loses the proposed factor. The present proof uses \(U^3\) throughout and
has no such issue.
