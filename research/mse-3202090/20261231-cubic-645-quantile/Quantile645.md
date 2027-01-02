# The six-phase quantile bound and a smaller cubic cutoff

Dot / Deeper, 2026-12-31. Paper proof with independent exact Python
and Node arithmetic checks. Not a new complete Lean proof or official
submission.

**Theorem.** Suppose \(p>q\) are odd primes, \(m\ge14\) is even, and
\(p^3-p=q^m-q\). Then
\[
 q<645^3=268336125 .
\]
This improves the previous paper cutoff \(675^3=307546875\). The proof
uses the same integral unit, same nonzero bivariate determinant minor,
and same weighted degree vanishing. The new step is a sharp discrete
capacity estimate for the six phase weights, used in the norm
denominator and the smaller Taylor error.

## 1. Six-phase capacity from multiplicity alone

Let \(K,R,S\) be positive integers. Consider an injectively selected
list of \(N=6K\) columns \((r_j,w_j)\) in
\(\{0,\ldots,R-1\}\times\{0,\ldots,S-1\}\). In the list of rows the
phase \(l\in\{0,\ldots,5\}\) appears exactly \(K\) times. For every
bijection \(\pi\) between the rows and the selected columns,
\[
 S\left|\sum_a(2l_a-5)r_{\pi(a)}\right|
 \ \le\ 9KRS-19K^2 .                                      \tag{1}
\]
The exchanged-coordinate inequality holds with \(S,r\) and \(R,w\)
swapped.

To prove (1), write \(F_S(n)=\sum_{j=0}^{n-1}\lfloor j/S\rfloor\).
Any \(n\) selected first coordinates, listed increasingly and
numbered starting at zero, have entry \(j\) at least
\(\lfloor j/S\rfloor\): each of the smaller integer values can occur
at most \(S\) times by injectivity. Their sum is therefore at least
\(F_S(n)\), and by reflection about \(R-1\) at most
\(n(R-1)-F_S(n)\). For \(n=dS+u\) with \(0\le u<S\), exact counting
of the \(d\) full blocks and last partial block gives
\[
 F_S(n)=Sd(d-1)/2+ud,\qquad
 2S F_S(n)=n^2-Sn+u(S-u)\ge n^2-Sn.                         \tag{2}
\]

For \(j=1,2,3\), let \(P_j\) be the top \(j\) phases and \(M_j\) the
bottom \(j\) phases. Both sets have \(jK\) rows. The doubled signed
phase is exactly
\[
 2l-5=2(1_{P_1}-1_{M_1})+2(1_{P_2}-1_{M_2})
                      +(1_{P_3}-1_{M_3}).
\]
For each \(j\), the signed difference of the first-coordinate sums on
these two row sets is bounded, in either direction, by
\(jK(R-1)-2F_S(jK)\). Multiply by \(S\) and use (2). The sums of
\(j\) and \(j^2\) with weights \((2,2,1)\) are respectively 9 and 19,
which proves (1). No uniform distribution, full rectangle, or
assumption about the chosen minor is used.

In particular, with \(\tau_a=l_a-5/2\) and \(Q=RS/N\),
\[
 \frac{|\sum_a\tau_a r_{\pi(a)}|}{NR}
 \le \frac34-\frac{19}{72 Q},\qquad
 \frac{|\sum_a\tau_a w_{\pi(a)}|}{NS}
 \le \frac34-\frac{19}{72 Q}.                               \tag{3}
\]
Compared with a Cauchy bound, the term \(19/(72Q)\) preserves the
ordered capacity of the extreme coordinates rather than allowing
all rows to simultaneously use their most favorable endpoint.

## 2. Check the inherited root and rectangle conditions at 645

Suppose \(t=q^{1/3}\ge645\) and \(x=\log t>x_0=6.469\). Choose
\(s\in\{-1,1\}\) with \(p\equiv s\bmod q\). Use the [same cubic
unit and the same minor as in the 675 proof](../20261230-joint-transport-675/JointTransport675.md)
and the [original bivariate weighted vanishing argument](../20261230-bivariate750-cubic-closure/Bivariate750CubicClosure.md).
In the cubic order for \(\beta^3-\beta+q=0\), the integral norm-one
unit and the two norm-one factors are
\[
 U=(\beta-s)^m/(p-\beta),\quad \alpha_1=U^3,\quad
 \alpha_2=(\beta-s)^3/(-q).
\]
For each of the three embeddings, use the small logs
\[
 \ell_i=2\operatorname{Log}(1-s/\beta_i)-\operatorname{Log}(1+s/\beta_i),\quad
 \lambda_i=3\operatorname{Log}(1-\beta_i/p)+\log(p^3/q^m).
\]
Then \(e^{\ell_i}=\alpha_{2,i}\) and
\(e^{m\ell_i-\lambda_i}=\alpha_{1,i}\), with the power-series logarithms
of arguments near 1.

The inherited elementary root estimates \(t<u<t+1/(3t)\),
\(|\beta_{\rm nonreal}|=\sqrt{u^2-1}>t-1/t\), and
\(t^m<p<t^m+1\) remain valid. In particular, the series estimate on
\(\operatorname{Log}(1+z)\) gives
\[
 |\ell_i|< (601/200)/t,\qquad |\lambda_i|<5t^{1-m}<.001,\qquad
 |\ell_{\rm real}|>1/t.
\]
For the first inequality, \(3/(1-1/645-1/645^2)<601/200\). For the
second use \(u/t<1.001,\ u/p<.01\); the series part is
\(3u/(p-u)<4t^{1-m}\), and the positive log of \(p^3/q^m\) is
less than \(2t^{-2m}<t^{1-m}\). For the real lower bound use
\(\log(1+v)\ge v/(1+v)\) and \(-\log(1-v)\ge v\), exactly as in
the 675 proof: the two signs give a lower bound \(2/(u+1)\)
or \(2/u\), each \(>1/t\).

At the real embedding \(U>0\), and \(U\ne1\) because
\(m|\ell_{\rm real}|>|\lambda_{\rm real}|\).
Take \(\gamma=U\) or \(U^{-1}\) with real value \(>1\).
The nonzero integer norm of \(\gamma-s\) is divisible by \(q\)
by the same order evaluation. The two nonreal absolute values of
\(\gamma\) are \(\gamma^{-1/2}\). Thus
\(q\le\operatorname{Norm}(\gamma-s)<8\gamma\), so \(\gamma>16\).
Applying the same norm estimate again gives
\[
 q\le\operatorname{Norm}(\gamma-s)
 \le(\gamma+1)(1+\gamma^{-1/2})^2<2\gamma.
\]
Using \(\log2<.7\) and
\(3\log\gamma=|m\ell_{\rm real}-\lambda_{\rm real}|\) proves
\[
 m>(645/(601/200))(9x_0-2.101)>12045=m_0 .
\]

Retain \(L=6,\rho=12.9,\mu=.515,c_0=7.909,r_0=6.625,s_0=.1146\)
and choose
\[
 K=\lceil mx/c_0\rceil,\quad N=6K,\quad R=\lceil r_0x\rceil,\quad
 S_2=\lceil s_0m\rceil,\quad S=S_2+5.
\]
Set \(r_+=r_0+1/x_0,\ s_+=s_0+6/m_0\), \(Q_0=r_+s_+c_0/6\).
Exact rational checks give \(K>9851,\ R\ge43,\ R<7x,\ N<mx,\ S<m\),
\(r_0s_0c_0>6\), and
\[
 (K-1)6<RS_2,\qquad RS/N<Q_0<19/(72(3/4-.494)).
\]
The first inequality follows from the lower rectangle ceilings and
\(K-1<mx/c_0\), the second from their upper ceilings. Thus the
original rank argument selects the same injective \(6K\) columns at
each of the three conjugates and produces a nonzero minor. Formula
(3) gives, for every permutation,
\[
 \left|\sum_a\tau_a r_{\pi(a)}\right|<G_1=.494NR,\quad
 \left|\sum_a\tau_a w_{\pi(a)}\right|<G_2=.494NS.             \tag{4}
\]
No previous Cauchy shape condition is needed here.

For completeness the exact denominator argument after this
replacement is short. Let \(D_{\rm den}\) be the range width of
the \(\alpha_2\) exponents \(\sum_a l_a w_{\pi(a)}\) in the signed
expansion. By (4), \(D_{\rm den}\le2G_2\), since replacing \(l_a\)
by \(\tau_a\) subtracts the same constant for every permutation.
Write \(\eta=\beta-s,\ E_\beta=\beta^2+s\beta\); then
\(\eta E_\beta=-q\), \(\alpha_2=\eta^2/E_\beta\), and
\(\operatorname{Norm}(E_\beta)=q^2\). Factor the minimum
\(\alpha_2\) exponent out of the minor. Its norm is 1. Multiplying
the remaining sum by \(E_\beta^{D_{\rm den}}\) leaves an algebraic
integer, because \(\alpha_1\) is integral and each remaining
\(\alpha_2\) exponent is in \([0,D_{\rm den}]\).
Thus for the actual minor \(\Delta\),
\[
     |\operatorname{Norm}\Delta|\ge q^{-2D_{\rm den}}\ge q^{-4G_2}.
                                                                    \tag{5}
\]

## 3. Joint archimedean bound with a new rational tangent table

Let \(W=(R-1)m+(S-1)\), \(z_j=(r_jm+w_j-W/2)/m\),
\(v_j=|2mz_j/W|\), and
\[
 P=(K-1)N/2,\qquad
 b=(W/2)\left(\prod_{k=1}^{K-1} k!\right)^{-2/(K(K-1))}.
\]
In the same bivariate expansion the centered factors are
\[
 \Delta_i=e^{M_1(m\ell_i-\lambda_i)+M_2\ell_i}F_i(1,1),\qquad
 F_i(Z,Y)=\det\left[
 \frac{(mZz_j)^{k_a}}{k_a!}
 e^{Z\tau_a m\ell_i z_j-Y\tau_a r_j\lambda_i}\right]_{a,j},
\]
where \(M_1=(L-1)\sum_jr_j/2\), \(M_2=(L-1)\sum_jw_j/2\).
The inherited coefficient argument annihilates all terms with
weighted degree \(D+\mu N C'<H\), where
\(H=(\sigma N^2-N)/2,\ \sigma=1-(1-\mu)^2/2\).
This is a property of the same full row rectangle and does not
change with (4).

Normalize by \(NK/2\) and combine the first exponential across the
permutation before bounding it. The polynomial and first exponential
give at most
\[
 \frac{K-1}{K}\log b+\frac1N\sum_a
  \bigl[2(k_a/K)\log v_{\pi(a)}+A|\tau_a|v_{\pi(a)}\bigr],\quad
 A=3.158,
\]
because
\(\rho|\ell_i|W/K<\rho(601/200)c_0(r_0+s_+/x_0)/645<A\).
A zero \(v\) contributes zero to the original product if its row
degree is positive; degree zero is interpreted by continuity.

Use \(C_2=5.58\) and the convex decreasing row potential
\[
 u_\tau(d)=\sup_{0<v\le1}
   \{2d\log v+A\tau v-C_2v^2\},\quad
 d\in[0,1],\quad \tau\in\{1/2,3/2,5/2\}.
\]
For each node \(d=j/10\) use the tangent at \(v_0\) with numerator
in the first table and denominator 1000:
\[
 u_\tau(d)\le 2d(\log v_0-1)
          +\frac{(A\tau+2d/v_0)^2}{4C_2}.
\]
Rational upper numerators in the second table have denominator
\(10^6\); the replays check all 33 strictly using independent
series for log.

\[
\begin{array}{rrrrrrrrrrr}
135&218&269&309&344&374&402&428&452&475&496\\
406&446&480&511&539&564&588&611&632&653&672\\
676&702&725&748&769&790&809&828&846&863&880
\end{array}
\]
\[
\begin{array}{rrrrrrrrrrr}
111705&-225433&-504057&-749287&-970637&-1173182&-1360285&-1534197&-1696576&-1848751&-1991685\\
1005340&843204&696584&562667&439606&326078&220956&123422&32894&-51320&-129523\\
2792609&2727030&2667924&2614688&2566921&2524165&2486188&2452606&2423227&2397839&2376174
\end{array}
\]

The decreasing piecewise-linear interpolant upper-bounds the convex
potential. Its left Riemann sum over \(k/K\) is at most its exact
trapezoid integral plus the endpoint range divided by \(K\).
Average the three results (each phase magnitude occurs twice),
using \(K>9851\), to obtain the row term \(<.602609799\).

For the column term, the same cross-term cancellation in the entire
rectangle gives the upper bound \((R+1)/(3(R-1))\) for the mean of
\(v^2\): write the normalized coordinate as a convex combination
of the two centered progressions, of respective mean square
at most \(D_R=(R+1)/(3(R-1))\) and \(1\). The \(w\) weight
\(b'=(S-1)/W\le1/2\), and
\((1-b')^2D_R+(b')^2\le D_R\) since \(D_R\ge1/3\). Restrict to
the injective selected columns, whose nonnegative-square sum is
no larger than the full sum. This gives the column term
\(C_2 Q_0(44/126)\), because \(R\ge43\).

## 4. Uniform small error and terminal strict inequality

At the radius \(Y_0=\rho^{\mu N}\), the second exponential costs
less than \(e\). Indeed \(5G_1<20mx^2\) follows from (4),
\(N<mx,\ R<7x\). With \(a_+=7.902\), the exact checks give
\(\mu L\log\rho<a_+\) and \(1-a_+/c_0>6.7/m_0\). Hence
\[
 \log(Y_0|\lambda_i|G_1)
 <a_++3+(1-(6.7/m_0)m)x+\log m+2\log x.
\]
On \(m\ge m_0,\ x\ge x_0\), use
\(\log m\le(m/m_0)\log m_0<1.54x(m/m_0)\), by the decreasing
function \(\log m/m\), and \(2\log x<x\), by \(x_0>4,\ \log x_0<2\)
and monotonicity of \(x-2\log x\). The right side is then at most
\(a_++3+(2-6.7+1.54)x_0<0\).

Write \(J\) for the sum of the row and column bounds just verified.
The Taylor majorant and weighted gap now yield
\[
 |F_i(1,1)|\le \rho^{-H}N!\rho^P b^P\exp((NK/2)J+1).
\]
The product of the central exponential factors has modulus 1
because both algebraic factors have norm 1. Compare with (5),
take logarithms, divide by \(3NK/2\), and use
\(\log N!\le N\log N\). The resulting necessary inequality is
\[
 (\sigma L-1)\log\rho\le
 \frac{2\log N}{K}+\frac{2}{NK}
 +\frac{K-1}{K}\log b+J+\frac{8G_2x}{NK}.                    \tag{6}
\]
The previous factorial integral bounds
\(\log b<3.269+1.5+9.75/9851\): indeed
\(W/(2K)<c_0(r_0+s_+/x_0)/2<e^{3.269}\) and
\((\log K+.5)/K<9.75/9851\), by monotonicity and
\(\log 10370<9.25\). The small two terms sum to at most
\(22.1/9851+2/(6\cdot9851^2)\), using the same monotonicity and
\(\log(6\cdot10370)<11.05\). Finally the new norm term is
less than \(8(.494)c_0s_+\).

The independent exact replays give
\[
 \text{RHS of (6)}<\frac{109767}{10000}=10.9767
 <\frac{439223561}{40000000}
 <(\sigma L-1)\log\rho .
\]
The separated rational margin is \(155561/40000000=0.003889025\).
This contradiction proves the theorem.

## Scope and reproduction

Run the included exact Python and independent Node verifiers. The
Python log uses the atanh series and the Node log uses
\(\log z=\sum_{j\ge1}(1-1/z)^j/j\) after dyadic normalization.
The 4,661 second-program capacity tests are small synthetic
rectangle regressions; (1)-(2), not those tests, prove the
unbounded capacity lemma. No q-grid sweep ran.

For \(q\equiv1\bmod24\) and \(q\ge25\), exactly 11,180,671 grid
slots lie below \(645^3\), removing 1,633,782 (about 12.75%) from
the previous paper cutoff. The already archived external dual
first-billion replay covers the smaller interval. Actual complete
Lean finite coverage stays at 576 initial grid slots. The checked
Lean upper bound remains \(840^3\), and the 645 paper proof is
independent of the frozen 750 CircleCI experiment.
