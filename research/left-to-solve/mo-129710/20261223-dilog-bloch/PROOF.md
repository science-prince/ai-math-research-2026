# The dilogarithm and a nonzero conjugate regulator for MO 129710

**Scope.** Let
\[
 F(t)=\pi^{-2}\int_0^{\pi t}\arccos\!\left(\frac{\sin s}{1+2\sin s}\right)ds
 \qquad (|t|\le 1/10)
\]
on the ordinary real branch. We obtain an explicit classical dilogarithm expression, its exact three-coordinate monodromy, non-elementarity, and a complete absolute regulator formula for an explicitly defined rational Bloch class at each rational \(t\). In this interval the Bloch class is zero precisely for \(t=0,-1/10\). The original embedding always has zero Bloch–Wigner regulator; nonzero conjugate regulators **do not** prove that \(F(t)\) is irrational. This is neither an official proof nor a priority claim. General dilogarithm and orthoscheme Galois theory are classical; see SOURCES.md.

## 1. Conic coordinate and divisors

Put \(x=\tan(\pi t/2)\), \(s=2x/(1+x^2)=\sin(\pi t)\), and \(y=\sqrt{x^2+6x+1}>0\). The latter is well defined since \(s>-1/3\) throughout the closed original window. Define
\[
 r=\frac{x+6}{y+1},\quad x=\frac{6-2r}{r^2-1},\quad y=1+rx .
\]
Indeed \((y-1)(y+1)=x(x+6)\), and substituting \(y=1+rx\) gives the formula for \(x\) off zero, extended at \(x=0,r=3\). Define the following two rational functions of \(r\):
\[
 U=\frac{2x+i(x+1)y}{x^2+4x+1}
   =-i\,\frac{r^2-(4+2i)r+3-2i}{r^2-(4-2i)r+3+2i},
 \qquad
 Z=\frac{1+ix}{1-ix}=\frac{r^2-2ir-1+6i}{r^2+2ir-1-6i}.
\]
The factorization \(1-h^2=(x+1)^2y^2/(x^2+4x+1)^2\), for \(h=2x/(x^2+4x+1)\), gives \(U=\exp(i\pi F'(t))\) on the real branch, with \(U(3)=i\), and \(Z=\exp(i\pi t)\), with \(Z(3)=1\). The following eight finite points are pairwise distinct:
\[
 \alpha_\pm=2+i\pm\sqrt3(1+i),\quad \bar\alpha_\pm,\qquad
 \beta_\pm=i\pm\sqrt3(1-i),\quad \bar\beta_\pm.
\]
Let \(A=(\alpha_+,\alpha_-,\bar\alpha_+,\bar\alpha_-)\),
\(B=(\beta_+,\beta_-,\bar\beta_+,\bar\beta_-)\), and assign signs
\(\epsilon=(+1,+1,-1,-1)\) to each ordered list. They are the simple zeros and poles of \(U,Z\), respectively, so
\[
 U=-i\prod_{a\in A}(r-a)^{\epsilon_a},\qquad
 Z=\prod_{b\in B}(r-b)^{\epsilon_b}.
\]
In particular
\[
 Z(\alpha_+)=(\sqrt3-i)/2,\quad Z(\alpha_-)=(-\sqrt3-i)/2,\quad
 U(\beta_\pm)=(1\pm i\sqrt3)/2 .
\]
The barred point values are the reciprocals of the conjugates (as rational functions \(U(\bar r)=1/\overline{U(r)}\) and similarly for \(Z\)). Thus every opposite value is a root of unity: order dividing 12 for \(Z(a)\) and 6 for \(U(b)\). The exact polynomial and value computations are part of the Lean core.

## 2. An anchored sixteen-term classical dilogarithm formula

Write \(w_{ab}(r)=(r-b)/(a-b)\), \(w^0_{ab}=w_{ab}(3)\). Define nonvanishing-germ logarithms \(L_U,L_Z\) by their values \(i\pi/2,0\) at \(r=3\). Then locally
\[
 I(r)=\int_3^r L_U(u)\,d\log Z(u)=-\pi^2 F(t(r)),
 \qquad L_Z(r)=i\pi t(r).
\]
For each \(a\), the anchored logarithm of \((r-a)/(3-a)\) is
\(\log(1-w_{ab}(r))-\log(1-w^0_{ab})\), independent of \(b\) once the initial branches have been subtracted. Integrating it times \(dw_{ab}/w_{ab}\) yields
\[
 F(t)=\frac t2+\frac1{\pi^2}\sum_{a,b}\epsilon_a\epsilon_b
 \left(
 \operatorname{Li}_2(w_{ab}(r))-\operatorname{Li}_2(w^0_{ab})+
 \log(1-w^0_{ab})\log\frac{w_{ab}(r)}{w^0_{ab}}
 \right).
\]
Here the logarithm of each ratio is zero at \(r=3\); the germ of the dilogarithm is chosen to have derivative \(-\log(1-w)/w\) and then continued along the path. A consistent change of its branch and the initial logarithm cancels in the formula. No globally principal-branch statement is required. This formula follows by differentiation and the initial value zero, and continues along any nonsingular path including the original interval.

## 3. A rational Bloch class and all regulator coordinates

For a number field \(K\), use the rational pre-Bloch group (symbols modulo the five-term relation and tensored with \(\mathbb Q\)), and use \(\delta[w]=(1-w)\wedge w\) in \(\bigwedge^2(K^\times\otimes\mathbb Q)\). The rational Bloch group is the kernel. For rational \(t\) in the closed window all ingredients are algebraic, since \(Z=\exp(i\pi t)\) is a root of unity and \(y,r\) are obtained algebraically from \(Z\). Set \(K_t=\mathbb Q(i,\sqrt3,r(t))\) and
\[
 \mathcal B_t=\sum_{a\in A,b\in B}\epsilon_a\epsilon_b[w_{ab}(r(t))].
\]
No \(w_{ab}\) is zero or one on this interval. To compute \(\delta\), use formal additive notation for the multiplicative group and discard roots of unity. The pair with \(R=r-a,\ S=r-b,\ D=a-b\) contributes
\[
 (R-D)\wedge(S-D)=R\wedge S-R\wedge D+S\wedge D .
\]
Here the sign in \(1-w=-R/D\) vanishes rationally. For fixed \(a\) the product of \((a-b)^{\epsilon_b}\) is \(Z(a)\); for fixed \(b\) the product of \((a-b)^{\epsilon_a}\) is \(U(b)/(-i)\), since \(\sum_a\epsilon_a=0\). These are roots of unity, so all terms involving \(D\) cancel. The first term sums to \(U(r)\wedge Z(r)\), which vanishes at rational \(t\). Thus \(\mathcal B_t\) belongs to the rational Bloch group.

Let \(D_{\rm BW}(w)=\Im(\operatorname{Li}_2(w))+\log|w|\arg(1-w)\) be the single-valued Bloch–Wigner dilogarithm, extended continuously by zero at \(0,1,\infty\). It satisfies the five-term relation and changes sign under conjugation. Put \(J(r)=\sum_{a,b}\epsilon_a\epsilon_b D_{\rm BW}(w_{ab}(r))\). The same exterior-product computation gives the regulator differential
\[
 dJ=\log|Z|\,d\arg U-\log|U|\,d\arg Z.
 \tag{1}
\]
In fact apply the alternating bilinear map \(A\wedge B\mapsto\log|B|\,d\arg A-\log|A|\,d\arg B\), which kills roots of unity and agrees on \((1-w)\wedge w\) with the differential of \(D_{\rm BW}(w)\). This argument applies to rational functions on the complement of their divisors as a real differential identity. Pairing conjugate terms proves \(J(r)=0\) for real \(r\).

For a field embedding \(\sigma:K_t\longrightarrow\mathbb C\), the regulator coordinate is \(J(\sigma r)\): changing the sign of \(\sqrt3\) permutes the roots within each sign; changing \(i\) interchanges both sign lists together, leaving the product of the two signs unchanged. Let \(s'=\sigma(\sin(\pi t))\). The evaluation \(Z(\sigma r)\) is either \(\sigma Z\) or its inverse according to the sign of \(\sigma i\), so it is on the unit circle, and \(2\sigma x/(1+(\sigma x)^2)=s'\). Moreover \(\sigma x\) is real by inversion of the Cayley fraction. There is no issue at \(Z=-1\), which cannot be a conjugate of the \(Z\) in the stated interval. If \(s'>-1/3\), the two roots for \(\sigma y\) are real, so \(\sigma r\) is real (if \(x=0\), \(r=3\)). The value \(s'=-1/3\) is impossible: \(2s'\) would be a rational noninteger sum of roots of unity. The values \(s'=-1\) and \(s'=-1/2\) likewise do not occur at these rational parameters: they would require the root \(\zeta=i/Z\) to have order 2 or 3, respectively, neither of which has its primitive argument in \([1/5,3/10]\).

For \(-1<s'<-1/3\) let \(Z=e^{i\theta}\), with \(\theta\) in one of the two open half-arcs where \(-1<\sin\theta<-1/3\), excluding the common endpoint \(\theta=-\pi/2\) and taking angles modulo \(2\pi\). Take the continuous lift through the given \(r=\sigma r\) from the nearer endpoint with \(\sin\theta=-1/3\), staying in that half-arc. In the interior \(\sigma x\) is a finite nonzero real Cayley coordinate and \(y\) is purely imaginary, with a constant choice of sign. The expression \((x+1)y/(1+x^2)=\pm i\sqrt{-(1+s)(1+3s)}\) has constant sign on the half-arc, because \(x+1\) only changes sign at the excluded point \(\theta=-\pi/2\). Hence, for \(u=-s\) and \(a=\sqrt{(1-u)(3u-1)}>0\), \(|U|\) is either always the large root \((u+a)/|1-2u|>1\) or always its reciprocal. The identity \(u^2-a^2=(1-2u)^2\) proves both assertions. The pole or zero at \(u=1/2\) has an integrable logarithm in the angle coordinate; (1) can be integrated across it because \(J\) is continuous there. At the starting endpoint \(y=0\) makes \(r\) real and \(J=0\). Throughout the half-arc \(|Z|=1\); applying (1) therefore gives
\[
 \boxed{\quad |J(\sigma r)|=
 \begin{cases}
 0,&s'>-1/3,\\[2mm]
 \displaystyle\int_{\arcsin(1/3)}^{\arcsin(-s')}
  \operatorname{arcosh}\!\frac{\sin v}{|1-2\sin v|}\,dv,&s'<-1/3 .
 \end{cases}\quad}
 \tag{2}
\]
The absolute integral is positive. In the second case the change of variable from the half-arc to \(v=\arcsin(-\sin\theta)\) has speed one in absolute value. The formula is identical for both lifts and both half-arcs. If \(s'<-1/2\), the integration contains \([\pi/8,\pi/6]\); throughout that interval, apart from the integrable pole at its endpoint, \(\sin v\ge\sin(\pi/8)>3/8\). The last inequality follows from \(23^2>16^2\cdot2\) and the half-angle formula. Hence the larger root is \(>2\) and (2) is \(>(\pi/24)\log 2\).

### Nonzero classification and the distribution of vanishing

Here we reuse, rather than claim anew, the cyclotomic argument of personal #337. Let \(n\) be the order of \(\zeta=i/Z=\exp(2\pi i(1/4-t/2))\), so \(s=(\zeta+\zeta^{-1})/2\). Except for \(n=1,2,3,4,6,10\), there is a primitive index \(n/3<k<n/2\): choose \((n-1)/2\) for odd \(n\ge5\), \(n/2-1\) for \(4\mid n,\ n\ge8\), and \(n/2-2\) for \(n=2\bmod4,\ n\ge14\). The fractions in \([1/5,3/10]\) with the exceptional reduced denominators are only \(1/4\) and \(3/10\), giving \(t=0,-1/10\). Extend the embedding \(\zeta\mapsto e^{2\pi i k/n}\) to \(K_t\); then \(s'<-1/2\), so at least one coordinate exceeds the uniform bound just proved. For example \(t=1/18\) has \(n=9\), and \(k=4\) gives \(s'=-\cos(\pi/9)\). Thus \(\mathcal B_t\ne0\) for these \(t\). At \(t=0,-1/10\), every conjugate \(s'>-1/3\), by the exact cosines for orders 4 and 10; all coordinates vanish. The rational Borel–Suslin regulator injectivity for number fields proves \(\mathcal B_t=0\) at those two points.

Every embedding of \(\mathbb Q(\zeta)\) extends the same number of times to \(K_t\). The fraction of embeddings with nonzero coordinate is exactly the fraction of primitive residues \(k\bmod n\) with \(\cos(2\pi k/n)<-1/3\); choosing one embedding from each conjugate pair does not change this fraction. Counting primitive residues in an interval by inclusion–exclusion gives the corresponding length fraction times \(\varphi(n)\), with \(O(2^{\omega(n)})\) error. The ratio \(\varphi(n)/2^{\omega(n)}=\prod_{p^a\parallel n}p^{a-1}(p-1)/2\) tends to infinity (the factor at 2 is at least \(1/2\); new primes or growing exponents force divergence). Thus the fraction tends to \(\arccos(1/3)/\pi\) as \(n\) grows. More generally the absolute-coordinate empirical law converges weakly to the pushforward of uniform angle by the right side of (2), since that function is continuous, including at the threshold and after integrating the logarithmic singularity.

## 4. Exact monodromy and why the primitive is not elementary

On the punctured \(r\)-sphere put \(u=L_U/(2\pi i), v=L_Z/(2\pi i), P=I/(2\pi i)^2\). A based positive small loop about \(a\in A\) acts by
\[
 u\mapsto u+\epsilon_a,\quad v\mapsto v,\quad
 P\mapsto P+\epsilon_a(v-v(a)).
\]
The value \(v(a)\) is taken along the incoming path. To see the constant, near \(a\) the primitive's jump \(\epsilon_a(v-v(a))\) is obtained by integrating a log times the holomorphic \(dv\), and tends to zero at \(a\); then retrace the path. A loop about \(b\in B\) gives \(v\mapsto v+\epsilon_b\) and \(P\mapsto P+\epsilon_b u(b)\), with \(u\) unchanged; this is the residue of \(u\,dv\). Roots of unity give
\(v(a)\equiv-1/12\pmod{(1/3)\mathbb Z}\) and
\(u(b)\equiv1/6\pmod{(1/3)\mathbb Z}\).
All loops are generated by these. In general the moves
\((m,n,c):(u,v,P)\mapsto(u+m,v+n,P+m v+c)\)
compose with the extra central term \(m n'\). Their group here is exactly
\[
 m,n\in\mathbb Z,\qquad c\equiv m/12+n/6\pmod{(1/3)\mathbb Z}.
 \tag{3}
\]
Containment follows from the local loops and the integer cross term. Conversely the loops project onto \(\mathbb Z^2\), their commutator generates a central unit, and the difference of the two zero loops at \(\beta_\pm\) gives a central element \(1/3\) modulo \(\mathbb Z\) since \(U(\beta_\pm)=e^{\pm i\pi/3}\). Thus every allowed parameter occurs. In particular a loop can fix both logarithms and add \(4/3\) to \(F=4P\). At each rational \(t=2v\) on the original branch, a branch change at the same \(r\) only adds a rational to \(F(t)\); this does not settle whether its original value is rational.

Non-elementarity uses the classical Liouville theorem on elementary integrals, not an inference merely from complex monodromy. Work over \(\mathbb C(r)(L_U)\); \(L_U\) is transcendental over \(\mathbb C(r)\) by its infinitely many branches around a zero of \(U\). Let \(p=U'/U,\ q=Z'/Z\). If \(L_U q\) had an elementary primitive, Liouville gives a derivative plus a constant-linear combination of logarithmic derivatives in a finite algebraic extension of this field; tracing and taking norms puts these terms in the field itself. Expand each rational function at \(L_U=\infty\), where differentiation acts as \(\partial_r+p\partial_{L_U}\). A logarithmic derivative has no positive powers of \(L_U\) (its constant term is the logarithmic derivative of its leading coefficient). The negative part of the ordinary derivative contributes no nonnegative powers. If the rational term's polynomial part has degree \(M\ge3\), coefficient \(L_U^M\) forces its leading coefficient to be a nonzero constant \(c\); coefficient \(L_U^{M-1}\) would make \(M c p\) a rational derivative, impossible at a simple zero of \(U\) where \(p\) has nonzero residue. Thus it has degree at most two, with quadratic coefficient constant. The coefficient of \(L_U\) then requires \(q\) to be a rational derivative plus a constant multiple of \(p\). This is impossible at a simple zero of \(Z\) disjoint from the support of \(U\). The time change \(t=L_Z/(i\pi)\) is elementary over \(\mathbb C(r)\), so the primitive is non-elementary in \(t\) as well.

## 5. Bonus: an exact Mahler-measure interpretation of the end of the regulator range

Set \(W=Z/i\), so \(W+W^{-1}=2s\). The equation for the two rational functions is
\[
 Q(W,U)=(W^2+W+1)(U^2+1)-(W^2+1)U=0.
\]
For \(|W|=1\) away from the two zeros of its leading coefficient, Jensen's formula in \(U\) makes its logarithmic Mahler measure the mean of the logarithm of the leading coefficient's modulus plus the log moduli of the roots outside the unit circle. The leading polynomial \(W^2+W+1\) is cyclotomic with zero measure. There is exactly one outside root when \(s<-1/3\) and none when \(s>-1/3\); the root term on the outside interval is the integrand in (2). The two half-arcs contribute equally, and the logarithmic divergence at their interior poles is integrable. Consequently
\[
 \pi\,m(Q)=
 \int_{\arcsin(1/3)}^{\pi/2}
 \operatorname{arcosh}\!\frac{\sin v}{|1-2\sin v|}\,dv
 = |J(1+2i)|.
\]
The last equality extends the nearer-half-arc limit to \(Z=-i\), where \(x=-1\), \(y=\pm2i\) and \(r=1\mp2i\). At this endpoint the same sixteen symbols are a rational Bloch class over \(\mathbb Q(i,\sqrt3)\) because \(Z=-i\) is a root of unity. This is an exact dilogarithm evaluation of a two-variable Mahler measure in the classical parametrized-curve framework, not an evaluated Dirichlet \(L\)-value or a statement about rationality of \(F\).

The paper conclusions above are unconditional. They neither identify \(\mathcal B_t\) with an official period motive nor assume injectivity of an individual real regulator. The last obstacle in the original question remains precisely separating a specific real normalized period from rationals.
