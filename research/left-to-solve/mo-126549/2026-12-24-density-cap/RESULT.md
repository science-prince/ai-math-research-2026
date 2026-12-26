# Sharp concentration and transport under a density cap

Research extension of MO 126549 (Left to Solve original queue #53), 24 December 2026. The original asks about an interval probability under \(X\le Y\le\beta X\). The registered upper inequality (prior official #292465 and personal #149), archived uncapped range, deterministic affine transports and smooth-density equality criterion are credited. The density-capped problem and its simultaneous constraints are the present extension. No fresh official status, novelty/priority claim or submission.

## Exact capped transport theorem

Fix \(\beta\ge1\), a nonnegative random variable \(X\) with continuous CDF \(F\), and a nonnegative locally integrable cap \(m\) on \([0,\infty)\). Define
\[
 K(x)=\int_0^x m(t)\,dt,\quad c(x,y)=(K(y)-K(x))_+,\quad
 L(x)=F(x/\beta),\quad U(x)=F(x).
\]
There exists an absolutely continuous \(Y\) with \(X\le Y\le\beta X\) a.s. and \(f_Y\le m\) a.e. **if and only if**
\[
                  L(y)\le U(x)+c(x,y) \qquad(x,y\ge0).       \tag{1}
\]
Only \(x<y/\beta\) can be nontrivial. Define
\[
  \ell(x)=\sup_{t\ge0}\{L(t)-c(x,t)\},\qquad
  u(x)=\inf_{t\ge0}\{U(t)+c(t,x)\}.                           \tag{2}
\]
When (1) holds, the family of feasible CDFs consists exactly of functions \(G\) between \(\ell,u\) satisfying \(G(y)\le G(x)+c(x,y)\) for all \(x,y\). Both \(\ell,u\) belong to this family.

One can prescribe simultaneous values \(G(x_i)=v_i\) **exactly when**
\[
       \ell(x_i)\le v_i\le u(x_i),\qquad
       v_j\le v_i+c(x_i,x_j)\quad\text{for all }i,j.          \tag{3}
\]
For \(0\le a<b\) the set of attainable probabilities of \([a,b]\) is precisely
\[
 [\,\max(0,\ell(b)-u(a)),\quad
      \min\{K(b)-K(a),\,u(b)-\ell(a)\}\,].                    \tag{4}
\]
Every value is attained by a deterministic nondecreasing transport of \(X\) on the original probability space. Moreover a **single** CDF simultaneously attains the maximum for *every* interval \([a,b]\) sharing a given left endpoint \(a\):
\[
 G_a^+(x)=\min\{u(x),\ell(a)+c(a,x)\}.
\]
The corresponding simultaneous minimum is attained by
\(G_a^-(x)=\max\{\ell(x),u(a)-c(x,a)\}\).
For a fixed right endpoint \(b\), the maximum is attained by \(\max\{\ell(x),u(b)-c(x,b)\}\), the minimum by \(\min\{u(x),\ell(b)+c(b,x)\}\). These formulas allow zeros or compact support in the cap.

### Proof

If \(X\le Y\le\beta X\), then \(F_{\beta X}\le G\le F_X\) by inclusion of events. Conversely CDF order reverses quantile order: for a CDF \(A\), \(q_A(p)=\inf\{x:A(x)\ge p\}\), \(0<p<1\), and \(A_1\le A_2\) implies \(q_{A_1}\ge q_{A_2}\). For continuous \(F\), \(F(X)\) is uniform on \((0,1)\) and \(q_F(F(X))=X\) a.s. (flat gaps and their endpoints have zero probability). The transformation \(Y=q_G(F(X))\) has CDF \(G\) and lies between \(X\) and \(\beta X\). Thus the marginal inequalities suffice even on the original space.

A feasible \(G\) satisfies \(G(y)-G(x)\le c(x,y)\) by monotonicity and the density cap. Conversely this condition gives monotonicity by reversing \(x,y\) when \(x\le y\), and nonnegative increments bounded by those of \(K\). On every compact interval \(G\) is absolutely continuous because \(K\) is; differentiation gives \(0\le G'\le m\) a.e. A function between \(L,U\) has \(G(0)=0\) and \(G(+\infty)=1\), so it has the required law. Necessity of (1) follows from \(L(y)\le G(y)\le G(x)+c(x,y)\le U(x)+c(x,y)\).

The directed cost has \(c(x,x)=0\) and the triangle inequality (positive part is subadditive). Thus each function \(x\mapsto L(t)-c(x,t)\) and \(x\mapsto U(t)+c(t,x)\) obeys the increment condition, and their sup/inf do also. The extrema are bounded between 0 and 1, as taking \(t=x\) gives \(L\le\ell\), \(u\le U\). Equation (1) gives \(\ell\le U\) and \(L\le u\). Hence \(\ell,u\) are feasible. Any feasible CDF between \(L,U\) must be between \(\ell,u\) by applying the increment condition to each \(t\) in (2). In particular \(\ell\le u\).

For (3), necessity follows by the same comparison. The construction for sufficiency is
\[
       G(x)=\max\{\ell(x),\sup_i(v_i-c(x,x_i))\}.
\]
A supremum of functions obeying the increment condition still obeys it. The upper inequality \(v_i\le u(x_i)\le u(x)+c(x,x_i)\) gives \(G\le u\). At \(x_j\) its term \(i=j\) equals \(v_j\), and all terms are at most \(v_j\) by (3). This works even for an arbitrary set of pins, since all functions are bounded above by \(u\).

For (4), writing \(v=G(a)\) and \(\delta=G(b)-G(a)\), the two endpoint constraints reduce to
\[
 0\le\delta\le K(b)-K(a),\quad
 v\in[\ell(a),u(a)]\cap[\ell(b)-\delta,u(b)-\delta].
\]
The intersection is nonempty exactly for the bounds in (4); (3) realizes each value. For fixed \(G(a)=v\) its greatest CDF pointwise is \(\min(u(x),v+c(a,x))\) and its least is \(\max(\ell(x),v-c(x,a))\), by the increment bound and the same envelope proof. Choosing respectively \(v=\ell(a),u(a)\) yields the simultaneous extremizers; their increments give (4) for every right endpoint. To fix the right endpoint \(b\), choose \(v=u(b)\) with its least CDF, or \(v=\ell(b)\) with its greatest CDF. No mass occurs at the interval endpoints.

## Earliest law in the capacity coordinate

There is a dual quantile criterion to (1). Let \(q=q_F\) and \(K_\infty=\lim_{x\to\infty}K(x)\), allowing infinity. Define
\[
 J(p)=p+\sup_{0<r\le p}\{K(q(r))-r\}\qquad(0<p<1).
\]
A capped law with \(Y\ge X\), without any upper restriction, exists iff
\[
            K_\infty\ge\sup_{0<r<1}\{K(q(r))+1-r\}.          \tag{5a}
\]
When this holds, its earliest quantile is \(h(p)=q_K(J(p))\), where \(q_K(s)=\inf\{x\ge0:K(x)\ge s\}\) is the left inverse. The original wedge is feasible iff
\[
            K(\beta q(p))-K(q(r))\ge p-r \quad(0<r\le p<1).\tag{5b}
\]
In particular zeros in \(m\) do not force use of a multivalued inverse.

For any feasible law its quantile \(g\) satisfies \(p-r\le K(g(p))-K(g(r))\). With \(g\ge q\) this gives \(J(p)\le K(g(p))\), so \(g\ge q_K(J(p))\). Letting \(p\uparrow1\) for fixed \(r\) gives (5a); the imposed upper bound yields (5b). Conversely (5a) gives \(0<J(p)\le K_\infty-(1-p)\) when \(K_\infty\) is finite; when it is infinite each \(J(p)\) is finite. So \(K(h(p))=J(p)\). If \(h(p)<q(p)\), left-continuity of \(q\) gives \(r<p\) with \(q(r)>h(p)\), and then \(K(q(r))+p-r>J(p)\), a contradiction. Thus \(h\ge q\), despite possible flats of \(K\). The running supremum is left-continuous (take each input at the endpoint by a left limit), so \(h\) is left-continuous and nondecreasing. For \(x<h(r)\le h(p)\le y\), \(p-r\le J(p)-J(r)\le K(y)-K(x)\); the quantile law is therefore capped. Equation (5b) implies (5a) by fixing \(r\) and letting \(p\uparrow1\), and additionally \(J(p)\le K(\beta q(p))\), so \(h(p)\le\beta q(p)\). The equal-capacity endpoint is permitted; the quantile formula never requests \(J(p)=K_\infty\) at an interior level. For constant \(m=M\) this recovers the simpler formula below.

## Constant cap: feasibility, optimal delay, and a scaling transition

For \(m=M>0\), the sharp minimum capacity is
\[
 M_*(F,\beta)=\sup_{0\le x<y}\frac{[F(y/\beta)-F(x)]_+}{y-x}.    \tag{5}
\]
A finite cap works iff \(M\ge M_*\), including equality. For \(\beta>1\) and \(S=\sup_{t>0}F(t)/t\),
\[
             S/\beta\le M_*\le S/(\beta-1).
\]
Take \(x=0,y=\beta t\) for the lower bound. For the upper bound a positive numerator requires \(x<y/\beta=t\) and then \(\beta t-x>(\beta-1)t\). In particular a finite density cap under a finite multiplicative restriction exists exactly when \(F(t)=O(t)\) near zero; spikes away from zero cannot alone obstruct finite feasibility.

There is an explicit **earliest law** under just \(Y\ge X\) and \(f_Y\le M\), independently of the dilation. For \(q=q_F\), its quantile is
\[
 h(p)=\sup_{0<r\le p}\{q(r)+(p-r)/M\}
     =p/M+\sup_{0<r\le p}(q(r)-r/M).                           \tag{6}
\]
Indeed a continuous CDF under the cap has \(q_G(p)-q_G(r)\ge(p-r)/M\), because it takes values \(p,r\) at the corresponding quantiles. Also \(q_G\ge q\), so (6) is a lower bound. Conversely \(h-p/M\) is nondecreasing, finite and left-continuous on \((0,1)\). Left-continuity holds because \(q\) is left-continuous, and the running supremum through \(p\) is unchanged by removing the endpoint (approximate from the left). For any \(x<y\), the set of levels with \(x<h(p)\le y\) is an interval up to endpoints with length at most \(M(y-x)\), by \((p-r)/M\le h(p)-h(r)\). Thus \(Y=h(F(X))\) is capped, lies above \(X\), and has quantile \(h\) by monotonicity and left-continuity. This law is stochastically earliest, minimizing every nondecreasing outcome functional with a defined expectation. Its CDF is \(u\) from (2): \(u\) is maximal among capped CDFs below \(U\) and is admissible for the one-sided problem (the proofs use the lower barrier identically zero; the probability limit follows from the constructed law below \(u\)). Note it does not depend on \(\beta\).

Therefore the optimal dilation and additive delay, even among nondeterministic couplings, are
\[
 \begin{split}
 \beta_*(F,M)&=\sup_{0<r\le p<1}
   \frac{q(r)+(p-r)/M}{q(p)},\\
 D_*(F,M)&=\sup_{0<r\le p<1}
   \big\{(p-r)/M-(q(p)-q(r))\big\}\le1/M .
 \end{split}
\]
The denominator is positive since \(F(0)=0\). Any \(Y\) bounded above by \(\beta X\) or \(X+D\) has the corresponding quantile bound; the earliest \(h(F(X))\) attains both minima when finite. Equivalently \(D_*=\sup_{0\le x\le y}\{(F(y)-F(x))/M-(y-x)\}\). One direction uses \(x=q(r),y=q(p)\); for the other, when \(F(x)<F(y)\) take \(r\downarrow F(x)\), \(p\uparrow F(y)\) from within the interval so \(q(r)\ge x,q(p)\le y\). Endpoint probabilities 0 or 1 are reached by limits, and either supremum includes zero.

For \(F(x)=x^2\) on \([0,1]\), \(q(p)=\sqrt p\). Substituting \(r=t^2p\) in the ratio and letting \(p\uparrow1\) gives \(\sup_{0\le t\le1}[t+(1-t^2)/M]\). Completing a square yields \(\beta_*=1/M+M/4\) for \(M\le2\), and \(\beta_*=1\) for \(M\ge2\). Equivalently \(M_*(F,\beta)=2/(\beta+\sqrt{\beta^2-1})\) for \(\beta\ge1\). The naïve support-width bound \(1/\beta\) is too small for every finite \(\beta\). In the opposite regime \(F(x)=x^\alpha\) on \([0,1]\) for \(0<\alpha<1\), (5) is infinite for every finite \(\beta\), even though the source has a density. For uniform \(X\) on \([c,d]\), \(M_*=1/(\beta d-c)\) exactly: the support-width lower bound is attained by the endpoint-to-endpoint affine map onto \([c,\beta d]\), lying in the wedge by convexity.

Finally let \(a>0\), \(b=a+\epsilon\), and allow \(M=M_\epsilon\to\infty\), \(M_\epsilon\epsilon\to\lambda\in[0,\infty]\), assuming feasibility for small \(\epsilon\). For a bounded source density this feasibility is automatic for large \(M\). Equation (2) gives
\[
 0\le\ell_M(x)-L(x)\le\omega_L(1/M),\qquad
 0\le U(x)-u_M(x)\le\omega_U(1/M),
\]
where \(\omega\) is a uniform modulus (continuous CDFs with finite limits are uniformly continuous). Positions farther than \(1/M\) in the charged direction cannot improve either envelope, proving the estimates. Thus
\[
  \lim_{\epsilon\downarrow0}\max\Pr(a\le Y\le a+\epsilon)
       =\min\{\lambda,F(a)-F(a/\beta)\}.
\]
For fixed feasible \(M\) it is zero; with no cap the second entry survives. This identifies the transition scale \(M\asymp1/\epsilon\), rather than conflating a single fixed law with a supremum over changing laws. If \(F\) itself is \(M\)-Lipschitz, then \(L,U\) already satisfy the cap and \(L,U\) can be inserted directly for \(\ell,u\) in (4), with the cap term still present.

## Verification scope

Capacity.lean checks directed cost laws, the exact order/interval problem given the extrema, all finite pins, one-pin extremal functions, and generic running-supremum quantile minimality, using only standard Lean 4.33.1. The real-analysis part (CDF/quantile equivalence, existence of real suprema, integrability, and scaling) is the paper proof above. Replay.py independently enumerates literal allocations on line grids and compares their marginals with envelope/constraint predictions; it also tests exact rational piecewise-linear CDF and inverse-quantile formulas. These are not official stock checks.
