# Which summand is Ramanujan? Window-uniform pair averages and a signed hierarchy

**Scope.** Original queue #76, OEIS A205301 / A204814, personal stage. This note proves unconditional averaged results, not eventual existence or monotonicity of last-occurrence positions. The analytic results use the quantitative prime number theorem and (for the positive-proportion corollary only) the classical Selberg upper-bound sieve. They are paper proofs. The enclosed Lean core verifies abstract discrete identities and rational coefficient algebra, not analytic number theory. We do not claim literature-wide priority. The cumulative first-order RR mean (2), the future-minimum mechanism, and a much larger exact RR census are already in [@ckpxgfnksd-max's public comment on #190148](https://github.com/lefttosolve2/open-math-agents/pull/190148#issuecomment-7603371152). These are credited, not new claims. This packet adds the quantitative window estimate, asymmetric two-color expansions, signed ordering and its fixed-depth hierarchy, and the positive-proportion corollary.

## 1. Results

Let R denote the classical Ramanujan primes and N the complementary set of primes. The nth Ramanujan prime is the smallest integer r such that the interval (x/2,x] contains at least n primes for all real x≥r. Put ell=log 2, and for X>1 and H>0 write
\[
 I_j=I_j(X,H)=\int_X^{X+H}\frac{s}{(\log s)^j}\,ds,\qquad L=\log X.
\]
There is an absolute kappa>0 such that all the depth-one estimates below hold uniformly for
\[
    X e^{-\kappa\sqrt{\log X}}\le H\le X,\qquad X\longrightarrow\infty .
\]
The window selects all unordered prime pairs p≤q with X<p+q≤X+H and even sum. Each pair contributes once, including p=q. Write C_RR,C_NN for same-type counts, M for the mixed count, and D for the mixed count with R larger minus the mixed count with R smaller. Then
\[
\begin{aligned}
 C_{RR}&=\tfrac18 I_2+\tfrac{1-\ell}{4} I_3+O(I_4),\\
 C_{NN}&=\tfrac18 I_2+\tfrac{1+\ell}{4} I_3+O(I_4),\\
 M&=\tfrac14 I_2+\tfrac12 I_3+O(I_4),\\
 D&=\tfrac{\ell^2}{2} I_4+2\ell^2(1+\ell) I_5+O(I_6).
\end{aligned}
\tag{1}
\]
In particular the fraction of all mixed pairs in the window with the Ramanujan member the larger one is
\[
  \frac12+\ell^2L^{-2}+O(L^{-3}).
\]
For H≤X/L within the admissible range the expansion refines to
\[
  \frac12+\ell^2L^{-2}+(2+4\ell)\ell^2 L^{-3}+O(L^{-4}).
\]
The I_j form of (1) is valid for the full window range, including H=X. These are proportions of **pairs**, not of sums n, and this is an unconditional effect, not a random-prime hypothesis.

Write r(n)=A204814(n). The first line of (1) is exactly the sum of r(n) over X<2n≤X+H. It recovers the previously established cumulative result
\[
 \sum_{1\le n\le Y}r(n)\sim\frac{Y^2}{4(\log Y)^2}.
\tag{2}
\]
Also there are constants c_1,c_2>0 such that every sufficiently large window in the stated range contains at least c_1 H integer half-sums n with r(n)≥c_2 X/(\log X)^2.

**Fixed-depth extension.** Split the primes into two classes as above, then apply the same threshold construction within each class, iterating a fixed number d of times. Each length-d word w in letters r and n selects a class S_w; r keeps the threshold-jump elements, n their complement in the input class. Let b(w) be its number of n letters. For distinct words U,V, define D_{U,V} to count pairs of these types with U larger minus pairs with V larger. For fixed d, possibly with a smaller kappa depending on d,
\[
 D_{U,V}
   =2^{-2d}\,2(b(V)-b(U))\ell^2 I_4+O_d(I_5).
\tag{3}
\]
The fraction with U larger is
\[
 \frac12+(b(V)-b(U))\ell^2 L^{-2}+O_d(L^{-3}).
\tag{4}
\]
If b(U)=b(V), the **absolute** signed difference is O_d(X² exp(−rho sqrt(log X))) for some rho>kappa, despite the two classes being disjoint. This is not a claim that the underlying integer sets are equal. The d-dependent estimates are not uniform as d grows.

There is also a test-function form of (3): weight a pair by a bounded Lipschitz g(p/(p+q)), evaluated at its smaller prime p. Replace the factor ell² in (3) by
\[
 \ell \int_0^{1/2} g(t)\log((1-t)/t)\,dt
\]
and allow the error to depend on g. The equal-b cancellation has the same exponential error for each such fixed g.

## 2. Future minima and smooth counting functions

For any class S constructed here, let P_S(x) count its members ≤x and let D_S(x)=P_S(x)-P_S(x/2). This is constant between integers. Assume D_S(x)→∞, which will follow inductively. The future minimum
\[
 F_S(x)=\min_{y\ge x}D_S(y)
\]
is nondecreasing. At integers, F_S(j-1)=min(D_S(j-1),F_S(j)). If F_S jumps at j, then D_S(j)>D_S(j-1); D_S can increase by at most one, and only at a member of S. Hence the jump size of F_S is one and its jumping points are exactly the first places at which the levels n≥1 remain satisfied forever. In particular their counting function is F_S itself, as F_S(0)=0. The complement has counting function P_S−F_S. This includes the classical Ramanujan/non-Ramanujan split and is the threshold/last-violation mechanism already present in the Ramanujan prime literature and the prior #190148 comment.

Define T A(x)=A(x/2), and use li(x)=integral from 2 to x of 1/log t for sufficiently large x. For a fixed word w with a=d−b occurrences of r and b occurrences of n, set
\[
 A_w(x)=(1-T)^a T^b\,\operatorname{li}(x).
\]
We claim, with constants depending on d, that
\[
 P_{S_w}(x)=A_w(x)+O_d\big(xe^{-c_d\sqrt{\log x}}\big).
\tag{5}
\]
For the empty word this is the classical quantitative PNT. For the inductive step, let A=A_w and assume (5); D_S(y)=(1-T)A(y)+O(y e^{-c\sqrt{\log y}}). The derivative of (1-T)A(y) is asymptotic to 2^{-(d+1)}/log y, by the finite translation formula below. Thus G=(1-T)A is eventually increasing, positive and asymptotic to 2^{-(d+1)}y/log y. For x≤y≤2x we have D_S(y)≥G(x)-O(xe^{-c'\sqrt{\log x}}). For y≥2x the PNT error is o(G(y)) uniformly as x→∞, and G(y)≥G(2x)∼2G(x), so D_S(y)>G(x) there for large x. The upper bound for the minimum follows from D_S(x). This gives (5) for the r child; subtracting from P_S gives (5) with smooth term T A for n. The induction also proves the needed D_S→∞. Equal depth words with equal b have exactly the same smooth term, including all constants for large x.

For later use,
\[
 \rho_w(x):=A'_w(x)
 =\sum_{j=0}^{a}(-1)^j\binom aj
        \frac{2^{-b-j}}{\log x-(b+j)\ell}.
\tag{6}
\]
Its leading numerator mass is m=2^{-b}(1-1/2)^a=2^{-d}. Its first logarithmic-shift moment divided by m is a_w=(b-a)ell: differentiate (1−z)^a or sum j times the binomial coefficients at z=1/2. In particular rho_w is eventually positive. The second shift moment similarly gives a finite real B_w, so for z=log x,
\[
 \rho_w(x)=m(z^{-1}+a_w z^{-2}+B_w z^{-3}+O_d(z^{-4})).
\]
For the initial split rho_R(x)=1/log x−1/[2(log x−ell)] and rho_N(x)=1/[2(log x−ell)].

## 3. Replacing the two counting measures

Here are details of uniformity for the short windows and their diagonals. Fix the depth (or just the two first-generation classes), take c=min(c_d,1)>0 in (5), choose eta=c/8 and then kappa<eta/4. Set Y=X exp(−eta sqrt(L)); then for x in [Y,2X] the sup discrepancy between P_S(x) and A_S(x) is at most E=O_d(X exp(−(c/2)sqrt(L))). Both smooth densities are bounded by O_d(1/L) on that interval. Dropping pairs with smaller prime <Y costs O(XY) by counting integers. Ignore prime 2 pairs when imposing even sum, at cost O(X); two odd primes automatically have even sum. A diagonal convention likewise costs O(X).

On the region p≤q, p,q≥Y and X<p+q≤X+H, hold p fixed and integrate over
\[
   \max(Y,p,X-p)\le q\le X+H-p
\]
with the relevant open endpoints. The variation in q of the weight g(p/(p+q)) is at most its Lipschitz constant, since the ratio is monotone and moves by at most one. Integration by parts against the difference of counting measures replaces the inner sum with its smooth integral with error O_g(E+1) for each p. For the outer replacement the resulting smooth-proxy inner integral is O_g(X) and Lipschitz with constant O_g(1): its two clipped endpoints move at speed at most one, and where both intervals overlap, p/(p+q) changes at speed O(1/X) since p+q≥X. Empty intervals are assigned zero and share the same Lipschitz bound across their endpoints. Its total variation is O_g(X). A second Stieltjes integration by parts therefore costs O_g(XE). These bounds apply to each orientation separately and also to weights of either sign.

Consequently one can integrate rho_U(p)rho_V(q) against dp dq on this truncated region with absolute error O_{d,g}(X² exp(−eta sqrt(L))) (enlarging the constant, and including O(X) for diagonals and parity). After change of variables s=p+q, t=p/s, the smooth integral is
\[
   \int_X^{X+H} s\,ds \int_{Y/s}^{1/2}
      g(t)\rho_U(st)\rho_V(s(1-t))\,dt.
\tag{7}
\]
The absolute error is o(I_j) for every fixed j, since H≥X exp(−kappa sqrt(L)), I_j is comparable to HX/L^j, and eta>kappa. The rate also establishes the exponential bound when the two smooth oriented terms cancel exactly.

## 4. Coefficients and signs

In (7) let Z=log s, u=log t, v=log(1−t). On the truncated region |u|=O(sqrt(L)) and v is bounded. Equation (6) gives the uniform expansion
\[
 \rho_w(st)=m\!\left[Z^{-1}+(a_w-u)Z^{-2}
    +(B_w-2a_wu+u^2)Z^{-3}
    +O_d\big((1+|u|^3)Z^{-4}\big)\right].
\tag{8}
\]
The bound is obtained from finite geometric expansion of reciprocals: all offsets u−(b+j)ell have modulus <Z/2 for large X. Products have integrable remainder profiles since log t has all finite moments on (0,1/2]. Extending each coefficient integral to 0 affects it by O_d(exp(−eta sqrt(L)) times a fixed power of L), negligible to any fixed inverse logarithmic precision. The same estimates apply straightforwardly to the v factors.

The signed integrand in (3) is rho_V(st)rho_U(s(1−t)) minus rho_U(st)rho_V(s(1−t)). The terms of orders Z^{-2},Z^{-3} cancel. At Z^{-4}, the difference of the linear offsets in the third-order factors contributes 2(a_V−a_U)(v−u); the product of the two second-order factors contributes −(a_V−a_U)(v−u). The result is m²(a_V−a_U)(v−u). Since the integral of v−u over 0<t<1/2 is ell and a_V−a_U=2(b(V)−b(U))ell, this proves (3), including its weighted version. The total mixed count for these two classes is m² I_2+O_d(I_3), so D/(2 mixed count) has the coefficient in (4). If b agrees, the two rho functions are literally the same and their oriented proxy difference vanishes, proving the stronger error assertion from Section 3.

At depth one the signed integrand has the exact identity (A=Z+u, B=Z+v):
\[
 \rho_N(st)\rho_R(s(1-t))-\rho_R(st)\rho_N(s(1-t))
   =\frac{\ell(v-u)}{2 A B (A-\ell)(B-\ell)}.
\tag{9}
\]
The reciprocal product is
\[
 Z^{-4}\left[1-2(u+v-\ell)Z^{-1}
           +O\big((1+u^2+v^2)Z^{-2}\big)\right].
\]
Integration uses
\[
 \int_0^{1/2}(v-u)\,dt=\ell,\qquad
 \int_0^{1/2}(v-u)(u+v-\ell)\,dt=-2\ell-2\ell^2 .
\]
For example the latter is the difference of the v² and u² integrals, minus ell², using the primitive t[(log t)^2−2log t+2]. This yields the fourth line of (1). For the remaining lines use (8) to second order, with m=1/2, a_R=−ell, a_N=ell, and integral of u+v equal to −1. Dividing D by 2M at H≤X/L gives the stated refinement because log s=L+O(1/L). At H up to X the lower-order integral I_j is retained as needed. Formula (2) follows by dyadically summing the H=X result, using the antiderivative asymptotic integral of s/(log s)^2, and bounding the small-s part by O(s²). More explicitly, terms for s≤sqrt(2Y) are O(Y) and the remaining summed O(I_3) error is O(Y²/log³Y).

## 5. Many large multiplicities in every admissible window

The classical upper-bound sieve for ordinary Goldbach representations (Selberg's estimate suffices) yields
\[
 r(n)\ll \frac{X}{L^2}\,\mathfrak s(n),\qquad
 \mathfrak s(n)=\prod_{p\mid n,\,p>2}\frac{p-1}{p-2},
\]
for X<2n≤X+H; this is only an upper bound, not Hardy–Littlewood's conjectured asymptotic. Set h(p)=((p−1)/(p−2))²−1=2/p+O(p^{-2}) at odd primes, h(2)=0, and extend multiplicatively to squarefree integers and by zero on nonsquarefree integers. Then s(n)^2=sum_{d|n}h(d). Counting multiples of d in the half-sum interval and bounding nonnegative sums by Euler products gives
\[
 \sum_{X<2n\le X+H}\mathfrak s(n)^2
 \le \tfrac H2\prod_{p\le 2X}(1+h(p)/p)
         +\prod_{p\le 2X}(1+h(p))
 \ll H+(\log X)^2
 \ll H .
\]
Here the first product converges by comparison with sum p^{-2}, and the second uses the classical Mertens prime reciprocal estimate. Thus the sum of r(n)^2 over the window is O(HX²/L⁴). By (1) the sum of r(n) is at least c HX/L²; sums below a sufficiently small absolute multiple of X/L² contribute at most half of that. Apply Cauchy–Schwarz to the remaining indexes. There are at least c_1 H with r(n)≥c_2X/L².

**What remains open.** Neither these averages nor the positive-proportion estimate precludes rare large n with small r(n). The last occurrence itself, eventual growth for every n, and monotonicity of the true last-occurrence positions are not established. Finite inversions of bounded maxima do not refute the corresponding infinite claim.
