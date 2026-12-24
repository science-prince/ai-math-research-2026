# MO-130638: sharp stopping intervals for the modified real AGM

**Scope.** This is an independent adjacent real-analysis result for original queue item 39 (Find a Proof), not a new solution of the registered statement and not an official submission. The registered theorem is a finite telescoping identity for the upper coordinate of the modified arithmetic–geometric iteration. The available local statement and earlier local argument already describe its shift invariant. Here we study the actual error normalized by the current gap, the sharp uniform convergence bound, and the real signed domain.

## 1. Shift, gap, and signed domain

Write the state as $(\xi,\eta,\zeta)$, put $A=\xi-\zeta,\ B=\eta-\zeta$, and use the nonnegative square root $w=\sqrt{AB}$ only when $AB\ge0$. Thus
$$
\xi'=\frac{\xi+\eta}{2},\quad \eta'=\zeta+w,\quad \zeta'=\zeta-w,
\qquad
A'=\frac{A+B}{2}+w,\quad B'=2w. \tag{1}
$$
A real orbit is indefinite precisely for the following initial shifted coordinates:

* $A,B>0$: both stay positive. Swapping the initial pair does not change the next state or common limit. If needed, order the initial pair with $A\ge B$.
* $AB=0$: one transition yields $((A+B)/2,0)$ in shifted coordinates, then repeated halving of the first coordinate. In this case $\zeta$ is constant, and both $\xi,\eta$ converge to the initial $\zeta$ (also for a negative nonzero axis coordinate).
* $A=B<0$: write $A=B=-u^2$, $u>0$. The first step has $(A',B')=(0,2u^2)$ and $\zeta'=\zeta-u^2$. The axis case then gives common limit $\zeta-u^2$.

If $AB<0$ even the first step is undefined. If $A=-u^2<0,\ B=-v^2<0$ with positive $u\ne v$, then $(A',B')=(-(u-v)^2/2,2uv)$ and its product is strictly negative: one step is valid and the second is not. This signed classification is for the *partially defined real* square-root recurrence, not for the arbitrary totalization of square root at negative arguments in a formal library.

For ordered nonnegative $A,B$ let $x=\sqrt A,\ y=\sqrt B$. For $x+y>0$ put
$$
d=\xi-\eta=A-B,\qquad r=\frac{x-y}{x+y}\in[0,1].
$$
Equation (1) gives $A'=2((x+y)/2)^2,\ B'=2xy$ and
$$
d'=\frac{(x-y)^2}{2}=\frac{r}{2}d. \tag{2}
$$
In particular order is preserved. Also $\eta' - \eta=xy-y^2\ge0$, while $\xi-\xi'=d/2\ge0$. The ordered endpoints are nested and their gap is at most halved, so they converge to the same $L$. In the strictly positive case put $u_n=2^{-n/2}\sqrt{A_n}$ and $v_n=2^{-n/2}\sqrt{B_n}$. These are the standard AGM iterates by (1), and $2^{-n}\zeta_n\to-\operatorname{AGM}(x_0,y_0)^2$: use $\zeta_n=\xi_n-2^n u_n^2$, boundedness of $\xi_n$, and convergence of $u_n$. The AGM is at least the positive initial $y_0$, so $\zeta_n\to-\infty$.

The next ratio is
$$
r'=\Phi(r)=\frac{1-\sqrt{1-r^2}}{1+\sqrt{1-r^2}}
          =\frac{r^2}{(1+\sqrt{1-r^2})^2},\qquad \frac{r^2}{4}\le \Phi(r)\le r^2. \tag{3}
$$
For the first identity note that $\sqrt{A'}=(x+y)/\sqrt2$ and $\sqrt{B'}=\sqrt{2xy}$, and that $2\sqrt{xy}/(x+y)=\sqrt{1-r^2}$. The rationalized expression follows from $(1-s)(1+s)=r^2$ for $s=\sqrt{1-r^2}$. Put $r_i=\Phi^{\circ i}(r_0)$. For $d_0>0$,
$$
\frac{d_n}{d_0}=2^{-n}\prod_{i=0}^{n-1}r_i
          \le 2^{-n} r_0^{2^n-1}. \tag{4}
$$
This is double-exponential for every fixed $0<r_0<1$. The exact supremum of $d_n/d_0$ over strictly positive unequal seeds, for each fixed $n$, is nevertheless $2^{-n}$: the positive family $A=(1+r_0)^2,\ B=(1-r_0)^2$ realizes every $0<r_0<1$, and $\Phi(1)=1$ and continuity give $r_i\to1$ as $r_0\uparrow1$ for each fixed $i$. For $n\ge1$ this supremum is not attained in the strictly positive domain, but is attained on the ordered nonzero axis.

## 2. Universal normalized error and positive coefficients

At any ordered state with $d>0$, telescoping $\xi-\xi'=d/2$ and using (2) yields
$$
\xi-L=d\,U(r),\qquad
U(r)=\sum_{j=0}^{\infty}2^{-j-1}\prod_{i=0}^{j-1}\Phi^{\circ i}(r),
\qquad U(r)=\frac12+\frac r2 U(\Phi(r)).
\tag{5}
$$
The empty product is one. The products lie in $[0,1]$, so the series is uniform on $[0,1]$; $U$ is continuous, $U(0)=1/2$ as the ratio extension at a balanced state, and $U(1)=1$ is the exact axis value. In a balanced state $d=0$, the identity itself is exact regardless of that extension, because $L=\xi=\eta$. If $A=B=0$, no ratio needs to be formed.

For $0<r\le1$ the denominator in (3) can also be eliminated as $\Phi(r)=2(1-\sqrt{1-r^2})/r^2-1$. The binomial expansion at zero gives
$$
\Phi(r)=\sum_{k\ge1}\frac{C_k}{4^k}r^{2k},\qquad
C_k=\frac1{k+1}\binom{2k}{k}.
\tag{6}
$$
This holds at $r=1$ by nonnegative monotone convergence as $r\uparrow1$; its sum there is one. For $r=0$ both sides vanish. Iterates of $\Phi$ and each product in (5) therefore have nonnegative power-series coefficients by nonnegative multiplication and composition. For $r<1$ all internal arguments in nontrivial compositions are $<1$; for $r=1$ the same expressions follow by passage from below. The series and coefficient sums can be regrouped by monotone convergence. Since the least degree of $\Phi^{\circ i}$ is $2^i$, the $j$-factor product starts at degree $2^j-1$. Every nonconstant term of $U$ has odd degree, since the factor $\Phi^{\circ 0}(r)=r$ is odd and all later factors are even. Each odd coefficient is strictly positive: the linear term is $r/4$, and the term $r\Phi(r)/8$ alone gives strictly positive coefficients at all subsequent odd degrees. The coefficient sum is $U(1)=1$.

We have
$$
\Phi(r)=\frac{r^2}{4}+\frac{r^4}{8}
      +\frac{5r^6}{64}+\frac{7r^8}{128}+O(r^{10}).
$$
Through degree nine, only the four product terms $1/2,\ r/4,\ r\Phi(r)/8,\ r\Phi(r)\Phi(\Phi(r))/16$ from (5) contribute. The fourth term is $r\Phi(r)^3/64+O(r^{11})=r^7/4096+3r^9/8192+O(r^{11})$. Thus
$$
U(r)=P_7(r)+\frac{59}{8192}r^9+O(r^{11}),\qquad
P_7(r)=\frac12+\frac r4+\frac{r^3}{32}+\frac{r^5}{64}+\frac{41r^7}{4096}.
$$

## 3. Sharp two-sided bracket and a stopping rule

For every $r\in[0,1]$,
$$
P_7(r)+\frac{59}{8192}r^9\ \le\ U(r)\ \le\
P_7(r)+\frac{791}{4096}r^9. \tag{7}
$$
To prove it, write $(U-P_7)/r^9$ for $r>0$ as the series with constant coefficient $59/8192$ and the remaining strictly positive coefficients in subsequent even degrees. It extends at $r=0$ with value $59/8192$; its value at $r=1$ is $1-P_7(1)=1-3305/4096=791/4096$. These are the largest valid lower coefficient and the smallest valid upper coefficient even for $0<r<1$, since both boundary limits are approached by the strictly positive family from Section 1. In the interior the inequalities for the normalized residual are strict. The same argument works with any Taylor prefix through an odd degree: take the first omitted exponent, use its coefficient for the lower bound, and use the unspent total coefficient mass for the upper bound.

Return the interval
$$
\left[
 \xi-d\left(P_7(r)+\frac{791}{4096}r^9\right),\
 \xi-d\left(P_7(r)+\frac{59}{8192}r^9\right)
\right]. \tag{8}
$$
The width is exactly $(1523/8192)d r^9$. The lower endpoint is exact on the ordered nonzero axis; both endpoints coincide with the limit at balance. Since $d=r(x+y)^2$, for fixed scale the width is of order $r^{10}$. For instance, the positive seed $x=1.01,\ y=0.99$ has $r=0.01,\ d=0.04$ and width $1523/204800000000000000000000$ (about $7.44\cdot10^{-21}$). Use width $\le\varepsilon$ for an interval guarantee, or width $\le2\varepsilon$ for a midpoint error $\le\varepsilon$. Root extraction in ordinary floating point alone does not certify an interval. With certified $r_-\le r\le r_+$, put $r_+$ on the left in (8) and $r_-$ on the right; both polynomials are monotone on $[0,1]$. Without subtracting nearly equal square roots, $r=d/(\sqrt A+\sqrt B)^2$. Consequently rational outward enclosures for the roots give rational enclosures for $r$ by dividing $d$ by the squared upper and lower sums in reverse order.

## 4. Attribution and evidence limits

* Semjon Adlaj, [*An Eloquent Formula for the Perimeter of an Ellipse*](https://www.ams.org/notices/201208/rtx120801094p.pdf), *Notices AMS* 59(8), 2012, introduced the MAGM context. The author's accessible [2021 workshop notes](https://semjonadlaj.com/WrkShps/GMAGM.pdf) already discuss quadratic convergence and iterative bounding intervals for related elliptic computations. Neither the iteration, convergence alone, nor the existence of a convergence interval is claimed new.
* [NIST DLMF 19.8.6](https://dlmf.nist.gov/19.8.E6) gives the classical AGM series for the elliptic integral of the second kind. Our limiting expansion $\xi-L$ in (5) recovers the classical relation $L-\zeta=x^2 E(k)/K(k)$ for ordered positive $x,y$ with complementary modulus $k'=y/x$: the normalized $x_n^2-y_n^2$ are the squared AGM corrections in that formula. [DLMF 19.12.1–3](https://dlmf.nist.gov/19.12) implies $L-\zeta\sim x^2/\log(4x/y)$ as $y/x\downarrow0$ for fixed positive $x$. These are attribution and consistency, not new elliptic identities.
* The locally cached Left to Solve statement references [MathOverflow 130638](https://mathoverflow.net/questions/130638) and is identical in scope to the usual finite upper-coordinate telescoping statement. A local prior proof already derived the two shifted square invariants. The original MathOverflow page did not open in the search tool. The accessible original author question on [Mathematics Stack Exchange](https://math.stackexchange.com/questions/391382/modified-arithmetic-geometric-mean) explicitly shows a different notation/formula for its third coordinate, so it is not substituted for the cached canonical statement.
* The independent contribution of this packet is the explicitly proved real domain, exact contraction/supremum, and the positive normalized tail series with its sharp fixed-degree stopping certificates. We did not establish literature priority. The accompanying Lean 4 code checks finite rational algebra, interval transfer, and the coefficient calculation modulo degree 10. Neither the real infinite-series argument nor the registered Mathlib theorem is being claimed as kernel-checked. The Python replay independently expands the Catalan products and encloses the nonnormalized triple recursion by outward-rounded dyadics. Finite replays are supporting evidence, not the proof of (7).
* No official issue status or PR was rechecked, and no submission was made. Official admissibility is not asserted.
