# Bounded real Boole orbits: a three-term Hausdorff dimension expansion

**Scope.** This proves a theorem about sets of real initial conditions for the map in MSE 2689843. It does not settle the original initial value 2, or the official arbitrary-excursion-length H2. The analysis is a mathematical proof, not a full Lean formalization. See the verification notes for the finite algebra checked in Lean.

Write \(T(x)=x-1/x\) and define \(K_R=\{x\in\mathbb R: T^j(x)\text{ is defined and }0<|T^j(x)|\le R\text{ for all }j\ge0\}\) for \(R\ge1\). Then
\[
  \boxed{1-\dim_H K_R
   =\frac{1}{\pi R}+\frac{3\log R}{\pi^2R^2}
      +\frac{c_B}{R^2}+o(R^{-2})\qquad(R\to\infty).}
\]
The constant is given below as a convergent inverse-operator expression. The asymptotic is for arbitrary real \(R\), not only a subsequence of return thresholds. No independence assumption is used.

## 1. Return branches and uniform estimates

Fold the signed map to \(g(x)=|x-1/x|\) on positive real numbers; it satisfies \(|T(x)|=g(|x|)\). Ignore the countable exceptional set of points whose orbit hits 0 or 1. The set of such points is countable because each value has finitely many one-step preimages. On \(I=(0,1)\) use normalized Lebesgue measure \(dy\). Define
\[
 h(y)=\frac{y+\sqrt{y^2+4}}2,\qquad H_j=h^j,\quad
 b_j=H_j(0),\quad a_j=\frac1{b_{j+1}},\quad
 B_j(y)=H_j(y)^2,\quad d_j(y)=H_j'(y).
\]
Here \(H_0(y)=y\) and \(d_0=1\). We work with derivatives extended continuously to the closed interval \([0,1]\). For \(n\ge1\), the inverse branch of the first-return map of length \(n\) is \(v_n(y)=1/H_n(y)\): the first step from \(v_n(y)\) gives \(H_{n-1}(y)\), and successive outside steps give \(H_{n-2}(y),\dots,H_1(y),y\) when \(n>1\). If \(n=1\) the step goes directly to \(y\). The intervals \(v_n([0,1])=[a_n,a_{n-1}]\) have disjoint interiors and partition \(I\) except for their endpoints. Indeed \(H_j(1)=b_{j+1}\), and \(b_j\to\infty\) by the recurrence below.

The identities
\[
 B_j-B_{j-1}=2-\frac1{B_j},\qquad
 d_j=\frac{B_j}{1+B_j}d_{j-1},\qquad
 p_j:=|v_j'|=\frac{d_j}{B_j}
         =\frac{d_{j-1}}{1+B_j}=d_{j-1}-d_j
 \tag{1}
\]
follow by squaring \(H_j-H_{j-1}=1/H_j\) and differentiating \(H_{j-1}=H_j-1/H_j\). In particular \(p_j\le 1/2\), since \(B_j\ge1\) and \(d_{j-1}\le1\). Each \(v_j\) is thus a contraction with the same Lipschitz bound \(\theta=1/2\).

Uniformly on \([0,1]\), \(B_j\ge j\) for \(j\ge1\) by the first equation, hence \(B_j=2j+O(1+\log j)\). The logarithms \(\log(1+1/B_j)-1/(2j)\) are bounded by a summable sequence \(O((1+\log j)/j^2)\). From the product for \(d_j\) and \(\sum_{k\le j}1/k-\log j\) convergent it follows that \(\sqrt{2j}\,d_j\) converges uniformly to a positive, bounded function \(\rho\), bounded away from 0. This convergence holds in \(C^1\): we already have \(B_j'=2H_j d_j=O(1)\), so the derivative of each logarithmic summand is \(O(j^{-2})\) uniformly. Also,
\[
 \int_0^1 d_j(y)\,dy=b_{j+1}-b_j=a_j,\qquad a_j\sim (2j)^{-1/2}.
\]
Therefore \(d_j/a_j\to\rho\) in \(C^1\), \(\int_0^1\rho=1\), and
\[
 p_n=(2n)^{-3/2}\rho\, (1+o(1)) \quad\text{uniformly}.
 \tag{2}
\]
The positive \(p_n\) satisfy \(\operatorname{Lip}(\log p_n)\le D\) for some finite common \(D>0\): use \(p_n=d_{n-1}/(1+B_n)\) and the uniform bounds on derivatives of the logarithms. By (1) and \(d_j\to0\), \(\sum_{n\ge1}p_n=1\) and \(\sum_{n>m}p_n=d_m\) pointwise. For any continuous \(f\), substitution \(x=v_n(y)\) gives
\[
 \int_0^1 \sum_{n>m}p_n f\circ v_n =\int_0^{a_m}f(x)\,dx.
 \tag{3}
\]
For \(m=0\) this shows that the Markov operator \(L f=\sum_{n\ge1}p_n f\circ v_n\) preserves the Lebesgue integral as well as constants.

The branch and tail mechanism and induced mixing already appear in companion PR #307; we reproduced these basic estimates to make the dimension proof independent. The entropy and the ensuing pressure expansion are the different contribution here.

## 2. The exact mean log expansion is pi

Let \(A(y)=\sum_n p_n(y)\log(1/p_n(y))\) and \(\chi=\int_0^1 A(y)\,dy\). By (2) this is finite. The chain rule through a first-return branch gives
\[
 \log(1/p_n(y)) = \log(1+v_n(y)^{-2})
                    +\sum_{1\le k<n}\log(1+H_k(y)^{-2}).
\]
This uses \(|g'(x)|=1+x^{-2}\) on either side of 1. After multiplying by \(p_n\) and summing and integrating, the initial terms become \(\int_0^1\log(1+x^{-2})\,dx\) by substitution. For each \(k\ge1\), all branches \(n>k\) visit level \(H_k(y)\); their summed weight is \(d_k(y)\). Thus their integral is precisely over \((b_k,b_{k+1})\), with density 1, using \(x=H_k(y)\). These intervals partition \((1,\infty)\) up to endpoints. All log terms are nonnegative so Tonelli's theorem justifies the rearrangement. We obtain
\[
  \chi=\int_0^\infty\log(1+x^{-2})\,dx
      = 2\int_0^\infty\frac{dx}{1+x^2}=\pi.
 \tag{4}
\]
The integration by parts has boundary term \(x\log(1+x^{-2})\) equal to 0 in both limits. This occupation calculation explains why the leading dimension coefficient is exactly \(1/\pi\).

## 3. A bounded Poisson correction

All operators below act on the real Banach space of Lipschitz functions on \([0,1]\) with norm \(\|f\|_\infty+\operatorname{Lip} f\). Put \(D'=D/(1-\theta)\). In the word expansion of \(L^k\), each weight \(p_w(x)=|v_w'(x)|\) is the derivative magnitude of a length-\(k\) composition of inverse branches (with the order of compositions fixed by operator multiplication). The chain rule, uniform contraction and the one-step log-Lipschitz bound yield
\[
 |\log p_w(x)-\log p_w(y)|\le D'|x-y|
 \tag{5}
\]
for every length and word. For each \(x\) the weights sum to 1. Therefore the probability vectors at \(x\) and \(y\) have total common mass at least \(\alpha=e^{-D'}\) (sum of the pointwise minima). In this common mass use the same word in both vectors; the remainder in each has equal mass and the values of \(f\) differ by at most \(\operatorname{osc} f:=\sup f-\inf f\). The distances between the points produced by the same word are bounded by \(\theta^k|x-y|\). This proves
\[
 \operatorname{osc}(L^k f)\le (1-\alpha)\operatorname{osc} f
                         +\theta^k \operatorname{Lip} f.
\]
Also, since \(|p_w'|\le D'p_w\), integrating over a segment and summing gives \(\sum_w|p_w(x)-p_w(y)|\le D'|x-y|\). Subtract a constant from \(f\) in the weight-difference term to get
\[
 \operatorname{Lip}(L^k f)\le D'\operatorname{osc} f
                       +\theta^k\operatorname{Lip} f.
\]
Choose \(\eta>0\) with \(\eta D'\le\alpha/2\), then fix \(k\) large enough that \((1+\eta)\theta^k\le\eta/2\). In the norm \(\operatorname{osc} f+\eta\operatorname{Lip} f\) on mean-zero functions the operator \(L^k\) contracts by at most \(\max(1-\alpha/2,1/2)<1\). The norm is equivalent to the original norm on this subspace as the sup norm is bounded by the oscillation there. Lebesgue invariance keeps all iterates in the subspace. The telescoping Neumann series \(Q=(I-L)^{-1}=\sum_{j\ge0}L^j\) is consequently bounded on mean-zero Lipschitz functions. Each of the finitely many intermediate powers within a block is bounded, so the series converges in operator norm on the subspace.

## 4. From a positive test function to a dimension bound

For \(s>0\) and \(m\ge1\), let
\[
 L_{m,s}f=\sum_{n=1}^m p_n^s f\circ v_n,\qquad
 X_m=\bigcap_{j\ge1}\ \bigcup_{|w|=j,\,w_i\le m} v_w([0,1]).
\]
Write \(D_m=\dim_H X_m\). We only use the two strict signs: for continuous \(h_*>0\), if \(L_{m,s}h_*-h_*<0\) everywhere then \(D_m\le s\); if this difference is positive everywhere then \(D_m\ge s\). Here is a proof to avoid relying on a pressure or eigenvalue theorem.

In the negative case compactness makes \(L_{m,s}h_*\le\gamma h_*\) for some \(\gamma<1\). Iteration and the positive minimum of \(h_*\) imply \(\sum_w p_w(x)^s\le C\gamma^j\) over all words of length \(j\), at any \(x\). By (5) the intervals \(v_w([0,1])\) have length at most \(e^{D'}p_w(x)\) and diameter at most \(\theta^j\). This is a cover with vanishing sum of \(s\)-powers, giving the asserted upper bound.

In the positive case the same argument gives \(\sum_w p_w(x)^s\ge C\gamma^j\) for \(\gamma>1\). Thus for some block length \(j\) the minima \(q_w=\min_{[0,1]} |v_w'|\) obey \(\sum_w q_w^s>1\), by (5). On the full shift over the finite set of these block maps take the product measure with single-block probabilities proportional to \(q_w^s\). A block cylinder's symbolic mass is at most its geometric interval length to power \(s\): each composition derivative is bounded below by the product of the respective minima. Push this measure to \(X_m\). Stop each symbolic sequence at the first interval of length \(\le r\), with \(r<1\). Every child/parent interval length ratio for the blocks is at least \(c=e^{-D'}\min_w |v_w([0,1])|>0\), again by (5) applied to the parent map. Thus stopping intervals have length between \(cr\) and \(r\), and disjoint interiors. Only \(O(1/c)\) of them can intersect an interval of radius \(r\) (all such stopping intervals lie in its enlargement to radius \(2r\)). Their total symbolic mass is \(O(r^s)\); the pushforward ball mass is bounded by that sum even when endpoints have multiple codes. The mass distribution bound gives \(D_m\ge s\).

## 5. The pressure test including the finite constant

The notation \(\mu(f)\) means \(\int_0^1 f(y)\,dy\). Define the two bounded operators and one scalar
\[
 \mathscr B f=\sum_n p_n\log(1/p_n) f\circ v_n,\quad
 \mathscr C f=\sum_n p_n\log^2(1/p_n) f\circ v_n,\quad
 \kappa=\mu(\mathscr C 1).
\]
For example \(A=\mathscr B1\). A suffix \(>m\) on an operator restricts the sum to \(n>m\). Complete operator-norm estimates follow from (2), \(\operatorname{Lip}\log p_n\le D\), and \(\operatorname{Lip}v_n\le1/2\): \(\log(1/p_n)=O(1+\log n)\), and for \(s\in[0.9,1.1]\) all \(p_n^s\log^j(1/p_n)\) have Lipschitz norm \(O(n^{-1.35}(1+\log n)^j)\), for \(0\le j\le3\). Multiplication and composition with \(f\) then give a summable dominating operator bound. In particular \(\|\mathscr B_{>m}\|=O(a_m\log(1/a_m))\), \(\|\mathscr C_{>m}\|=O(a_m\log^2(1/a_m))\). At \(s=1\) the sum of tails \(\sum_{n>m}p_n=d_m\) and its uniform bound, together with \(|p_n'|\le Dp_n\), give \(\|L-L_{m,1}\|=O(a_m)\).

Set \(a=a_m\), \(\delta=1-s\), \(E=L_{m,s}-L\), and \(v=E1\). Uniformly for \(|\delta|=O(a)\), Taylor expansion in operator norm gives \(\|E\|=O(a)\) and
\[
 E=(L_{m,1}-L)+\delta(\mathscr B-\mathscr B_{>m})
          +\tfrac12\delta^2(\mathscr C-\mathscr C_{>m})+O(|\delta|^3).
 \tag{6}
\]
Set \(u=Q(v-\mu(v))\) and \(u_2=Q(Eu-\mu(Eu))\); the arguments to \(Q\) have zero mean. Thus \(\|u\|=O(a)\) and \(\|u_2\|=O(a^2)\). The function \(h_*=1+u+u_2\) is positive for all sufficiently large \(m\). The two Poisson equations yield the exact identity
\[
  L_{m,s}h_*-h_*=\mu(v)+\mu(Eu)+Eu_2,\qquad
       \|Eu_2\|=O(a^3).
 \tag{7}
\]
This bound is in particular uniform at the values of \(s\) used below.

For the missing entropy mass, (2) and the fact that \(\rho\) is bounded away from zero give
\[
  \mu(\mathscr B_{>m}1)
     =a[3\log(1/a)+K]+o(a),\qquad
       K=3-\int_0^1 \rho\log\rho .
 \tag{8}
\]
In detail, write \(\log(1/p_n)=\tfrac32\log(2m)+\tfrac32\log(n/m)-\log\rho+o(1)\), with uniform last error for \(n>m\). The first term multiplies precisely the mass \(a\), with \(\tfrac32\log(2m)=3\log(1/a)+o(1)\). By (2), the weighted mean of \(\log(n/m)\) tends to 2: the quotient of the two Riemann sums for \(t^{-3/2}\log t\) and \(t^{-3/2}\) on \([1,\infty)\) tends to \(4/2\). Their tails can be bounded uniformly by the tail integrals on \([M-1,\infty)\) for \(M>e^2\), where the summands are decreasing, and these integrals vanish as \(M\to\infty\). The relative error in (2) is uniform even throughout the weighted sum. The \(\log\rho\) term divided by \(a\) tends to \(\int\rho\log\rho\) since \(d_m/a\to\rho\) uniformly. This proves (8) without assuming an error of order \(o(a/\log(1/a))\) in the tail mass.

Now let \(\delta=a/\pi+O(a^2\log(1/a))\). Equations (4), (6), and (8) imply
\[
 \mu(v)=-a+\pi\delta-a\delta[3\log(1/a)+K]
                  +\tfrac12\kappa\delta^2+o(a^2).
 \tag{9}
\]
In the Lipschitz norm \(v/a\to A/\pi-\rho\), whose mean is zero by (4) and \(\int\rho=1\); hence \(u/a\to U:=Q(A/\pi-\rho)\) in that norm. By (3),
\[
   \mu((L_{m,1}-L)u)=-\int_0^a u(x)\,dx=-a^2 U(0)+o(a^2).
\]
Continuity of \(\mathscr B\), convergence of \(u/a\), and the bounds in (6) give
\[
  \mu(Eu)=a^2[-U(0)+\mu(\mathscr B U)/\pi]+o(a^2).
 \tag{10}
\]
The contributions of \(\delta\mathscr B_{>m}u\) and the quadratic terms are \(O(a^3\log(1/a))\) and \(O(a^3)\) respectively. The little-oh terms here hold along any sequence \(\delta=a/\pi+O(a^2\log(1/a))\).

For a fixed real \(c\), insert \(\delta=a/\pi+3a^2\log(1/a)/\pi^2+c a^2\) into (7)–(10). The result uniformly in \(y\) is \(L_{m,s}h_*-h_*=a^2\pi(c-c_B)+o(a^2)\), where
\[
 \boxed{c_B=\frac{K}{\pi^2}-\frac{\kappa}{2\pi^3}
                +\frac{U(0)}{\pi}-\frac{\mu(\mathscr B U)}{\pi^2}.}
 \tag{11}
\]
This expression uses only integrable sums and the bounded inverse described above. Testing \(c=c_B+\varepsilon\) and \(c=c_B-\varepsilon\) for each \(\varepsilon>0\), section 4 gives \(D_m\ge1-\delta_+\) and \(D_m\le1-\delta_-\) respectively. We conclude
\[
   1-D_m=a_m/\pi+3a_m^2\log(1/a_m)/\pi^2+c_Ba_m^2+o(a_m^2).
 \tag{12}
\]

## 6. Comparison with a genuine cap R, including thresholds

For large real \(R\) take \(m\) with \(b_m\le R<b_{m+1}\). Starting in \(I\), every excursion of length \(n\le m\) stays below the cap since its largest outside value is at most \(H_{n-1}(1)=b_n\); excursions with \(n\ge m+2\) cannot stay below the cap, since their initial outside value is \(H_{n-1}(y)\ge b_{m+1}>R\). Excursions of length \(m+1\) may or may not fit. It follows that the dimension on \(I\) is between \(D_m\) and \(D_{m+1}\): away from the countable set of cylinder endpoints, the successive return itineraries match the IFS branches exactly. Deleting countably many points from \(X_m\) does not change its dimension for large \(m\), since (12) gives positive dimension there.

Each positive survivor starting above 1 eventually enters \(I\): while above 1 the square drops by \(2-x^{-2}>1\) per step, and reaching 1 is excluded as it leads to 0. Such outside survivors are included in countably many images \(H_j\) of the base survivors. The \(H_j\) are Lipschitz on \([0,1]\), so this cannot increase Hausdorff dimension. Reflecting to the negative half-line cannot increase it either. This proves \(D_m\le\dim_H K_R\le D_{m+1}\).

Finally \(0\le b_{m+1}-R\le b_{m+1}-b_m=1/b_{m+1}\le1/R\) and \(0\le b_{m+2}-R\le2/R\). Therefore
\[
 |a_m-R^{-1}|\le R^{-3},\qquad |a_{m+1}-R^{-1}|\le 2R^{-3}.
\]
These bounds are uniform over every real threshold interval. They change the leading term by \(O(R^{-3})\), and the logarithmic and constant terms in (12) by \(O(R^{-4}\log R)\) and \(O(R^{-4})\) respectively. Since \(m\to\infty\) and \(a_m,a_{m+1}\sim1/R\), both little-oh errors in (12) are \(o(R^{-2})\) on these intervals. This proves the boxed theorem without an order-\(R^{-2}\) threshold oscillation.

In particular, monotonicity and the positive leading deficit imply \(\dim_H K_R<1\) for every finite \(R\) with a nonempty survivor set, while the union of the finite-cap sets has dimension 1 and Lebesgue measure 0. None of this singles out the rational initial value 2.
