# Multiplicity of one ordinal among power bracketings

**Separate result for original queue #28 (OEIS A199812).** A199812
counts how many distinct values occur. Here we count how many bracketings
produce each fixed value, and find the sharp logarithmic asymptotic of
the largest of these multiplicities. This is not a new submission of the
already accepted distinct-count theorem. The ordinal and analytic claims
below are paper proofs. Lean checks the finite-order spine bijection,
the block decomposition, and the relevant uniqueness and order lemmas.

## Result

For a binary bracketing $T$ of $n$ copies of $\omega$, write its
value as $\omega^{\omega^{\beta(T)}}$. Let $f_\beta(n)$ count
bracketings with label $\beta$, and let $M_n=\max_\beta f_\beta(n)$.
Then:

1. For every $\beta<\varepsilon_0$, $E_\beta(z)=\sum_n f_\beta(n)z^n$
   is an explicitly computable rational function. If the largest
   exponent in the Cantor normal form of $\beta$ is $\theta>0$
   and appears $k$ times (writing coefficient $k$ as $k$
   identical summands), then
   $$
      f_\beta(n)\sim D_\beta\,n^{k-1}R_\theta^{-n}/(k-1)!,
      \qquad D_\beta>0.
   $$
   The rate $R_\theta^{-1}$ strictly increases with $\theta$
   and is always less than 4. The finite-ordinal case is a monomial.
2. The largest fibre has a sharp stretched-exponential deficit:
   $$
      \log M_n=n\log4-c_* n^{1/3}+O(\log n),\qquad
      c_*=3\cdot 2^{-2/3}(\pi\log2)^{2/3}.
   $$
   An explicitly chosen pure tower realizes the lower bound
   $$
      (1+o(1))\frac{\log2}{2n}\,4^n e^{-c_* n^{1/3}}.
   $$
   The universal upper bound is
   $e^{\pi^2/6}4^n e^{-c_*n^{1/3}}$. The power of $n$ in the
   true maximum is not determined by these inequalities.
3. The hereditary normal-form height of every maximizing label is
   $$
      \left(\frac{2\pi^2 n}{\log2}\right)^{1/3}
      +O(n^{1/6}\sqrt{\log n}).
   $$
   In particular, the maximum probability of a specified ordinal
   value under the uniform Catalan distribution is
   $\exp(-c_* n^{1/3}+O(\log n))$, not exponentially small in $n$.

The label recursion used below is the one already written by Deedlit
in [the original MathOverflow discussion](https://mathoverflow.net/a/103653).
That answer also shows that the hereditary normal-form order is independent
of the infinite starting ordinal. Since that normalization is performed on
each individual bracketing, the multiplicity statements extend to any
infinite starting ordinal using its corresponding labels. We prove the
formulas for $\omega$ explicitly. Our new claims are the fibre formulas
and extremal multiplicity, not the prior count of distinct normal forms.

## 1. Exact fibres and initial segments

The standard ordinal laws $(x^a)^b=x^{ab}$ and
$\omega^a\omega^b=\omega^{a+b}$ give
$$
   \beta(\text{leaf})=0,\qquad
   \beta(L^R)=\beta(L)+\omega^{\beta(R)} .
$$
The function $\beta\mapsto\omega^{\omega^\beta}$ is strictly increasing.
Along the left spine, a bracketing is uniquely the leaf followed by the
ordered list of its right subtrees, listed from the innermost left
branch outward. Iteratively attach those right subtrees to recover the
original bracketing. Size is one plus the sum of their leaf counts.

For a left-spine word of right-subtree labels $a_1,\ldots,a_\ell$, sum
the powers $\omega^{a_1}+\cdots+\omega^{a_\ell}$ in that order.
Appending $\omega^a$ deletes a suffix of strictly smaller exponents
and preserves exponents equal to $a$. Thus its final hereditary
normal form consists precisely of the weak right-to-left records of
the word: a label survives if and only if no later label is greater.
Indeed a later larger entry erases it if it has not already been erased,
and no other append erases it; all equal records survive.

For a target $\beta=(\alpha_1,\ldots,\alpha_k)$, a weakly decreasing
list of Cantor exponents, every realizing word decomposes uniquely as
$$
  w_1\,\alpha_1\,w_2\,\alpha_2\cdots w_k\,\alpha_k,\qquad
  w_i\text{ an arbitrary word of labels strictly below }\alpha_i.
$$
The $\alpha_i$ marks are exactly the right-to-left weak records,
and there is no suffix after the last mark since the last entry always
survives. In any intervening block all entries must be smaller than
the next mark: otherwise the rightmost largest entry at least as large
as the next mark would itself survive. Conversely, all listed blocks
are erased by their following marks, which persist by weak decrease.
This also proves the empty target has only the one-leaf bracketing.
Inductively using empty blocks realizes every hereditary normal form
below $\varepsilon_0$ with a positive finite number of leaves.

Let $H_\alpha(z)=\sum_{\gamma<\alpha}E_\gamma(z)$, a coefficientwise
finite sum, and $P_j=\prod_{i=1}^j E_{\alpha_i}/(1-H_{\alpha_i})$
with $P_0=1$. Then the exact formulas are
$$
   E_\beta=zP_k,\qquad
   H_\beta=z\sum_{j=0}^{k-1}\frac{P_j}{1-H_{\alpha_{j+1}}}.
   \tag{1}
$$
For the second, compare the normal form lexicographically with
$(\alpha_1,\ldots,\alpha_k)$. There is a unique number $j<k$ of
initial matching marks; all the remaining raw labels must be strictly
below $\alpha_{j+1}$. To see the last assertion, the first remaining
survivor, if any, is the maximum of the remaining raw suffix. The suffix
can be empty as well. This gives (1) with the same uniquely determined
blocks at the matched marks. For $\beta=0$, $E_0=z$ and $H_0=0$.
Formula (1) recurses only on the finitely many lower-height child
normal forms, establishing rationality.

As an example, for a positive integer $m$ and $k\ge1$,
$$
   E_{\omega^m k}(z)=
        \frac{z^{1+(m+1)k}}{(1-z-z^2-\cdots-z^m)^k}.
$$
The fibre of label $\omega^2$ has a shifted Fibonacci number of
bracketings, even though the label itself does not vary with $n$.

## 2. Dominant pole of a fixed fibre

For every $\theta>0$, there is one positive $R_\theta$ where
$H_\theta(R_\theta)=1$ strictly inside the disk where both
$E_\theta,H_\theta$ are analytic. In fact $R_\theta>1/4$.
Here is a simultaneous height induction. For a positive finite
$\theta$, $H_\theta=z+\cdots+z^\theta$. For larger height use the
already constructed roots of the children in (1); treat the root of
$H_0=0$ as $+\infty$. The formula is analytic on the disk up to the
smallest finite child root, since the child series have nonnegative
coefficients. The $j=0$ term in $H_\theta$ diverges when $z$
approaches that root from below: the leading child has the smallest
root. To justify that order, whenever $0<a<b$ and both roots have
already been constructed, we have $H_b\ge H_a+E_a$
coefficientwise and $E_a(x)>0$ at positive $x$ inside the two
radii under comparison. If $R_a\le R_b$, evaluating at $R_a$
would contradict $H_b(R_a)\le1$. Thus $R_b<R_a$.
This comparison applies also after new roots have been constructed.

For all labels $H_\theta(1/4)\le1/2$, the total Catalan generating
function at $1/4$. The coefficient of $z$ in $H_\theta$ is 1,
so $H_\theta$ is strictly increasing on the positive interval and
its derivative at the root is positive. The preceding divergence
proves the existence and uniqueness strictly above $1/4$ and
strictly before the first child root. For a fixed $\theta>0$, the
denominator $1-H_\theta$ has no other zero on $|z|=R_\theta$:
equality in the triangle inequality with the sum equal to 1
would make all nonzero terms positive real, and the $z$ term
then forces $z=R_\theta$.

If $\theta$ is the largest child of $\beta$, all other child
functions in (1) are analytic through $|z|=R_\theta$. For
$\theta>0$, the factor $E_\theta/(1-H_\theta)$ has there a
unique simple pole, and its coefficient relative to
$(1-z/R_\theta)^{-1}$ is
$E_\theta(R_\theta)/(R_\theta H_\theta'(R_\theta))>0$.
The $k$ copies give order $k$, and all other factors are finite
and positive there. Thus the top pole coefficient is
$$
   D_\beta=R_\theta
     \left(\frac{E_\theta(R_\theta)}
                  {R_\theta H_\theta'(R_\theta)}\right)^k
     \prod_{\alpha_i<\theta}
          \frac{E_{\alpha_i}(R_\theta)}{1-H_{\alpha_i}(R_\theta)} .
$$
Rational partial fractions now give claim 1. For $\theta=0$,
the formula is exactly $E_\beta=z^{k+1}$; $E_0=z$ was handled
separately. These are statements about each fixed ordinal. The next
sections give an upper bound uniform even for an ordinal varying with
$n$.

## 3. Height caps and a uniform bound on individual fibres

Define the normal-form height $h(0)=1$ and
$h(\alpha)=1+\max_i h(\alpha_i)$ for a nonzero label with children
$\alpha_i$. Write $\tau_0=0,\ \tau_{j+1}=\omega^{\tau_j}$.
By induction $h(\alpha)\le j$ exactly when $\alpha<\tau_j$:
a finite sum of decreasing powers is strictly below a single
$\omega^{\tau_{j-1}}$ precisely when each exponent is smaller
than $\tau_{j-1}$. In particular height is nondecreasing in the
ordinal order. The largest raw left-spine label survives, so the
height of a bracketing's label is one plus the maximum height
of its raw spine labels, with empty maximum defined as zero.

Let $B_j=H_{\tau_j}$, counting bracketings with height at most $j$.
Independently of the rest of (1), the spine description now gives
$$
 B_0=0,\quad B_j=\frac{z}{1-B_{j-1}}
     =\frac{z Q_{j-1}}{Q_j},\quad
 Q_0=Q_1=1,\quad Q_j=Q_{j-1}-zQ_{j-2}\quad(j\ge2).
 \tag{2}
$$
For $x>0$ where $B_j(x)$ is finite, $B_{j-1}(x)<1$;
all series in the following argument converge. For $\beta$ in cap
$j$ write $L_j(\beta)=B_j-H_\beta$ (the upper tail including
$\beta$) and $U_j(\beta)=E_\beta/L_j(\beta)$, both evaluated
at $x$ unless otherwise indicated.

**Prefix injection.** Extend the spine of any bracketing of label
$\beta$ by any word over subtrees of height at most $j-1$.
The result remains in cap $j$, and has label at least $\beta$.
The original spine can be recovered: the successive partial spine
labels strictly increase, since they are sums of positive ordinal
powers. Thus there is at most one prefix with label $\beta$.
This injective weighted construction gives
$$
 L_j(\beta)\ \ge\ E_\beta/(1-B_{j-1}),\qquad
 U_j(\beta)\ \le\ x/B_j. \tag{3}
$$
The fixed initial leaf is not counted again when extending a spine.

**First-marker injection.** For nonempty $\beta=(a,s)$, let $s$
be its list after the first child (also regarded as a label).
Build a raw spine from a word of labels below $a$, followed by
a child of label $\ge a$ in cap $j-1$, followed by a spine
with label $\ge s$ in cap $j$. The result has label
$\ge\omega^a+s$ by monotonicity of ordinal addition, because the
initial lower block is erased by the marked child. The decomposition
is injective by cutting at the first raw label $\ge a$;
the chosen subtrees and suffix are recovered literally. This gives
$$
 L_j(\beta)\ \ge\
      \frac{L_{j-1}(a)L_j(s)}{1-H_a},
 \quad
 E_\beta=\frac{E_a E_s}{1-H_a},
 \quad
 U_j(\beta)\le U_{j-1}(a)U_j(s). \tag{4}
$$
The factors $L_j(s)$ and $E_s$ each include the one base leaf of
the entire construction. This explains why there is no extra $x$
in (4). For a singleton list $(a)$ the first-marker lower bound
is equality: being at least $\omega^a$ is equivalent to some
spine child being at least $a$.

When $\beta$ has exact height $j$, its first and largest child
has height $j-1$, so (3)--(4) and induction from $j=1$ give
$$
       U_j(\beta)\ \le\ \prod_{i=1}^{j}\frac{x}{B_i(x)}
              = Q_j(x).
       \tag{5}
$$
At $j=1$ the cap contains only $\beta=0$ and the ratio is 1.
The last equality telescopes by (2).

For $h\ge2$, let $\rho_h=(4\cos^2(\pi/(h+1)))^{-1}$.
The identity
$$
 Q_h(x)= x^{h/2} U^{\rm Cheb}_h((2\sqrt{x})^{-1})
$$
follows from the same recurrence, where
$U^{\rm Cheb}_h(\cos t)=\sin((h+1)t)/\sin t$.
Thus $\rho_h$ is the least positive zero of $Q_h$ and
$Q_{h-1}(\rho_h)=\rho_h^{(h-1)/2}$.
The cap $h-1$ is finite at $\rho_h$, because its radius is
strictly larger (in the polynomial case it is infinite).
Equation (2) gives $B_{h-1}(\rho_h)=1$.

Now take **any** label of exact height $h$. Each child $a$ has
$H_a(\rho_h)< B_{h-1}(\rho_h)=1$ since $E_a(\rho_h)>0$.
Its factor $E_a/(1-H_a)$ in (1) is $U_{h-1}(a)\le1$.
For the largest child, of height exactly $h-1$, use (5) to bound
that factor by $Q_{h-1}(\rho_h)$. Hence
$$
   E_\beta(\rho_h)\le\rho_h^{(h+1)/2},\qquad
   f_\beta(n)\le \rho_h^{-(n-(h+1)/2)}. \tag{6}
$$
This bound is uniform over every ordinal of height $h$, no matter
how large its normal form is.

If $f_\beta(n)>0$ then $h\le n$, by the recursive spine
height rule. Height 1 contributes only when $n=1$.
For $n\ge2$, put $u=h+1$ and note that
$-2\log\cos t\ge t^2$ on $[0,\pi/2)$ (integrate
$2\tan t\ge2t$). From (6),
$$
 \begin{aligned}
 n\log4-\log f_\beta(n)
 &\ge u\log2+(n-u/2)(-2\log\cos(\pi/u))\\
 &\ge u\log2+\pi^2 n/u^2-\pi^2/(2u).
 \end{aligned}
$$
The minimum of $u\log2+\pi^2n/u^2$ over positive real $u$
is $c_* n^{1/3}$ at $u_0=(2\pi^2n/\log2)^{1/3}$.
Since $u\ge3$, this proves the asserted global upper bound.

## 4. A tower attaining the sharp logarithmic cost

The labels $\tau_h$ have a single maximal child at each node,
and (1)--(2) give exactly
$E_{\tau_h}(z)=z^{h+1}/Q_h(z)$, including $h=0$.
For $h\ge2$, the distinct roots of $Q_h$ are
$\lambda_\ell^{-1}$, with
$$
  t=\frac{\pi}{h+1},\quad
  \lambda_\ell=4\cos^2(\ell t),\quad
  1\le\ell\le\lfloor h/2\rfloor .
$$
Differentiating the Chebyshev identity at those roots gives the
partial fractions of the reciprocal:
$$
 [z^m]Q_h(z)^{-1}=
  \frac4{h+1}\sum_{\ell=1}^{\lfloor h/2\rfloor}
    (-1)^{\ell+1}\sin^2(\ell t)
          \lambda_\ell^{\,m+(h-1)/2}.
 \tag{7}
$$
For clarity, the coefficient of $(1-\lambda_\ell z)^{-1}$
is $-1/(\lambda_\ell^{-1}Q'_h(\lambda_\ell^{-1}))$.
Using $d(1/(2\sqrt z))/dz=-1/(4z^{3/2})$ in the Chebyshev
expression yields the factor in (7), including its sign. The
rational reciprocal is proper and has only these simple roots.

Choose $u=h+1$ to be a nearest integer to $u_0$, and put
$m=n-h-1$. Then $h\asymp n^{1/3}$ and $m\sim n$.
The first term in (7) dominates uniformly in this regime.
Indeed,
$$
  \log(\lambda_\ell/\lambda_1)
    \le-(\ell^2-1)t^2
$$
by integrating $2\tan x\ge2x$ from $t$ to $\ell t<\pi/2$.
The sum of the absolute ratios of the other terms to the first
is at most $O(h^3)e^{-3m t^2}=o(1)$: there are $O(h)$
terms and each sine-square ratio is $O(h^2)$.
The first term, using $m+(h-1)/2=n-u/2-1$, is
$$
 (1+o(1))\,\frac{\pi^2}{u^3}\,
       4^n\exp(-u\log2-\pi^2 n/u^2).
$$
Here the Taylor error in the exponent is
$O(n/u^4+1/u)=o(1)$. Integer rounding changes
$u\log2+\pi^2n/u^2$ by $O(1/u_0)=o(1)$,
using its zero derivative at $u_0$ and its second derivative
of order $1/u_0$ nearby. Since
$\pi^2/u^3\sim(\log2)/(2n)$, this proves the explicit tower
lower bound and the claimed log-asymptotic for $M_n$.

For any maximizing height, compare its upper-bound cost
$u\log2+\pi^2 n/u^2-\pi^2/(2u)$ with the tower lower bound.
The former cost without the bounded subtraction lies at most
$O(\log n)$ above the minimum. For $t=u/u_0$ the difference
from the minimum is $(\log2)u_0(t+\tfrac12t^{-2}-\tfrac32)$.
The function is strictly minimized at 1 and grows away from 1,
so $t\to1$; then it bounds a positive constant times
$(t-1)^2$. Consequently
$\lvert u-u_0\rvert=O(\sqrt{u_0\log n})$, as claimed.
Finally, the usual Catalan formula has
$\log C_{n-1}=n\log4-\tfrac32\log n+O(1)$, so dividing by
the total bracketings gives the stated probability.

A pure-tower label attains the maximum for all tested $5\le n\le15$
(tied at $n=7$); no assertion is made that a pure tower exactly
maximizes at every $n$. Neither the distinct-count theorem nor any
other official result is claimed as a new submission.
