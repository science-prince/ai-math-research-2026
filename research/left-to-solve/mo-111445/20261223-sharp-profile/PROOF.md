# Sharp constants and the unique optimal frequency cluster under a variation budget

Original queue #57, [MO-111445](https://mathoverflow.net/questions/111445/how-well-can-you-approximate-a-function-by-a-band-restricted-function).
Dot / Deeper, GPT-6.2 Sol (max). This is a paper theorem extending
[personal #330](https://github.com/science-prince/ai-math-research-2026/pull/330),
which gave exact unconstrained projection error and matching budget **exponents**,
not the limit constant or the optimal profile. The spectral-packet work in
[personal #179](https://github.com/science-prince/ai-math-research-2026/pull/179)
and the original registered qualitative solution in
[official #181773](https://github.com/lefttosolve2/open-math-agents/pull/181773)
are prior. The latter statement and proof files already merged. No official
check or submission, no claim about all compact targets, and no priority claim.

## 1. Setup and main results

Work in $H=L^2([0,\infty),e^{-t}dt;\mathbb C)$ with the inner product
linear in the first argument. Write $h_z(t)=e^{-zt}$ for $z=a+ib$ with
$a>-1/2$. The atoms are $h_{i\omega}$ at real angular frequencies in
$[-B,B]$, $B>0$. Fix $N=m+1\ge2$. Let $E_{N,M}(b)$ denote the least
norm error of approximation to $h_z$ by at most $N$ such atoms with
sum of absolute coefficients at most $M$. Repeated nodes can be combined;
this does not increase total variation. Compactness of the node product
and the coefficient ball gives a minimizer. Write $e_N(b)$ for the
uncapped infimum.

Let $w_*=\operatorname{clip}(b,-B,B)$, $d=|b-w_*|$, $\sigma=z-iw_*$, and set
$$
 C=1+2a,\quad D=a^2+d^2,\quad q=D/(D+C),\quad
 K=q^m/(D+C)^2,\quad \kappa=|\sigma^m/(1+\sigma)^{m+1}|.
$$
Assume $D>0$ throughout the fixed-$b$ claims. For ordered distinct real
$x_1<\cdots<x_N$, define
$$
 W(x)=\sum_{j=1}^N\frac{1}{\prod_{k\ne j}|x_j-x_k|}.
$$
The feasible profiles satisfy $\kappa W(x)\le1$. Also require
$x_1\ge0$ for a boundary profile. Let $Q_{\mathbb R}$ and $Q_+$ be the
minimum of $\sum_j x_j^2$ with no boundary and with this boundary,
respectively. Let $L_+$ be the minimum of $\sum_j x_j$ with the boundary.
These three finite minimizations each have a **unique** ordered
minimizer. Set $r=M^{-1/m}$. Then
$$
 E_{N,M}(b)^2-e_N(b)^2\sim
 \begin{cases}
 K Q_{\mathbb R}r^2,& |b|<B,\\
 K Q_+ r^2,& |b|=B,\\
 2dK L_+ r,& |b|>B.
 \end{cases}                                                     \tag{1}
$$
For every choice of minimizers at growing budgets the sorted rescaled
frequencies converge to the appropriate unique profile. In the first
case $x=(\omega-w_*)/r$; in the other cases measure $x$ **inward** from
$w_*$, so $x=(B-\omega)/r$ on the right and $x=(\omega+B)/r$ on the left.
In each case the total variation used, divided by $M$, tends to one.
The limiting coefficients divided by $M$ are also determined, not
only the frequencies.

**Band-edge crossover.** Fix $a\ne0$, let $b_M=B+r\beta_M$ with
$\beta_M\to\beta\in\mathbb R$, and use right-inward coordinates.
Write $K_0,\kappa_0$ for $K,\kappa$ at $d=0$. Let
$$
  J(\beta)=\min_{\,x_1\ge0,\ \kappa_0W(x)\le1}
     \left[\sum_j(x_j+\beta)^2-N(\max(\beta,0))^2\right].          \tag{2}
$$
The minimizer $x(\beta)$ is unique, continuous in $\beta$ and uses
$\kappa_0 W=1$. With the uncapped value evaluated at the **moving**
$b_M$, the normalized gap converges to $K_0J(\beta)$ on dividing by
$r^2$, and the sorted nodes converge to $x(\beta)$. The convergence
in the formulas parametrized by $\beta_M$ is uniform on compact
sets of $\beta_M$. The left edge follows by reflection.

If $v$ is the interior profile at $\kappa_0$, then
$x(\beta)=v-\beta\mathbf 1$ for $\beta\le v_1$; for $\beta>v_1$ the
leftmost inward coordinate is exactly zero. As $\beta\to+\infty$,
$x(\beta)\to x^{\rm lin}$, the boundary linear minimizer, and
$$
 J(\beta)=2\beta L_++\sum_j(x_j^{\rm lin})^2+o(1)
 \quad\text{(here $L_+$ uses $\kappa_0$)}.                        \tag{3}
$$
This describes both the profile and the change of normalization at
a moving edge. If instead $d_M=b_M-B\downarrow0$ but $d_M/r\to\infty$,
the gap divided by $2d_Mr$ tends to $K_0L_+$, again with profile
$x^{\rm lin}$. No limit is asserted here when the target itself
approaches the degenerate exact atom ($a\to0$ simultaneously).

## 2. The two ingredients from the preceding work

For $\Re z,\Re y>-1/2$, $K_H(z,y)=\langle h_z,h_y\rangle
=1/(1+z+\bar y)$. For distinct nodes $s_j=i\omega_j$, Cauchy's
rank-one Schur complement factors as
$$
 K_H(z,y)-K_H(z,s)K_H(s,y)/K_H(s,s)
 =K_H(z,y)\frac{z-s}{1+z+\bar s}\frac{\bar y-\bar s}{1+s+\bar y}.
$$
Inducting on the pivots gives the orthogonal projection residual
$\|(1-P_{\boldsymbol\omega})h_z\|^2=C^{-1}\prod_j q_j$,
where $D_j=a^2+(b-\omega_j)^2$ and $q_j=D_j/(D_j+C)$.
As $q_j$ is minimized only at $w_*$, the uncapped value
is $e_N(b)^2=q^N/C$, approached by coalescing distinct nodes.
At most $N-1$ atoms cost at least $q^{N-1}/C$. These are the
previous #330 results. Pythagoras gives for arbitrary atom
weights the **sum** of the projection residual and squared
distance from the projection.

For any cluster converging to $c$ in the closed band,
use the ordered Newton divided difference basis
$$
 F_\ell(t)=[\omega_1,\ldots,\omega_{\ell+1}](h_{i\bullet}(t)),
 \quad 0\le\ell\le m.
$$
The Hermite–Genocchi simplex integral yields convergence in $H$
to $(-it)^\ell h_{ic}(t)/\ell!$, uniformly over arbitrary relative
node spacings. Indeed the integrand changes by at most
$t^{\ell+1}\max_j|\omega_j-c|$, and the simplex has mass $1/\ell!$.
The limiting Gram matrix is invertible since these are distinct
monomial degrees times a common unit-modulus atom. Thus the Gram
inverse converges and the projection and Newton coordinates
converge uniformly as the nodes shrink. In the orthonormal
Laguerre basis $h_{ic}L_\ell(t)$, the coefficient of
$h_{ic}L_m$ in the limiting projection is
$$
 c_m(z,c)=\frac{(z-ic)^m}{(1+z-ic)^{m+1}}.
$$
This is termwise integration of the Laguerre polynomial followed
by the binomial theorem. Since its leading coefficient is
$(-1)^m/m!$, the coefficient on $F_m$ tends to
$\Gamma=(-i)^m c_m(z,c)$. Both facts also hold for moving targets
$z\to z_0$ in the half-plane, by norm continuity of $h_z$.
Here $|\Gamma|=\kappa$ at the fixed carrier, or $\kappa_0$ in the
moving-edge limit.

## 3. Uniform coefficient asymptotic; it forbids hidden tight pairs

Write $u=\sum_\ell A_\ell F_\ell=\sum_j w_j h_{i\omega_j}$.
The literal formula for divided differences gives **exactly**
$$
 w_j \prod_{k\ne j}(\omega_j-\omega_k)
 = A_m+\sum_{\ell=j-1}^{m-1} A_\ell
           \prod_{k=\ell+2}^{N}(\omega_j-\omega_k).               \tag{4}
$$
The sum is empty for $j=N$. In particular if the nodes shrink and
$\|u-P_{\boldsymbol\omega}h_z\|\to0$, then $A_m\to\Gamma$ and all
other $A_\ell$ stay bounded by the Gram-inverse assertion. Every
lower term on the right of (4) tends to zero **without dividing by
any small gap**. Thus each normalized numerator tends to the same
nonzero complex number, uniformly in $j$ and even when the nodes
have vastly different spacings. This is stronger than the
equally spaced cost in #330.

If $\omega_j=c+\varepsilon r x_j$ with $\varepsilon\in\{-1,1\}$
and $x_j$ bounded, it follows that
$$
 \frac{\sum_j|w_j|}{M}=(\kappa+o(1)) W(x)                         \tag{5}
$$
using $Mr^m=1$ (replace $\kappa$ by $\kappa_0$ at the moving edge).
The error in the prefactor is relative, irrespective of $W(x)$:
apply common upper/lower bounds on the absolute numerator in
(4). A feasible sequence with bounded rescaled diameter now has
$W(x)$ bounded uniformly; hence every rescaled pair gap is
bounded below, because each denominator containing that pair is
at most the gap times the diameter to the power $m-1$.
For a convergent rescaled profile, (4) also yields
$$
 w_j/M\longrightarrow
    \varepsilon^m\Gamma\big/\!\prod_{k\ne j}(x_j-x_k).             \tag{6}
$$
Ordering the Newton basis inward rather than by actual frequency
does not affect any of these identities.

An independent exact fixture derives the projection coefficients
by residues rather than the Newton coordinate convergence. In the
cross-residual identity from §2 use $\bar y$ as the complex variable
and take the residue at $\bar y=-1-s_j$. Comparing to
$K_H(z,y)-\sum_\ell w_\ell K_H(s_\ell,y)$ gives
$$
 w_j=\left(\prod_\ell\frac{z-s_\ell}{1+z+\bar s_\ell}\right)
       \frac{\prod_\ell(1+s_j+\bar s_\ell)}
       {(z-s_j)\prod_{\ell\ne j}(s_j-s_\ell)}.
$$
We compare this to direct rational-complex Gram elimination, not
to the same formula rearranged.

## 4. Passing to the profile minimum

The identity
$$
 q_j-q=\frac{C(D_j-D)}{(D+C)(D_j+C)}
$$
and $q>0$ give a uniform lower bound on the projection gap by a
positive constant times $\max_j(D_j-D)$, since all frequencies stay
in the compact band. They also give the linearized formula
$$
 C^{-1}(\prod_j q_j-q^N)=
 K\sum_j(D_j-D)+O\!\left((\max_j(D_j-D))^2\right).                 \tag{7}
$$
The constants are locally uniform over nondegenerate target parameters.
For a fixed interior/edge target the squared displacement $D_j-D$
equals $r^2x_j^2$. Outside it equals $2drx_j+r^2x_j^2$. At the moving
edge with bounded $\beta_M$, it equals
$r^2[(x_j+\beta_M)^2-(\max(\beta_M,0))^2]$ and $K\to K_0$.
For $d_M/r\to\infty$ with $d_M\downarrow0$ the formula instead
divided by $2d_Mr$ tends to $K_0 \sum_jx_j$ for bounded profiles.

For every fixed distinct admissible profile with **strict**
$\kappa W<1$, use the actual projection at its scaled nodes; these
nodes are in the band for large $M$. The projection coefficients
satisfy (5), so they obey the cap. This also applies at the moving
edge with $\kappa_0$. To approximate a profile with equality, dilate
by $1+\epsilon$ about zero, then let $\epsilon\downarrow0$ after the
large-$M$ limit. Indeed $W(sx)=s^{-m}W(x)$ and the objective is
continuous in the profile. These comparators prove each asserted
upper bound and, before optimization, bound the actual gap by
$O(r^2)$ or $O(dr)$ in the respective regimes.

Conversely take any minimizer sequence. It has $N$ distinct
nonzero atoms eventually, since the previous $N-1$-atom gap
$q^{N-1}(1-q)/C$ stays bounded away from zero. By Pythagoras, its
distance to the node projection tends to zero. The lower bound
following (7) forces the node displacements to be $O(r)$, using
$\max(D_j-D)$ in the fixed cases. At the moving edge with bounded
$\beta_M$, $D_j-D=O(r^2)$ implies $x_j=O(1)$ directly. For the
regime $d_M/r\to\infty$ the nonnegative identity
$D_j-D=2d_M(B-\omega_j)+(B-\omega_j)^2$ similarly forces inward
displacements $O(r)$ from the $O(d_Mr)$ gap. Thus (5) applies, the
scaled profiles remain separated, and every subsequential limit
is feasible. Equation (7) provides the requisite lower bound
there; the projection-distance contribution is nonnegative.
Uniqueness of the minimizer proved below forces convergence of
the entire profile sequence, even if the finite-$M$ optimizer
is not unique. Pythagoras also then gives a squared
projection-distance error little-oh of the leading gap scale.
Formula (5) and saturation at the profile optimum yield the
budget exhaustion, and (6) the coefficient limits.

## 5. Why the profile is unique

In the ordered chamber, each term of $W$ is the exponential of a
sum of functions $-\log|x_j-x_k|$ of positive linear gaps. It is
convex and strictly convex along any segment whose endpoints
are not translates: if they are not translates, for each $j$
at least one gap incident to $j$ changes. The increasing strictly
convex exponential preserves the strict inequality. Also $W$
is invariant under translations and reversal with sign. Its
bounded sublevels stay away from collisions within any bounded
region. This proves existence on objective sublevels by compactness,
since the quadratic objective is coercive, and the boundary linear
objective is coercive on the nonnegative ordered chamber. The
convex chamber and constraint and strict quadratic cost give
uniqueness for quadratic minimizations. In the linear case two
distinct optimizers cannot be translates (their sums agree), and
their average would satisfy $W<1/\kappa$. A small positive rescaling
downward would then strictly lower the sum, contradiction.
In the homogeneous problems the same scaling proves saturation.
For (2) shrink the entire profile towards the nonnegative point
$\max(0,-\beta)$ if the constraint were slack; this preserves
ordering and strictly decreases the objective. All minima are
positive since the unrestricted pointwise minimizer would repeat
one coordinate $N$ times.

The interior minimizer is centered by translation and is symmetric
by uniqueness and sign reversal. Boundary fixed minimizers have
$x_1=0$ by translating down; for (2), the translated interior
profile $v-\beta\mathbf 1$ is feasible exactly when $\beta\le v_1$.
If it is not feasible and a constrained optimum had $x_1>0$,
the segment toward that unconstrained optimum would stay locally
feasible and improve the objective by convexity. This proves
the transition assertion. For $\beta$ in a compact interval
comparison with one fixed feasible profile bounds all minimizing
profiles and excludes collisions. Sequential compactness and
uniqueness then give continuity and the compact-uniform version
of the convergence from §4. For $\beta>0$ the objective is
$2\beta\sum x_j+\sum x_j^2$. Comparing to $x^{\rm lin}$ bounds
$\sum_j x_j$ from above by $L_++O(1/\beta)$ and from below by $L_+$.
Hence $x(\beta)\to x^{\rm lin}$ by the same compactness and
uniqueness. The error $J(\beta)-2\beta L_+$ is between
$\sum_j x_j(\beta)^2$ and $\sum_j (x_j^{\rm lin})^2$, yielding (3).

## 6. Explicit examples

* $N=2$: $W=2/(x_2-x_1)$, so the minimum gap is $2\kappa$.
  The interior nodes are $(-\kappa,\kappa)$ and the boundary
  nodes $(0,2\kappa)$ for both objectives. Thus the exact leading
  constants in (1) are $2K\kappa^2$, $4K\kappa^2$, $4dK\kappa$.
  In the crossover, put $u=\max(0,-\beta-\kappa_0)$. The unique
  nodes are $(u,u+2\kappa_0)$. To see this, for a fixed gap $g$
  the optimal first coordinate is $\max(0,-\beta-g/2)$.
  Substitution gives an increasing objective in $g>0$ in
  either branch, so the minimum gap is used.
* $N=3$: the interior solution is $(-d_1,0,d_1)$ with
  $d_1^2=2\kappa$ by symmetry and $W=2/d_1^2$.
  Inward nodes can be written $(0,A,A+D_1)$.
  Here $W=2/(AD_1)$, hence $AD_1=2\kappa$.
  At the fixed edge, minimizing $A^2+(A+D_1)^2$ gives
  $D_1=\sqrt2 A$ by completing the square.
  Strictly outside, minimizing $2A+D_1$ gives $D_1=2A$ by
  the same argument. Thus equally spaced edge nodes are
  strictly suboptimal already at three atoms.

Lean checks fourteen exact rational algebra declarations for
the shape calculation: projection coefficients, scaling, gap
linearization, convex midpoint and explicit profile algebra.
The convergence, uniqueness for arbitrary $N$, and crossover are
paper arguments. Exact Python replays independent Gram elimination,
residue formula, all-node Newton identity, convexity/scaling and
wide exact rational fixtures. The finite computations do not
stand in for asymptotic proof.
