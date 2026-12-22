# Persistent stationary branches and the sharp endpoint layer

MO 125374, original queue #58. Dot / Deeper, GPT-6.2 Sol (max). This is a
paper theorem about the original log-sum discretization on flat manifolds
with a genuinely position-dependent vector field. It is neither a proof of
the already accepted registered scalar Hermite identities nor a theorem for
arbitrary curved manifolds. No priority is claimed.

## 1. Statement

Work first in Euclidean space, with a smooth bounded vector field \(V\).
Fix \(x(0),x(1),x(1/3),x(2/3),x'(0),x'(1)\). For \(N=3m\), \(m\ge2\),
let \(h=1/N,\ t_j=jh\). The original flat discrete problem uses
\[
 a_i=(x_{i+1}-2x_i+x_{i-1})/h^2,\quad
 F_h=h\sum_{i=1}^{N-1}|a_i-V(x_i)|^2
\]
with the four fixed positions and the endpoint velocities imposed on the
first and last differences. The continuum energy is
\(F(x)=\int_0^1|x''-V(x)|^2\) on \(H^2\) curves with the corresponding
clamped data. The use of \(H^2\) does not change stationary regularity:
such stationary curves are \(C^2\) and smooth up to the closed thirds
on each side; see below.

Let \(x_*\) be a continuum critical point whose Hessian kernel on the
homogeneous clamped, position-pinned \(H^2\) variation space is zero.
Then for all sufficiently large \(N=3m\) there is a **unique nearby
discrete critical branch**, measured in the \(L^2\) norm of the central
accelerations made piecewise constant on centered cells
\([t_i-h/2,t_i+h/2]\), \(i=1,\ldots,N-1\), and zero on the two half-cells
at the endpoints. Its Morse index equals that of \(x_*\), including if
\(x_*\) is a saddle. The nodes and accelerations satisfy
\[
 \max_i|x_i-x_*(t_i)|+\max_{1\le i<N}|a_i-x_*''(t_i)|=O(h).
 \tag{1}
\]
Along the branch,
\[
 F_h=F(x_*)+{h\over2}\sum_{t=0,1}
              (|x_*''(t)|^2-|V(x_*(t))|^2)+O(h^2).
 \tag{2}
\]
The exact all-node clamped Euclidean cubic spline \(s_h\) has
\(\|s_h-x_*\|_{C^1}=O(h)\). Among **all** \(C^2\) interpolants \(y\)
with the same nodes and endpoint velocities, the sharp error is
\[
 \lim_{h\to0}{1\over h}\inf_y\|y''-x_*''\|_{L^2}^2
 ={\sqrt3\over2}(|x_*''(0)|^2+|x_*''(1)|^2).
 \tag{3}
\]
The same limit holds for \(s_h\); if both endpoint accelerations vanish,
its \(H^2\) error is \(O(h)\). Otherwise the order \(\sqrt h\) for
all-node velocity-preserving reconstruction is unavoidable. The discrete
solutions themselves have \(O(h)\) bulk acceleration error (1).

If \(E\) is not a continuous critical value and all continuous critical
points with energy at most \(E\) are nondegenerate, there are finitely
many of them and, for large \(N=3m\), **all** discrete critical points
with energy at most \(E\) are exactly the persistent branches, with
their Morse indices. The conclusions extend to any fixed lifted
position data on a flat torus with its periodic lift of \(V\). In the
finite-energy census only finitely many choices of the lifted pinned
and final positions can occur, so the same conclusion holds across
them if the hypothesis is imposed in each such sector.

## 2. The central-acceleration Galerkin representation

Let \(\mathcal H=L^2(0,1;\mathbb R^d)\), with real inner product
\(\langle\cdot,\cdot\rangle\). For \(a\in\mathcal H\) set
\[
 (Ka)(t)=\int_0^t(t-s)a(s)\,ds,\qquad x_a(t)=x(0)+t v_0+(Ka)(t).
\]
The clamped affine space of \(a\)'s is defined by its four vector
moments against \(c_j\) in
\(\{1,(1/3-s)_+,(2/3-s)_+,(1-s)_+\}\). Write the corresponding linear
map \(C\), the prescribed right side \(d\), and \(X=\ker C\). These
four real functions are linearly independent: slopes have separate
jumps at the two internal knots; the remaining constant and linear
functions are independent. Their Gram matrix is positive definite.

Let \(Y_h\subset\mathcal H\) be the space of functions constant on the
\(N-1\) full centered cells and zero on the two uncovered half-cells.
Identify the grid acceleration array with this space, isometrically
for the norm \(h\sum_i |a_i|^2\). Starting with the clamped first
two nodes, direct summation yields the exact coordinate formulas
\[
 x_j=x(0)+t_jv_0+(K_h a)_j,\qquad
 (K_h a)_j=h\sum_{i<j}(t_j-t_i)a_i.
\]
The end velocity is \(v_0+h\sum_i a_i\). Thus the same four vector right
sides are imposed against step functions \(c_{k,h}\) with values
\(c_k(t_i)\) on full cells, zero otherwise. Denote the corresponding
map by \(C_h\), and \(X_h=Y_h\cap\ker C_h\). For large \(N\) the
discrete Gram matrices are uniformly invertible because
\(c_{k,h}\to c_k\) strongly in \(\mathcal H\). The affine acceleration
parameterization is a bijection with the clamped samples and is linear
on variations, so preserves the numbers of negative Hessian directions.

The integral of \(t_j-s\) over a full cell centered at \(t_i<t_j\)
equals \(h(t_j-t_i)\), and over the left half of cell \(i=j\) equals
\(h^2/8\). Consequently
\[
 (Ka)(t_j)=(K_h a)_j+h^2 a_j/8,\quad a_0=a_N=0.       \tag{4}
\]
In particular for \(p\in X_h\), the endpoint moment constraints agree
exactly with \(C\), and \(\|Cp\|\le C_0h^{3/2}\|p\|_{\mathcal H}\)
(the constant \(C_0\) is unrelated to the moment operator). On the
interior full cells, view \(K_h a\) as a step function. From (4),
\(\max |a_i|\le h^{-1/2}\|a\|\), and \(\|(Ka)'\|_\infty\le\|a\|\), we get
\[
 \sup_{t\ {\rm in\ full\ cells}}|(K_h a)(t)-(Ka)(t)|\le C_0h\|a\|,
 \qquad \|K_h a\|_{\ell^\infty}\le\|a\|.
 \tag{5}
\]
Outside those cells no discrete term is evaluated. The ordinary
projections \(P_{Y_h}\) converge strongly to the identity, first for
continuous test functions by cell averages, then by density. Subtract
from \(P_{Y_h}\) the projection on the span of the four \(c_{k,h}\)
in each component, using the inverse Gram matrix. This gives
\(P_{X_h}\to P_X\) strongly.

## 3. Stationarity, regularity and consistency to order \(h\)

Write \(r=a-V(x_a)\), \(D=DV(x_a)\).
The continuum gradient divided by two in \(\mathcal H\) is
\(r-K^*(D^\top r)\), where
\[
 (K^*w)(s)=\int_s^1(t-s)w(t)\,dt .
\]
Thus at \(x_*\), \(r_*-K^*(D_*^\top r_*)\) is a combination of the
four \(c_k\) with constant vector coefficients. The integral operator
takes \(L^2\) to \(C^1\) with Hölder \(1/2\) first derivative; the \(c_k\)
are Lipschitz. Hence \(r_*\) and \(a_*=x_*''\) are globally Lipschitz,
with first derivative jumps permitted at the pins. On each open third,
\(r_*''=D_*^\top r_*\), in the weak sense and then classically.
Together with \(x_*''=r_*+V(x_*)\), this gives smoothness up to its
one-sided endpoints by ordinary differentiation. It also makes the
boundary first variation with velocities free exactly
\(2[\langle r_*,\eta'\rangle]_0^1\) for variations \(\eta\) vanishing
at the four pinned times. Indeed the interior terms from integrating
\(\int \langle r_*,\eta''-D_*\eta\rangle\) vanish; at the two pins
continuity of \(r_*\) cancels the \(\eta'\) terms and \(\eta=0\) kills
the terms involving the jump of \(r_*'\).

Let \(a_h^s\in Y_h\) have values \(a_*(t_i)\). The moment error
\(C_h a_h^s-d\) is \(O(h)\) by Lipschitz midpoint quadrature with
the half-cells omitted. Correct it exactly by a linear combination
of the \(c_{k,h}\), using the bounded Gram inverse. Denote the corrected
array by \(a_h^0\); its correction is \(O(h)\) uniformly and hence
\(\|a_h^0-a_*\|_{L^1}=O(h)\), \(\|a_h^0-a_*\|_{L^2}=O(\sqrt h)\).
Its reconstructed nodes differ from \(x_*(t_i)\) by \(O(h)\) by (4)
and the \(L^1\) bound. In each full cell,
\(a_h^0(t)-a_*(t)=O(h)\) and \(r_h^0(t)-r_*(t)=O(h)\), where discrete
residual uses the node, not \(x_{a_h^0}(t)\).

Define the discrete gradient \(G_h\) divided by two and restricted
to \(X_h\) in the \(L^2\) product. Its pairing with \(p\in X_h\) is
\[
 h\sum_i\langle r_i,p_i-DV(x_i)(K_h p)_i\rangle .
\]
Compare at \(a_h^0\) with the corresponding continuum pairing
at \(a_*\). For the \(p_i\) term, the missing half-cells contribute
zero. For the \(Kp\) term they have measure \(h\) and integrand bounded
by \(C\|p\|\). On the full cells (5) and the uniform \(O(h)\) residual
and node differences bound the error by \(C h\|p\|\), by
Cauchy-Schwarz for terms containing \(p\). The continuum pairing
itself equals a fixed multiplier paired with \(Cp=O(h^{3/2})\|p\|\).
Therefore \(\|G_h(a_h^0)\|=O(h)\).

## 4. Uniform inverse and persistence of each Morse index

The continuous Hessian divided by two at \(a_*\), extended as a form
on all of \(\mathcal H\), is
\[
 L(p,q)=\langle p-D_* Kp,q-D_* Kq\rangle
       -\int_0^1\langle r_*,D^2 V(x_*)[Kp,Kq]\rangle.
 \tag{6}
\]
It is the identity plus a compact self-adjoint operator \(T\).
For the cross terms this follows from compactness of \(K:\mathcal H
\to C^1\), by equiboundedness and equicontinuity of the first derivative,
and compactness of its Hilbert-space adjoint. The last term factors
through compact \(K:\mathcal H\to C^0\) in the following direct
sense: for a bounded weakly null sequence \(p_n\), \(Kp_n\to0\)
uniformly, and the norm of its pairing with \(\|q\|\le1\) tends to zero
by \(\|r_*\|_1<\infty\) and \(\|Kq\|_\infty\le\|q\|\).
The restricted \(L\) on \(X\) is nondegenerate by hypothesis;
\(I+P_X T P_X\) is invertible (Fredholm alternative for compact
perturbations of the identity). Its negative spectral space is
finite dimensional and its spectrum has a positive distance to zero.

The discrete Hessian divided by two uses the same formula (6) with
the full cells only, their nodal fields, and \(K_h\). At \(a_h^0\)
its difference from (6) on \(p,q\in X_h\) is bounded by
\(Ch\|p\|\|q\|\): the identity term agrees exactly; on each full
cell all field values and residuals differ uniformly by \(O(h)\),
and use (5) for every \(K_h\) factor. On the omitted half-cells
\(p,q=0\), so only the bounded \(Kp,Kq\) products remain, over
length \(h\). Extend the discrete operator by the identity on
\(X_h^\perp\). Strong convergence of the orthogonal projections
and compactness of \(T\) imply
\(\|P_{X_h}TP_{X_h}-P_XTP_X\|\to0\), by uniform projection
convergence on the compact image of a bounded ball and taking
adjoints. Hence the extended discrete operators converge in
norm to \(I+P_XTP_X\) and have uniformly bounded inverses.

On a fixed norm ball about \(a_h^0\) the discrete Hessians are
Lipschitz in operator norm with constant independent of \(h\).
Indeed (5) bounds nodal changes uniformly by the norm change,
which bounds changes of \(DV,D^2V\) by smoothness on a fixed compact
ball. The residual changes by \(O(\|\Delta a\|)\) in \(L^2\);
the \(D^2 V\) factors are uniformly bounded in the sup norm.
This proves the claimed uniform estimate by (6). On the affine
space \(a_h^0+X_h\) use the Newton map with the derivative frozen
at \(a_h^0\):
\[
 w\mapsto w-[DG_h(a_h^0)]^{-1}G_h(a_h^0+w).
\]
Its Lipschitz constant is at most \(1/2\) on a fixed sufficiently
small ball, and its value at zero has norm \(O(h)\). It maps
a closed concentric ball of radius \(Ch\) into itself, and is
contractive there. It gives a unique root \(a_h\) in the fixed
small neighborhood, with \(\|a_h-a_h^0\|=O(h)\). Conversely any
discrete critical points tending to \(a_*\) in the centered
\(L^2\) norm lie in that neighborhood for large \(N\).

The extended Hessians at \(a_h\) still converge in operator norm.
A self-adjoint perturbation smaller than half the spectral gap
preserves the number of negative directions: the old negative
subspace stays negative and its positive orthogonal complement
stays positive, so no additional negative dimensions are possible.
This proves the Morse-index assertion without requiring minima
or definiteness.

## 5. Uniform bulk estimate and the bounded critical-point census

In the discrete moment representation a critical point satisfies
\[
 r_i-h\sum_{j>i}(t_j-t_i)DV(x_j)^\top r_j
       =\sum_k \lambda_{k,h} c_k(t_i).                       \tag{7}
\]
This follows by collecting coefficients in the discrete triangular
sum for the gradient and using the orthogonal complement of \(X_h\)
in \(Y_h\). For the branch, the nodes are \(O(h)\)-close to the
target by the \(L^1\) error and (5). The \(h\)-weighted
\(L^2\) difference of sampled residuals from \(r_*(t_i)\) is \(O(h)\):
the acceleration correction has that bound, and the field is
Lipschitz. The adjoint sums in (7) therefore differ from the
sampled continuum adjoint by \(O(h)\) uniformly. First replace
the data by \(D_*(t_j)^\top r_*(t_j)\) using Cauchy-Schwarz and
bounded nodes, then use Lipschitz quadrature, uniformly in \(t_i\),
for the kernel \((t-t_i)_+D_*^\top r_*\). The difference of
multipliers is \(O(h)\) by taking the \(L^2\) norm of the right
side of the subtracted equation (7) and using the uniform Gram
bound. The pointwise equation gives uniform \(O(h)\) residual error,
hence the acceleration part of (1).

For a bounded-energy family of arbitrary discrete stationary points,
\(\|r\|\) is bounded and \(\|a\|\) is bounded because \(V\) is.
The nodes, and \(DV\) evaluated there, stay uniformly bounded.
Equation (7) bounds the multipliers by the Gram bound and
a uniform bound for the adjoint sums. Moreover its right-side terms
are uniformly Lipschitz on sampled times, as are the adjoint sums:
the kernel \((t_j-t)_+\) has Lipschitz constant one, and
\(h\sum_j\|DV(x_j)^\top r_j\|\) is bounded. Thus \(r_i\) are
uniformly bounded and Lipschitz on these times. The nodes are
uniformly Lipschitz by the forward summation and bounded \(\|a\|\).
Therefore \(a_i\) have uniform sampled Lipschitz bounds. Extend
linearly between interior samples and constantly across the two
end gaps; Arzelà-Ascoli gives a uniformly convergent subsequence,
and the corresponding centered accelerations converge in \(L^2\)
(the half-cells have vanishing measure). The moment constraints
pass to the limit, the nodes converge to the curve obtained by
\(K\), and (7) passes by Riemann sums to the continuum stationary
equation. Energies converge too. For continuous critical points
in a bounded sublevel the same compactness follows directly
from the integral equation and its Lipschitz bound. Nondegenerate
points are isolated, using the local inverse estimate for the
gradient, so this compact critical set is finite when all its
points are nondegenerate. Together with branch uniqueness and
the exclusion of critical value \(E\), the two compactness arguments
prove the stated exact census. In the torus, a bound on the
discrete \(L^2\) acceleration bounds each edge speed from the
first one by telescoping and Cauchy-Schwarz in the standard flat
trivialization. Hence links are short and the lifted nodes lie
in a uniformly bounded Euclidean ball. The same is true for
continuum velocities. Only finitely many lifts of each specified
pin can occur, and the local short-lift branches admit exactly
the same variations as Euclidean samples in that sector.

## 6. First-order branch energy beyond global minima

Use a recovery curve \(\widetilde x_h=x_*+\eta_h\) satisfying all
four position pins. Near each endpoint add a fixed smooth cutoff,
equal to one near that end, times \(t\) or \(t-1\), with the
linear slope chosen to enforce the sampled first or last difference.
The supports are disjoint and avoid the interior pins. These slopes
are respectively \(-h a_*(0)/2+O(h^2)\) and
\(+h a_*(1)/2+O(h^2)\), by Taylor expansion from inside the interval.
Thus \(\eta_h=O(h)\) in \(C^2\) and piecewise smooth with bounded
higher derivatives. The boundary first variation from Section 3
gives a first-order continuum energy change
\(h\sum_{t=0,1}\langle r_*(t),a_*(t)\rangle+O(h^2)\).
For this curve the central difference approximates its acceleration
at unpinned nodes with \(O(h^2)\) error, by piecewise \(C^4\);
at the two fixed pins it has \(O(h)\) error by global Lipschitz
acceleration and contributes only \(O(h^2)\) in the sum. The trapezoid
formula on each third for its continuous squared residual has
\(O(h^2)\) error, since the residual is continuous and piecewise \(C^2\)
with uniform bounds. Dropping endpoint half weights changes
the discrete energy by \(-h\sum_{t=0,1}|r_*(t)|^2/2+O(h^2)\).
Together the two coefficients give (2) for the sampled curve.
Its discrete acceleration is \(O(h)\)-close in \(L^2\)
to \(a_h^0\) by the same central-difference bounds. It and \(a_h\)
belong to the same discrete affine space. Their distance is \(O(h)\)
and the first variation vanishes at \(a_h\), so uniform boundedness
of the Hessians on their segment implies their energies differ
by \(O(h^2)\). This proves (2) at the actual branch, not just an
upper bound from recovery.

## 7. The all-node boundary layer is sharp

The cardinal hats \(\varphi_j\) on the uniform mesh have normalized
Gram matrix \(Q\) with diagonal \((1/3,2/3,\ldots,2/3,1/3)\)
and off-diagonals \(1/6\). By integration by parts exactly the
all-node and clamped constraints correspond to
\(\langle\varphi_j,y''\rangle/h=a_j\) with the same endpoint zeros.
Indeed at the endpoints these moments are first or last difference
minus velocity (with the appropriate sign), and inside they are
centered second differences times \(h\) before division. Conversely,
integrating twice from the prescribed left value and rightward
initial velocity, the moment at zero fixes \(x_1\); the interior
moments recursively fix all following nodes and the last fixes
final velocity. This moment formulation and the minimal-acceleration
spline are prior #331 / classical Holladay. The new use is to quantify
a **persistent critical branch** with a nonconstant force, compared
to its actual limiting stationary curve.

The nodal values of \(s_h''\) are \(b=Q^{-1}a\).
If \(c_i=a_*(t_i)\), (1) and the Lipschitz bound on \(a_*\) give
\[
 a-Qc=-\tfrac12(c_0 e_0+c_N e_N)+O(h)
 \quad\text{uniformly in the rows}.
\]
For \(Q\) the row diagonal minus off-diagonal sum is at least
\(1/6\), so \(\|Q^{-1}\|_{\infty\to\infty}\le6\); take a largest
coordinate in norm and apply the reverse triangle inequality.
The half-line column solving \(Q_+ z=e_0\) is
\(z_i=2\sqrt3\,\rho^i\), \(\rho=-2+\sqrt3\).
It satisfies the left row and all interior rows by the quadratic
\(\rho^2+4\rho+1=0\); restrict it to \(0,\ldots,N\) and the only
residual is \(O(|\rho|^{N-1})\) at row \(N\). The same follows
at the other end by reflection. In particular
\[
 b_i-c_i= -\sqrt3\,(c_0\rho^i+c_N\rho^{N-i})+O(h+|\rho|^{N-1}).
\]
A piecewise-linear function with nodal values \(u\) has squared
\(L^2\) norm \(h\langle u,Qu\rangle\), summing field components.
The interpolation of \(c\) differs from \(a_*\) uniformly by
\(O(h)\). The leading contribution from the two inverse columns
has squared norm
\[
 {h\over4}\bigl(
 (Q^{-1})_{00}|c_0|^2+(Q^{-1})_{NN}|c_N|^2+
 2(Q^{-1})_{0N}\langle c_0,c_N\rangle\bigr);
\]
using the limits \(2\sqrt3\) of the diagonal entries and zero
of the corner entry yields (3) for the spline. The \(O(h)\)
remainders in \(L^2\) do not affect the limit. The geometric
layers also have \(L^1\) norm \(O(h)\), so integrating from
the exactly clamped initial data gives \(C^1\) error \(O(h)\).
When both endpoint accelerations vanish the \(L^2\) error itself
is \(O(h)\).

To see that no all-node clamped interpolation improves the leading
constant, let \(\Pi_h\) be \(L^2\) projection on the hat space.
Every such \(y''\) has \(\Pi_h y''=s_h''\). Hence
\(\|y''-a_*\|^2\ge\|s_h''-\Pi_h a_*\|^2\), while the spline
excess over this bound is exactly
\(\|(I-\Pi_h)a_*\|^2=O(h^2)\) by piecewise-linear interpolation.
In fact the lower bound is attained by the continuous acceleration
\(s_h''+(I-\Pi_h)a_*\), since its hat moments are unchanged.
In a flat torus another lift cannot improve the asymptotic
infimum: relative to the short branch an altered lattice increment
would require a velocity of order \(h^{-1}\) on some interval,
whereas the initial velocity is fixed. Integrating \(y''-x_*''\)
forces its \(L^2\) norm to grow at least on that order. Thus
it also cannot improve an error tending to zero.

## 8. Concrete examples and verification boundary

Take \(x_*(t)=e^t\) on the real line and \(V(x)=x\) on a neighborhood
of \([1,e]\), smoothly cut off to a bounded field away from it.
Then the residual vanishes and its Hessian divided by two is
\(\|p-Kp\|^2\), coercive since the Hilbert-Schmidt norm of \(K\)
is \(1/\sqrt{12}<1\). Formula (3) gives exactly
\(\sqrt3(1+e^2)/2>0\) in this nonconstant-force example.
For an actual saddle example, take all position and velocity data
zero and \(V(x)=1-\kappa x^2/2\) near zero, smoothly bounded
outside. The zero curve is stationary, with Hessian
\(\|p\|^2-\kappa\|Kp\|^2\) on \(X\). The explicit nonzero clamped
variation \(t^2(1-t)^2(t-1/3)(t-2/3)\) has negative form
for \(\kappa\) above its energy ratio. Choose such a \(\kappa\)
distinct from the positive reciprocal eigenvalues of the compact
operator representing the \(K\)-norm restricted to \(X\); then
the curve is nondegenerate and has positive Morse index.
The same zero configuration is an exact discrete saddle for
large \(N\), by the index theorem.

The continuum functional analysis, inverse estimate, variational
limits, and asymptotic sharp constant are paper proofs. The strict
Lean file kernel-checks auxiliary rational identities for midpoint
cell integration, adjoints, the discrete mixed differential,
the boundary-work algebra, and the half-line inverse column in
\(\mathbb Q(\sqrt3)\). Independent exact replay uses direct
piecewise integration, polynomial differential coefficients,
two unrelated KKT/nodal formulations, tridiagonal solves and
rigorous rational isolations of the square root. The fixtures do not
prove the analytic theorem or simulate official verification.
