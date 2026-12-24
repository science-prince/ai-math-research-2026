# Exact flat nodal-spline gap for MO 125374

**Scope:** original MathOverflow #125374 (local queue #58), flat Euclidean or a fixed lift of a flat torus, zero field. This supplement proves the exact optimal all-node interpolation gap and a sharp convergence criterion in that setting. It is not a new proof of the registered scalar-Hermite target, not a resolution for general curved manifolds or varying fields, and not a claim of priority. The accompanying Lean file checks rational algebra and finite identities, not this whole analytic proof. The original question was read; neither the live Left to Solve status nor a GitHub PR was rechecked.

## 1. Constraints and optimal value

Take T=1, h=1/N, t_i=ih. Fix lifted nodes x_0,...,x_N in R^d and prescribe the endpoint velocities exactly as in the question:
v_0=(x_1-x_0)/h and v_N=(x_N-x_{N-1})/h.
The competitor y is C^2, satisfies y(t_i)=x_i for **every** i, and has y'(0)=v_0 and y'(1)=v_N. In a flat torus take the lift obtained by recursively adding the short successive increments; fixed-lift competitors are those whose lift starting at x_0 visits precisely these x_i. For criticality, also fix the endpoint positions and the nodes at t_m=1/3 and t_{2m}=2/3, for N=3m>=6. The velocity constraints then fix x_1 and x_{N-1} in the lifted sector.

For 1<=i<N put A_i=(x_{i+1}-2x_i+x_{i-1})/h^2. Define the vector a=(0,A_1,...,A_{N-1},0) and F_N=h sum_{i=1}^{N-1}|A_i|^2. The auxiliary endpoint zeros are hat moments, not prescribed endpoint accelerations. Let phi_i be the continuous cardinal hat functions on the grid, and define the (N+1)-by-(N+1) symmetric matrix Q by Q_ij=h^{-1} integral phi_i phi_j. Its diagonal is (1/3,2/3,...,2/3,1/3); first off-diagonals are 1/6; other entries are zero. Matrices act on all d coordinates independently and brackets denote the Euclidean sum of dot products.

For g=y'', integrating against the piecewise-affine hats gives
integral phi_i g = h A_i at interior i;
integral phi_0 g = (x_1-x_0)/h-v_0=0;
integral phi_N g = v_N-(x_N-x_{N-1})/h=0.
Conversely, integrating a continuous g with these moments twice from x_0 and v_0 gives an admissible y: the first moment fixes the next node, the interior moments recursively fix the remaining nodes by second differences, and the last moment fixes v_N.

The unique piecewise-affine g_* with these moments has nodal values b=Q^{-1}a (positivity of Q also follows from the Gram form). It is continuous, so its integral twice is a C^2, piecewise-cubic clamped spline. Every other g satisfying the moments has g-g_* orthogonal to all hats, so by Pythagoras its energy is the energy of g_* plus integral |g-g_*|^2. This proves the exact minimum
E_*=h <a,Q^{-1}a>, attained uniquely, and the gap D_N=E_*-F_N=h <a,(Q^{-1}-I)a>. This basic minimal-bending spline argument is classical; see Holladay below.

## 2. Two-sided gap bounds and exact convergence criterion

For any vector u on all N+1 nodes,
<u,Q u>=sum_i (|u_i|^2 + <u_i,u_{i+1}> + |u_{i+1}|^2)/3.
By 2|<p,q>|<=|p|^2+|q|^2 each summand is at least (|p|^2+|q|^2)/6, so Q>=I/6. With S=I-Q we have the exact identity
<u,S u>=(1/6)sum_i |u_{i+1}-u_i|^2+(1/2)(|u_0|^2+|u_N|^2),
so Q<=I. Comparing eigenvalues, S <= Q^{-1}-I <= 6S. Since a_0=a_N=0, this yields

    (h/6) sum_{i=0}^{N-1}|a_{i+1}-a_i|^2 <= D_N
       <= h sum_{i=0}^{N-1}|a_{i+1}-a_i|^2.                     (1)

Every admissible fixed-lift y has energy >= E_* >= F_N. Thus the optimal absolute mismatch is D_N. For arbitrary nodes in a sequence, fixed-lift interpolants with mismatch tending to zero exist if and only if h times the full squared-difference sum in (1) tends to zero.

For constrained critical nodes, varying x_j for 2<=j<=N-2, j not m or 2m, gives A_{j-1}-2A_j+A_{j+1}=0, because the only varying terms in F_N have weights 1,-2,1. Thus A is affine on the integer blocks [1,m], [m,2m], [2m,N-1]. For a block of L steps and endpoint vectors p,q, summing the quadratic of its samples gives

    sum_{j=0}^L |(1-j/L)p+(j/L)q|^2
       >= (L+1)(L+2)/(6L) (|p|^2+|q|^2),

using sum j, sum j^2 and 2<p,q> >= -|p|^2-|q|^2. All three L are >=N/6. Hence sup|A|<=6 sqrt(F_N), and the interior first differences A_{i+1}-A_i are bounded by 72 h sqrt(F_N). Equation (1) gives D_N <= h(|A_1|^2+|A_{N-1}|^2)+O(h^2 F_N). Conversely, it gives D_N >= (h/6)(|A_1|^2+|A_{N-1}|^2), and telescoping from a_0 gives sum_i |a_i|^2 <= N^2 sum_i |a_{i+1}-a_i|^2, so D_N >= h^2 F_N/6.

**Exact critical-data criterion for fixed lifts:** D_N -> 0 if and only if the following two nonnegative quantities both tend to zero:
h(|A_1|^2+|A_{N-1}|^2) and h^2 F_N.
In particular F_N=o(N) is sufficient (as previously shown in BOUNDED.md), but not necessary for individual configurations.

## 3. Leading coefficient of the endpoint contribution

The exact algebraic identity Q^{-1}-I=S+S Q^{-1} S follows because S=I-Q commutes with Q. Let L=e_1-e_0, R=e_{N-1}-e_N. For a critical profile,

    Sa = (1/6)(L A_1 + R A_{N-1}) + epsilon,

where epsilon is supported at indices 1,m,2m,N-1 and has Euclidean norm O(h sqrt(F_N)): at an interior index the residual is minus one sixth of the second difference, with the auxiliary endpoint terms taken out. Also
<a,S a>=(|A_1|^2+|A_{N-1}|^2)/6+O(h F_N).
We have ||Q^{-1}||<=6 and ||S||<=5/6. The Neumann expansion and bandwidth one give
|(Q^{-1})_ij| <= 6(5/6)^|i-j|, since (S^k)_ij=0 for k<|i-j|.
Thus <L,Q^{-1}R>=O((5/6)^{N-2}).

On the left half-line with diagonal 1/3 at index 0 and 2/3 elsewhere, solve Q_+ z=L using the decaying root r=-2+sqrt(3) of r^2+4r+1=0. An explicit solution is
z_0=6-6sqrt(3), z_1=12sqrt(3)-18, z_i=z_1 r^{i-1} for i>=1.
The first two rows are 2z_0+z_1=-6 and z_0+4z_1+z_2=6; the remaining interior rows vanish. Restricting to 0,...,N introduces a residual only at index N of size O(|r|^{N-1}). Its effect on <L,Q^{-1}L> is O(|r|^{N-1}) by the uniform inverse norm. The limit is z_1-z_0=18sqrt(3)-24. Reflection gives the same right diagonal coefficient. Combining the terms, using |A_1|+|A_{N-1}|=O(sqrt(F_N)), yields

    D_N = ((sqrt(3)-1)/2) h (|A_1|^2+|A_{N-1}|^2) + O(h^2 F_N).  (2)

The error is uniform over all critical profiles for N=3m; the leading coefficient is a statement about endpoint-dominated sequences, not an assertion of a relative asymptotic when the leading term vanishes.

## 4. Actual high-winding constrained critical configurations

Work on the unit circle R/Z and prescribe all four constrained positions (times 0, 1/3, 2/3, 1) to be 0 modulo 1, and both endpoint velocities to be 0. Take a real ideal A^0 on the three blocks with levels (0,K,-K,0) at indices (1,m,2m,N-1), K>0. It is antisymmetric under i->N-i so sum_i A^0_i=0. Starting at x_0=0 and u_0=0, set u_i=u_{i-1}+h A^0_i and x_{i+1}=x_i+h u_i. Then x_1=0, u_{N-1}=0, x_N=x_{N-1}. The piecewise-affine critical equations hold, so x uniquely minimizes F_N in R^{N+1} on its affine constraint set: a homogeneous variation of zero second difference is affine and vanishes if its first two coordinates vanish, giving a positive definite energy Hessian on free variations.

Round x_m,x_{2m},x_N to nearest integers, tie convention immaterial. Clamp the endpoint pair x_N,x_{N-1} to the same rounded x_N. Use the unique minimizer on the new affine set. By the linear critical equations and uniqueness the new solution equals the ideal plus a correction w equal to the unique minimizer with constraints equal to the bounded rounding errors (and w_0=w_1=0). That correction has uniformly bounded discrete energy. Indeed choose fixed mutually disjoint smooth time bumps at the two internal knots and a fixed cutoff that is zero before a small neighborhood of 1 and one near 1; all three functions vanish near 0, and the two bumps vanish near 1. Multiply by the three rounding errors (bounded by 1/2) and sample the resulting smooth function. For large N it meets every discrete constraint, and its central second differences are uniformly bounded by the uniform second-derivative bound. The correction minimizer has no higher energy, so its acceleration is O(1) and its interior differences O(h) by the critical-profile estimates.

The normalized ideal profile A^0/K converges uniformly, on the grid, to the continuous piecewise-linear profile with levels (0,1,-1,0) at times (0,1/3,2/3,1), with error O(h). The squared profile's integral is 1/3, and the profile's integral against 1-t is 1/9. By the exact acceleration-to-position telescoping and Riemann sums,
F_N=K^2/3+O(hK^2+K+1), and the final winding is K/9+O(hK+1).

For K=O(N) the optimal fixed-lift gap has the explicit expansion

    D_N = 3 h^2 K^2 + O(h + h^3 K^2 + h^2 K).                 (3)

Indeed the ideal inner squared-difference sum is 2 K^2/(m-1)+4 K^2/m. Adding the correction changes that sum by O(hK+h) and inserts O(1) squared endpoint terms. Meanwhile Sa has norm O(1+hK), so the additional term h<Sa,Q^{-1}Sa> is O(h). This proves (3).

If K=N^alpha, 1/2<alpha<1, then F_N~N^{2alpha}/3 grows strictly faster than N yet the gap is asymptotic to 3 N^{2alpha-2}, tending to zero. If K=cN for 0<c<=1/8, then F_N~c^2 N^2/3 and D_N->3c^2>0. In both cases all increments remain short: max|x_{i+1}-x_i|<=h(K+C)<1/4 for sufficiently large N. The projected grid is a strict local minimum on the circle because the short-lift branch remains fixed under small admissible perturbations (the constrained lifts, including their winding numbers, are locally constant), and the lifted quadratic minimum is strict. These are therefore exact discrete critical configurations with **the same fixed circle constraints for every N**, not arbitrary test signals.

## 5. When another lift could be used

The main theorem (1)–(3) concerns the stipulated fixed lift. The two explicit examples additionally rule out improvement from other lifts for large N, for the following direct reason. For any interpolant lift with a different value at one or more sampled times, some increment differs from the stipulated increment by a nonzero lattice vector. On the unit circle that increment has absolute value at least 1-max|x_{i+1}-x_i|. It forces sup|y'|>=N times that value from the interval mean. But sup|y'|<=|v_0|+sqrt(E), by integrating the acceleration, so in these examples other-lift energy E>=9 N^2/16 for large N. The exhibited E_*=F_N+D_N is strictly lower, and every other-lift energy is therefore also farther from F_N.

More generally, on any fixed flat torus with positive shortest lattice length ell, for fixed v_0 and F_N=o(N^2), the stipulated increments have size <=h(|v_0|+sqrt(F_N))=o(1) by telescoping. Other-lift energy is at least (N(ell-o(1))-|v_0|)^2, whereas E_*<=6F_N=o(N^2). Thus the fixed-lift criterion is also necessary and sufficient for the original interpolation-lift choice within this subquadratic zero-field regime. No general claim is made for unrestricted lifts at arbitrary energies.

For a constant vector field w in the same flat setting, a small addendum: both continuous and discrete acceleration cross terms telescope to -2<w,v_N-v_0>. Their constant terms differ by h|w|^2. Thus the exact gap gains h|w|^2 and the minimizing spline does not change. This does not handle spatially varying V.

## Prior work and scope

- Original: [MathOverflow 125374, Approximating solutions to minima of the discrete Lagrangian](https://mathoverflow.net/questions/125374/approximating-solutions-to-minima-of-the-discrete-lagrangian). The question is broader, and a comment already suggests splines in flat space.
- Spline variational background: [John C. Holladay, A smoothest curve approximation (1957)](https://doi.org/10.1090/S0025-5718-1957-0093894-6). No claimed novelty for minimum-bending spline interpolation or the tridiagonal Gram matrix.
- Saved prior results for this queue item: CIRCLE.md already disproves the unrestricted original claim using high windings; BOUNDED.md gives sufficient bounded energy on smooth manifolds, sufficient F_N=o(N) in the flat case, and a counterexample at F_N=O(N); SELECTION.md addresses critical limits and first-order selection for *global discrete minima*. What this supplement adds is the exact optimal energy for interpolating *every prescribed node*, an iff criterion for *individual* flat critical configurations, the endpoint leading coefficient, and explicit critical families beyond the uniform sufficient scale. It does not recast the earlier counterexample as a new result.
- The saved official-scope record says the registered statement concerns scalar Hermite polynomial identities, not the original manifold question. No submission or official acceptance is inferred.
