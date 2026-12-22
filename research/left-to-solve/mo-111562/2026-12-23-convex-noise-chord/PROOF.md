# A sharp bounded-noise Cramér–Rao comparison by longest chords

**Scope.** Paper theorem for the deterministic inverse-versus-Fisher question in the original MO111562, with a separate Lean rational/discrete core. This is not an LTS submission, a claim about its canonical Lean endpoint, or a priority claim. The supremum below is of a Cramér–Rao **lower bound on variance**, not of the variance of an efficient estimator and not of statistical minimax risk.

## Result

Let n,m ≥ 1, J : R^n → R^m be injective and linear, and let K ⊂ R^m be a compact convex body with nonempty interior, not necessarily symmetric. Observe Y = Jθ + W, where θ ranges over all R^n. Fix a contrast c ∈ R^n, and write C = (K−K)/2 and g for its gauge, a norm on R^m. Set
```
r(c) = max{ |c·h| : g(Jh) ≤ 1 }.
```
Then r(c) is exactly the minimax deterministic worst absolute error for the contrast over all θ and errors W ∈ K. Let A(K) consist of noise densities p=φ², where φ ≥ 0 is in H^1_0(int K), extended by zero to all R^m, and ∥φ∥₂=1. Define the matrices
```
I(p) = 4 ∫ (∇φ)(∇φ)^T,     H(p) = J^T I(p) J.
```
They are positive definite under the hypotheses. The sharp identity is
```
sup_{p ∈ A(K)} c^T H(p)^(-1) c = r(c)^2 / π^2.              (★)
```
The same supremum holds if φ must be nonnegative C_c^∞(int K), or if φ must be positive almost everywhere in int K while staying in H^1_0(int K). If K is centrally symmetric about zero, one can further require even p, in particular mean-zero noise (the smooth compact-support and full-support restrictions are alternatives). For n₀ independent observations with the same J and p, the deterministic minimax radius is unchanged and the right side of (★) is divided by n₀.

For c≠0 the supremum in the H^1_0 class is achieved **iff** there exists h maximizing |c·h|/g(Jh) for which the longest chords parallel to Jh are based on a positive (m−1)-dimensional measure set of transverse positions. For smooth square roots with compact support strictly inside int K, it is not achieved for c≠0. For strict convexity and m≥2 it is not achieved even in the H^1_0 class.

### 1. Exact deterministic radius

For each compatible y, the fiber F(y)={θ : y−Jθ ∈ K} is compact (it is a closed bounded set because J has a positive minimum singular value). The midpoint of the smallest and largest c·θ on F(y) has worst absolute error half the contrast diameter of this fiber. No estimator can do better at that y: the two endpoints of the range require errors whose maximum is at least half the range. Values of the estimator off the compatible data set are immaterial.

Parameters a,b are compatible with the same data iff J(a−b) ∈ K−K. Indeed y=Ja+u=Jb+v iff J(a−b)=v−u. Thus the maximum contrast diameter over data is max{|c·d| : Jd ∈ K−K}=2r(c). The extremum exists since the constraint is compact; setting d=2h gives the formula. The midpoint is a Borel function: max and min of the contrast are respectively upper and lower semicontinuous on the compatible data set. This follows by taking optimizing points for y_j→y, using their local uniform boundedness and taking a convergent subsequence. The compatible set J(R^n)+K is closed by projecting onto the orthogonal complement of J(R^n). For repeats, one can ignore extra observations for the upper bound, and indistinguishable pairs can repeat the same observation for the lower bound.

### 2. Regularity and genuine Fisher information

Zero extension takes H^1_0(int K) into H^1(R^m), by the definition as closure of compactly supported smooth functions. Translation of an H^1 function is differentiable as an L²-valued map with derivative given by its weak gradient (first for smooth functions, then by approximation using ∥φ(·−v)−φ∥₂ ≤ ∥v∥∥∇φ∥₂). Therefore the location statistical experiment is differentiable in quadratic mean. The directional score for translating by v is −2∂_v φ/φ where φ>0, and zero elsewhere. The weak gradient is zero a.e. on {φ=0}, as follows by absolute continuity on almost every coordinate line and the one-dimensional level-set property. Hence its second moment is exactly 4∥∂_v φ∥₂²; its mean is zero by integrating the derivative of the compactly supported W^{1,1} function φ². Linear reparameterization gives H. For unbiased contrast estimation satisfying the standard covariance-with-score identity, Cauchy–Schwarz in each parameter direction gives the usual variance lower bound c^T H^(-1)c. No equality for an unbiased estimator is asserted.

Uniform noise, with discontinuous zero-extended square root, is not in this regular class. A zero pointwise derivative inside a uniform support does not give a valid zero Fisher matrix for its moving-support model. Gaussian noise has unbounded support and is outside (★). If J loses rank, the inverse in (★) need not exist, and a contrast not annihilating its kernel has infinite deterministic error. No singular inverse convention is used here.

### 3. Sharp directional inequality

For unit e let L(e)>0 be the maximal length of a chord of K parallel to e. Compactness gives such a chord, convexity ensures a chord for every parallel difference, and the definition of C gives L(e)=2/g(e). On almost every line z+R e the slice of a compactly supported smooth test function has zero boundary conditions on the chord interval. The sharp interval Dirichlet inequality with length l reads ∫u'^2 ≥ (π/l)^2∫u². For example, the ground state w(t)=sin(π(t−a)/l) gives for compactly supported u
```
∫ u'^2 − (π/l)^2∫ u² = ∫ w² ((u/w)')² ≥ 0.
```
Pass to H^1_0 by density. The equality space is span{w}: a zero of the quadratic form obeys its Euler–Lagrange equation −u''=(π/l)^2u against compactly supported variations, with zero endpoint traces, whose solutions are the stated multiples. Slicing the zero extension of any such H^1_0(int K) function gives the same 1D result a.e.: its restriction is H¹ on R and vanishes off the compact chord, so interval endpoint traces are zero. Integrate and use l≤L(e). Null-length chords carry no volume. Normalizing ∥φ∥₂=1 gives, for v≠0 and e=v/∥v∥,
```
v^T I(p) v ≥ 4∥v∥² π² / L(e)^2 = π² g(v)^2.            (1)
```
This proves positive definiteness both before and (by injectivity) after pulling back under J. For every p,
```
c^T H^(-1)c = sup_{h≠0} (c·h)^2/(h^T H h)
             ≤ (1/π²) sup_{h≠0} (c·h)^2/g(Jh)^2.
```
The Rayleigh formula follows from Cauchy–Schwarz in the H-inner product with equality at h=H^(-1)c, if c≠0.

### 4. Optimality, including the regularity restrictions

For c≠0 choose h maximizing the last ratio, and write v=Jh, e=v/∥v∥. Fix a longest closed chord parallel to e, pick a ball B(x₀,r₀) inside K, and shrink the chord by a factor 1−η about x₀, where 0<η<1. By convexity its ηr₀-neighborhood is contained in K, so a product of the shrunken chord interval and a smaller transverse ball is contained in the interior. Put the normalized interval sine on this interval times a normalized nonnegative transverse bump; the product square root with zero extension is admissible. Its derivative energy in direction e is exactly π²/[(1−η)L(e)]². The ratio evaluated at the chosen h then shows
```
c^T H(p_η)^(-1)c ≥ (1−η)^2 r(c)^2/π².
```
Use an even central chord and an even bump if K=−K, since L(e) is realized by the centered chord for symmetric K. For a nonnegative smooth compactly supported approximation, approximate the sine by inner cutoffs and then nonnegative mollifications, normalizing in L². Alternatively add an arbitrarily small H^1_0 square root strictly positive on int K and renormalize. Such a square root is the distance to the complement of int K: its positive truncations have compact interior support and approximate it in H¹, and can then be mollified. Fisher matrices are continuous in the strong H¹ topology and inverses are continuous at positive definite matrices. A diagonal limit η↓0 gives (★) in every stated class. The c=0 case is immediate.

### 5. Exact attainment and two checks

If a given density achieves (★) for c≠0, its Rayleigh maximizing direction h=H^(-1)c must both attain the gauge ratio and give equality in (1). Conversely a density with (1) saturated at a gauge-maximizing h achieves (★). For a fixed e, equality in (1) requires φ to vanish on almost all chords shorter than L(e); on the full-length chords where φ is nonzero its slice must be a multiple of the sine. Therefore attainment requires the set A of parallel full-length chords to have positive measure in e⊥.

Sufficiency follows from convexity. The lower and upper endpoint functions a(z),b(z) are respectively convex and concave on the projection of K; consequently A={z:b(z)−a(z)=L(e)} is convex. If of positive measure it contains an open transverse ball in the projection interior (in dimension m=1 use the sole transverse point with measure 1). On a convex ball inside A, a=b−L(e) is both convex and concave, hence affine. Multiply the interval sine in t−a(z) by a transverse bump supported strictly inside that ball. This is H^1_0(int K): approximating the translated sine by interior interval test functions converges in H¹ under the fixed affine shear, and each test product has interior compact support. For projection-interior z the interior of the chord lies in int K, since a supporting hyperplane at an interior chord point would have its normal perpendicular to e and would give a support of the projection at z. The square root attains (1).

If φ is required to be positive a.e. in int K, Fubini strengthens the fixed-direction condition to full length for almost every interior transverse position. The chord length is finite and concave, hence continuous on the projection interior, so it must be constantly L(e) there. Conversely under that condition the endpoints are affine throughout the projection interior. Use an everywhere-positive transverse H^1_0 function (e.g. interior distance to the projection complement) instead of the compactly supported bump, approximating it in H¹ to justify the sheared product in H^1_0(int K). This gives the stronger full-support attainment condition.

On a strictly convex K with m≥2, two different full-length parallel chords would give interior midpoints of their two upper ends and of their two lower ends. The midpoint line would then have length greater than L(e), impossible. Thus A has zero measure. Also no φ∈C_c^∞(int K) can be the nonzero full-length sine on a positive-measure family of chords; compact interior support leaves a gap at every chord endpoint. In one dimension the squared sine on the full support does attain (★) in H^1_0.

For a box K=∏[-a_i,a_i] and J=Id, r(c)=∑ a_i|c_i|. Along v, a longest chord has length in units of v equal to 2 min_{v_i≠0} a_i/|v_i|. Its midpoint has coordinate zero for every index tied for the largest |v_i|/a_i. There is positive transverse measure iff this largest value is unique: if ties occur, midpoints have dimension at most m−2, while with a unique maximizing index all other midpoint coordinates have strictly positive slack. The midpoint projection is then an affine isomorphism from the hyperplane with that unique coordinate zero to e⊥. It follows that for any box contrast with two or more nonzero components the H^1_0 supremum is not attained (all its gauge optimizers tie in those components), while a one-coordinate contrast attains it. The supremum under *independent* regular coordinate noise is ∑ a_i²c_i²/π²: the Fisher matrix is diagonal since each score has zero mean, each diagonal satisfies the 1D inequality (for an admissible product density, every coordinate square root is in H^1_0 by slicing along that coordinate), and independent squared cosines simultaneously attain the diagonal lower bounds. Consequently in the unit box for c=(1,…,1) the unrestricted supremum is m²/π², a factor m above the independent supremum m/π². The unrestricted value is a supremum for m>1, not an attainable maximum.

For the 2D unit box, let X=(s+t,s−t), with |s|≤a, |t|≤1−a, 0<a<1. The four vertex tests give containment, and independent squared-cosine densities in s,t give
```
π² I_X^(-1) = [[a²+(1−a)², a²−(1−a)²],
               [a²−(1−a)², a²+(1−a)²]].
```
This follows because each transform-coordinate information is π² divided by its squared support half-width. Hence π² CR for c=(1,1) is exactly 4a², approaching 4 from below. This is also independently replayed over rational a. Conversely shrinking any regular bump around an interior point sends CR to zero within the fixed K, so no positive lower comparison depending only on K and J is valid.

### 6. Relation to the original nonlinear definition; limitations

For the question's symmetric K (e.g. the infinity-norm unit box), consider a differentiable f at θ with J=Df(θ) injective, and θ interior in parameter space. Define δ_c(θ,ε) as the supremal displacement in the absolute contrast over the preimage of f(θ)+εK. Assume the full preimages localize at θ as ε↓0, for instance if the parameter domain is compact, f continuous, θ interior and f^{-1}(f(θ))={θ}. A sufficiently small local branch satisfies localization by the lower derivative estimate. Then
```
δ_c(θ,ε) = ε r(c) + o(ε).
```
Indeed g(Jh)≥κ∥h∥ for some κ>0, while the differentiability remainder is o(∥h∥) in g. Thus each feasible h tends to zero and is O(ε), with g(Jh)≤ε+o(ε), uniformly. Testing θ+ε(1−η)h with g(Jh)=1 and any fixed 0<η<1 supplies the lower bound and then η↓0. For data f(θ)+εW the local Fisher matrix is ε^(−2)H(p), so the supremal contrast CR divided by ε² is r(c)²/π² exactly. The same limit for the supremal Euclidean reconstruction radius follows by maximizing over unit contrasts (or directly by compactness); the associated statistical quantity is the largest eigenvalue of the inverse, not its trace, and nothing here identifies the Euclidean Chebyshev radius of every off-center fiber with half its diameter.

Absent localization even f(t)=t(1−t) at θ=0 gives a second exact preimage t=1, so δ does not shrink despite derivative 1. Convexity is also essential for (★): in R with K=[−3,−2]∪[2,3] and J=1, deterministic radius is 3, yet applying Dirichlet per connected interval shows the supremal CR is 1/(4π²). Disconnected endpoint differences do not permit a single chord of length 6 inside K. Finally fixed m, c, J, K and the stated regular bounded noise class are part of the result; the supremizing density may depend on the contrast.

## Lean and independent checks

Core.lean verifies the abstract rational scalar midpoint minimax, indistinguishable-pair/difference equivalence, rational directional-to-contrast ratio algebra, and a discrete grounded-path energy identity, including its Dirichlet inequality and the consistent (not mass-lumped) norm relation for linear interpolation. The continuous slicing, Sobolev regularity, trigonometric interval theorem, geometry of sections and the limiting result (★) are only the paper proof above. The independently written exact replay exercises finite minimax, discrete identities and the box example; it does not prove the continuum result or constitute official validation.
