# Exactly which Hessian-energy defects can survive fast H¹ convergence?

Original queue #44, [MO 132087](https://mathoverflow.net/questions/132087), “Control of the Laplacian.” This is a new **personal research scope relative to the existing archive**, not a second filing of the project's compact-bump/oscillation counterexample. The original no-uniform-control result and an exact OMA proof were already archived by the user's [personal #72](https://github.com/science-prince/ai-math-research-2026/pull/72), with the shortening candidate [official #270515](https://github.com/lefttosolve2/open-math-agents/pull/270515); [personal #178](https://github.com/science-prince/ai-math-research-2026/pull/178) already contains sharp negative Sobolev and fixed-measurement counterexamples. No priority over the literature on microlocal defect/H-measures is asserted. The analytic results here are paper proof; the rational gap certificate is independently Lean-checked.

## Main result

Let `Ω` be any nonempty open subset of `ℝ^d`. For each real test function `u∈C_c^∞(Ω)` work with its zero extension to `ℝ^d` and let
```
T_u = (∂ᵢ∂ⱼu ∂ₖ∂ₗu dx)_{i,j,k,l=1}^d .
C_d = cone{ θ⊗θ⊗θ⊗θ : θ∈S^{d−1} } .
τ(T) = ∑_{i,j} T_{iijj}.
```
A finite compactly supported tensor-valued Radon measure `M` on `ℝ^d` is the weak-* limit of `T_{u_n}` for a sequence with **common bounded support**, `u_n→0` in `H¹(ℝ^d)`, and bounded `‖D²u_n‖₂` if and only if
1. `supp M⊂closure(Ω)`;
2. `M(E)∈C_d` for every Borel set `E`.

In the recovery direction one may require arbitrary prescribed positive error tolerances in both `H^{s_n}` and `C^{1,α_n}`, with `1≤s_n<2` and `0≤α_n<1` allowed to tend to the endpoints. One may also impose at each stage an arbitrary finite list of exact homogeneous **real linear** measurements on `u_n` (no continuity requirement), even different lists at different stages. Moreover, the recovered energy is exact:
```
‖Δu_n‖₂² = ‖D²u_n‖₂² = τ(M)(ℝ^d).
```
Boundary atoms in `closure(Ω)` are allowed. No regularity of the boundary is needed. In particular, **every** finite nonnegative compactly supported scalar measure on `closure(Ω)` can be the weak-* limit of `|Δu_n|²dx`, by taking `M = e₁^{⊗4} μ`.

### Necessity: local nonnegative symbols

Equip the finite tensor space with the coordinate pairing and Frobenius norm. The unit trace slice of `C_d` is the convex hull of the compact set of `θ^{⊗4}`; it is compact by finite-dimensional convexity. Thus the cone is closed: a convergent sequence of its points has bounded trace coefficients, and any trace-zero limit is zero. The dual consists exactly of coefficient tensors `A` with `q_A(ξ)=A:ξ^{⊗4}≥0` for all `ξ`, by homogeneity. This works in the **ambient** tensor space: if a coefficient tensor has zero symbol, its positive and negative both belong to the dual.

Let `χ∈C_c^∞(ℝ^d)` be real. The difference between `D²(χu_n)` and `χD²u_n` tends to zero in `L²` by the product rule and `H¹` convergence. Since the latter Hessians are bounded in `L²`, replacing one by the other in the integrated quadratic contraction changes it by `o(1)`, by Cauchy–Schwarz. Plancherel yields
```
∫ A : [D²(χu_n)⊗D²(χu_n)] dx
  = ∫ q_A(ξ) |widehat(χu_n)(ξ)|² dξ ≥ 0
```
using the convention in which `∂ᵢ` has multiplier `iξᵢ`. Hence `∫χ² d(A:M)≥0`. Every nonnegative continuous compactly supported test is uniformly approximable by squares of real compactly supported smooth tests on a fixed compact set, by approximating its square root. Therefore `A:M` is a nonnegative measure for every dual `A`. In particular `A:M(E)≥0` for every Borel `E`, so closed-cone separation gives `M(E)∈C_d`. Support follows from zero extension. This elementary localization proves the necessity for the projected fourth-order tensor, without asserting anything about a full frequency-resolved microlocal measure.

### Sufficiency: disjoint directional packets

First consider a single atom `m θ^{⊗4} δ_a`, where `a∈closure(Ω)`. Pick a small open ball compactly contained in `Ω`, at distance as small as desired from `a`. In the ball take a fixed nonzero real `ψ∈C_c^∞` and set
```
z_λ(x) = λ⁻² ψ(x) cos(λ θ·x).
D²z_λ = −ψ(x) cos(λ θ·x) θ⊗θ + R_λ,
‖R_λ‖₂ = O(λ⁻¹).
```
The product-rule formula also gives `‖Δz_λ‖₂²→‖ψ‖₂²/2>0`: after expansion use the Riemann–Lebesgue lemma for `ψ²` in the doubled frequency. Normalize by `‖Δz_λ‖₂`. The normalized packet then has trace mass 1 exactly, since Plancherel gives `‖D²z‖₂²=‖Δz‖₂²` for compact smooth functions. Its integrated tensor differs from `θ^{⊗4}` by `O(λ⁻¹)`: the unnormalized leading scalar mass is `∫ψ²cos²`, and its difference from the true squared Laplacian mass is `O(λ⁻¹)`.

These estimates yield the desired weak-* localization. If the support is within `r` of `a`, the difference when testing at a continuous scalar `f` is bounded by `ω_f(r) + O(λ⁻¹) ‖f‖∞`, where `ω_f` is its modulus of continuity on the recovery compact set. Indeed, moving `f(x)` to `f(a)` costs at most `ω_f(r)∫‖D²z‖_F² = ω_f(r)` after normalization. Constants may depend on the chosen ball and bump; the frequency is chosen afterwards.

For fixed `1≤s<2`, the packet before or after normalization has `L²=O(λ⁻²)` and `H²=O(1)`, so Fourier interpolation gives `H^s=O(λ^{s−2})`. Also `‖∇z_λ‖∞=O(λ⁻¹)` and `‖D²z_λ‖∞=O(1)`. The difference of two gradient values is bounded by the minimum of twice the former and the latter times distance. Thus the `C^{1,α}` norm is `O(λ^{α−1})` for fixed `0≤α<1` (with `α=0` interpreted as `C¹`). All these estimates are quantitative for each fixed bump and exponent. Selecting larger frequencies per stage permits any positive tolerance even for exponents approaching 2 and 1, respectively.

To keep `r_0` homogeneous linear measurements zero, take `r_0+1` such normalized packets with mutually disjoint closed supports in the same neighborhood and the same direction. The vectors of measurement values lie in `ℝ^{r_0}`; choose a nonzero real null vector and scale its coefficient vector `b` so that `∑ b_i²=1`. The resulting packet has all the measurements zero. All local Hessian cross terms vanish exactly; the tensor is the convex combination with weights `b_i²`, and its energy is still 1. Norm tolerances can be secured uniformly before choosing the null vector, by the triangle bound and `|b_i|≤1`. This argument allows arbitrary linear measurements because it never invokes their continuity or size bounds.

For a finite collection of atoms, choose all these support balls disjoint even if several atoms are at the same point: every open neighborhood of a point of `closure(Ω)` contains an open subset of `Ω` with arbitrarily many disjoint balls. Multiply each null packet by `√m` and sum. Exact energy additivity and the individual estimates give any desired errors. The zero tensor requires just the zero function.

Finally partition the compact support of `M` into finitely many Borel cells of diameter at most `1/n`. Replace each cell by its tensor mass at an arbitrary support point in that cell, skipping zero masses. Its tensor mass is a finite conic combination of directional generators; a bounded-size decomposition follows, for example, from Carathéodory on the unit trace slice. This preserves trace mass stage by stage. Because `‖T‖_F≤τ(T)` for `T∈C_d`, these finite tensor measures converge weak-* to `M` by uniform continuity, with error at most `τ(M)(ℝ^d)ω_f(1/n)` for each scalar test. Use the finite-atom packet construction with localization radii and directional errors at most `1/n`, supports inside a fixed bounded neighborhood of the compact support, and the desired norm tolerances, also imposing an H¹ error at most 1/n. The resulting tensors converge weak-* to `M`. This proves the classification and all extra requirements.

### Consequences for the original question

* Given fixed `W∈C_c^∞(Ω)`, one may impose the linear condition `∫ ΔW Δu_n=0` in addition to any finite constraints. Then `W_n=W+u_n` has `‖ΔW_n‖₂²=‖ΔW‖₂²+B_n` for **any** prescribed nonnegative sequence `B_n` (use the single-atom step with mass `B_n` independently at each stage). This strengthens an arbitrary-growth example to **exact** prescribed excess, and works with arbitrary tolerances approaching the differentiability endpoints. This part allows unbounded energies; the finite-measure characterization is for bounded energies.
* For bounded excess and any recovered `M`, the Hessian covariance of `W_n` converges weak-* to that of `W` plus `M`. The mixed measures tend to zero: the Hessians of `u_n` converge distributionally to zero by `H¹` convergence and weakly to zero in `L²` by boundedness and density. Multiply continuous compact tests by the fixed Hessian of `W`.
* The thresholds are endpoint-sharp in this sense: `H²` convergence or `C^{1,1}` convergence on a common bounded support forces `‖D²u_n‖₂→0`. The latter follows by the Lipschitz constant of the smooth gradient bounding the Hessian operator norm, and the volume bound. There are positive defects with all the strictly subendpoint convergence rates above.
* The earlier scale estimate for mollification is consistent: Young's inequality gives `‖Δ(W*m_η)‖₂≤ C η⁻¹‖∇W‖₂`. The mollifier radius is additional information not recoverable from the approximation error alone. The right inequality gives an upper bound for this chosen family, not arbitrary approximants.

## Positive-definite fourth-order covariance can still be impossible (d=4)

Consider the Choi–Lam nonnegative homogeneous quartic
```
q(x,y,z,w)=x²y²+y²z²+z²x²+w⁴−4xyzw.
```
For `xz≥0` it equals
`y²(x−z)²+(xz−w²)²+2xz(y−w)²`;
for `xz≤0` it equals
`y²(x+z)²+(xz+w²)²−2xz(y+w)²`.
These exact piecewise identities prove its nonnegativity.

A fully symmetric fourth tensor is equivalent to a moment functional on quartic monomials, defined by evaluating `x_i x_j x_k x_l` at the corresponding tensor entry (without a multiplicity factor). Let the only possibly nonzero moments be:
```
                           x⁴,y⁴,z⁴  x²y²,y²z²,z²x²  x²w²,y²w²,z²w²  w⁴  xyzw
L                               8               2                2    1     2
J                               3               1                1    3     0
H = 12 L + J                   99              25               25   15    24
```
Write a generic quadratic as `a x²+b y²+c z²+d w²` plus the six mixed monomials with coefficients in pairs `(u_i,v_i)` for `(xy,zw),(yz,xw),(zx,yw)`, and put `S=a+b+c`. Its square under `L` equals
```
2[(a−b)²+(b−c)²+(c−a)²] + (2S+d)² + 2∑ (u_i+v_i)² .
```
Under `J` it equals
```
(S+d)² + 2(a²+b²+c²+d²) + ∑ (u_i²+v_i²) .
```
Thus `H` is **strictly positive** on squares of nonzero real quadratic forms, equivalently positive definite as a covariance on symmetric matrices. But `H(q)=75+15−96=−6`, so `H∉C_4`. The trace contraction is 612. For the normalized `H/612`, evaluation is `−1/102`. Every tensor in `C_4` must differ by at least `1/816` in coordinate sup norm: the sum of the absolute coefficients of `q` is 8. Hence this obstruction is quantitative. For every d>4, extend H by zero on entries involving any new coordinate, then add half the isotropic moment tensor in d variables (diagonal fourth moments 3, mixed even moments 1, other moments zero). The added tensor is positive definite on quadratic squares, and contributes only 3 to H(q), so the separation survives. For d≤3 the PSD-and-index-symmetry test **is** sufficient: by Hilbert's classical theorem, every nonnegative ternary quartic is a sum of squares of real quadratics. For d=1,2 apply the ternary result to a quartic independent of the remaining coordinates and then set them to zero. For a fully symmetric tensor, PSD on quadratics therefore makes every dual quartic nonnegative on it; separation gives membership in C_d. This applies to each Borel tensor mass, so the difference between the naive PSD cone and the actual Hessian defect cone first occurs in dimension four.

## Attribution and verification boundary

The necessity has a direct precedent in the general theory of compensated compactness and microlocal defect measures. See [Tartar, H-measures, 1990](https://doi.org/10.1017/S0308210500020606); and [Gérard, Microlocal defect measures, 1991](https://doi.org/10.1080/03605309108820822). The nonnegative quartic is from [Choi–Lam, Extremal positive semidefinite forms, 1977](https://doi.org/10.1007/BF01360024). The low-dimensional converse uses [Hilbert, Über die Darstellung definiter Formen als Summe von Formenquadraten, 1888](https://doi.org/10.1007/BF01443605). The construction above gives an explicit elementary recovery recipe for the projected Hessian covariance and simultaneous measurements/tolerances in this specific archive problem, not a claim that general microlocal results are new.

`Core.lean` checks the quartic identities, positivity sign split, the two moment-block sums of squares, a coercive lower bound, and exact trace/separation constants over rational numbers. The descriptions over real numbers additionally follow by the same displayed polynomial identities and elementary order arguments. The functional analysis, wave-packet synthesis, existence/duality of measures and weak-* conclusions are **not** formalized in Lean. Exact finite replay reconstructs the full tensor and evaluates every matrix entry via monomial multiplicities, checks positive definite leading minors independently, verifies rational separation, and verifies integral Hessian identities for compact C² polynomial diagnostics. These tests do not prove convergence of the smooth packets, and are not stock OMA checker results.
