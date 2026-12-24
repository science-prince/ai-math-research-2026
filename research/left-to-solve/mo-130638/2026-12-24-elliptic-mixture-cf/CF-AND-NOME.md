# MO 130638 continued: square-root-free rational certificates and the exact nome expansion

The earlier linked same-stage packets prove the original telescoping statement on paper and in generic ordered-field Lean, the elliptic common limit, and the mixed-geometric error law. This supplement gives explicit all-order formulas and rigorous independent checks. No new official submission, and no end-to-end Lean analytic claim.

## 1. Rational continued-fraction certificate

Keep the earlier notation t=(a−b)/(a+b), F(t)=(ξ₀−L)/T₀, B(z)=(F(√z)−1)/√z. The normalized elliptic quotient gives
 2B(z)=F₁(z)/F₀(z),
where F_(2j) is ₂F₁(j+½,j+½;2j+1;z) and F_(2j+1) is ₂F₁(j+½,j+3/2;2j+2;z).
Indeed B is the ratio of integrals ∫ sin²θ(1−z sin²θ)⁻¹ᐟ² / ∫(1−z sin²θ)⁻¹ᐟ²; termwise binomial expansion gives the displayed numerator after factoring out 1/2. At even j increase only the second upper parameter and c by one; at odd j increase the first upper parameter and c by one.

For H_{a,b,c}=₂F₁(a,b;c;z), direct comparison of Pochhammer coefficients gives
 H_{a,b+1,c+1}−H_{a,b,c}=[a(c−b)/(c(c+1))] z H_{a+1,b+1,c+2}.
For clarity, the ratio in degree m between the first two functions is c(b+m)/(b(c+m)), so subtracting 1 gives m(c−b)/(b(c+m)); cancel m against m! and shift m→m−1 to get the formula. Interchange a,b for the other identities. Thus
 R_j(z)=F_(j+1)(z)/F_j(z) = 1/(1−α_(j+1) z R_(j+1)(z)),
 α_(2j+1)=(2j+1)/(8(j+1)),    α_(2j+2)=(2j+3)/(8(j+1)).
All coefficients are positive, and paired coefficients sum to 1/2.

For fixed m, evaluate two finite continued fractions after 2m steps, with tails respectively 1 and 2. Write their results L_m(z), U_m(z), so that
 L_m(z) ≤ 2B(z) ≤ U_m(z),   0≤z<1,
 0≤U_m(z)−L_m(z) ≤ z^(2m)/(Σ_(j=0)^m 1/(2j+1)).
The usual convention z^0=1 makes the bound valid for m=0. The bound is attained at z=1 by continuous extension for the finite fractions. Proof:
* Each actual R_j is a weighted average of the coefficient ratios c(r+i)/(r(c+i)) where r is the upper parameter incremented. Hence 1≤R_j≤C_j, where C_(2j)=2 and C_(2j+1)=4(j+1)/(2j+1).
* At z=1, one verifies C_j=(1−α_(j+1)C_(j+1))⁻¹. So for z∈[0,1] every truncation step on [1,C_(j+1)] is increasing in its input and z, has positive denominator, and maps into [1,C_j]. The terminal 1 and 2 are therefore valid lower and upper bounds; their intermediates increase monotonically in z.
* The exact gap across one map is α_(j+1) z times the next gap times the product of the two current endpoint values. The finite endpoints are increasing in z, so the final gap is at most z^(2m) times the gap at z=1.
* At z=1 the upper values are C_j. Pair the steps j=2k and j=2k+1. If x is the input at the even level 2k+2, define r=2−x. The paired map returns y with 2−y=α_(2k+2)r/(α_(2k+1)+α_(2k+2)r). This is obtained by multiplying the two fractions and using the pair sum 1/2. For the lower fraction put w_k=1/(2−value at level 2k), so w_m=1. Then
 w_k=1+(2k+1)w_(k+1)/(2k+3).
Divide by 2k+1 and telescope to get w₀=Σ_(j=0)^m 1/(2j+1). This is exactly the reciprocal endpoint gap.

For rational a,b,k with a>b>0 this certifies L=k+a²−T₀[1+t B(t²)] by **rational arithmetic only**, not square roots, elliptic tables, or floating-point arithmetic. The final interval width is at most t^(4m+1)/(2Σ_(j=0)^m1/(2j+1)) times T₀. All signs/indices have been independently replayed. A diagnostic example at z=1/2 gives the dimensionless interval gap for 2B below 2^(-64) with m=32. The checker also covers intervals close to z=1 and all paired endpoint identities through m=64.

A useful symmetry: B(z)+B(z/(z−1))=1 near zero (and on its common analytic domain). Indeed in the mixture represent B(z)=E[(1-U)/(1-zU)], substitute U↔1−U in the second term, and their numerators sum to the denominator. This implies coefficient n≥1 obeys
 p_n+Σ_(j=1)^n(−1)^j binom(n−1,j−1)p_j=0.
With V=2U−1 and z=2t/(1+t), the oddness is explicit:
 B(z)−½ = (t/2) E[(1−V²)/(1−t²V²)].

## 2. The exact nome of the error

Use the usual elliptic-parameter nome Q(z)=exp(−π K(1−z)/K(z)) for 0<z<1. For a normalized pair (1,s), put z=1−s², t=(1−s)/(1+s), c=(1+s)/2, and z'=t², the elliptic parameter after one AGM step. The elementary real Landen substitution proved in PROOF.md gives K(z')=cK(z). Apply it again to the complementary pair (1,t), whose parameter is 1−z', whose arithmetic mean is (1+t)/2=1/(1+s), and whose next parameter is s²=1−z. Thus K(1−z')=(1+s)K(1−z). The quotient K(1−z)/K(z) doubles under the step, hence Q(z')=Q(z)².

As z↓0, K(z)=π/2+O(z), K(1−z)=½log(16/z)+O(z log(1/z)); consequently Q(z)∼z/16∼t/4. Iterating with t_{n+1}=g(t_n) and taking the 2ⁿth root, the earlier Böttcher parameter defined by q=lim(t_n/4)^(1/2ⁿ) is exactly Q(z). No complex modular transformation is needed for this identity. As a corollary, for the mixing U in ELLIPTIC-MIXTURE.md the random nome has explicit CDF
 P(Q(U)≤q)=(2/π) arctan(π/log(1/q)),   0<q<1,
since K(U)/K(1−U) is half-Cauchy. This connects the distributional mixture and the convergence constant.

## 3. All-orders Lambert series for both modified error directions

For 0<q<1 define
 θ₃(q)=Σ_(m∈ℤ) q^(m²),  θ₄(q)=Σ_(m∈ℤ) (−1)^m q^(m²).
The two duplication identities are
 (θ₃(q)²+θ₄(q)²)/2=θ₃(q²)²,   θ₃(q)θ₄(q)=θ₄(q²)².
Both follow by parity splitting in the double sums and the bijection (m,n)=(r+s,r−s) on m+n even. For the second identity the m+n odd terms cancel by the transposition (m,n)↔(n,m). This also proves θ₄(q)>0: θ₃>0, so θ₄≥0 and a zero would iterate to zeros near q=0, contradicting θ₄(q)→1. Thus (θ₃², θ₄²) follows the actual positive AGM recursion under q→q² and has ordinary limit one. Its t ratio is positive and ∼4q as q↓0, so by the Böttcher parameter limit it has parameter q. The product representation for q(t) in PROOF.md is strictly increasing in t (each g iterate and ε are nondecreasing, and log t is strictly increasing). Thus matching q determines t, and matching the ordinary limit M fixes the scale. It follows that exactly
 a_n=M θ₃(q_n)²,   b_n=M θ₄(q_n)²,   q_n=q^(2ⁿ).

By the classical Jacobi four-square formula r₄(m)=8Σ_(d|m,4∤d)d, the coefficient of q^m in θ₃⁴−θ₄⁴ is zero for m even and 16σ₁(m) for m odd. The parity assertion is immediate since m is the sum of the four squares and each squared integer has the same parity as the integer. For (m≥1) set c_m=2^{v₂(m)}σ₁(m/2^{v₂(m)}). Define
 S(q)=Σ_(m≥1)c_m q^m = Σ_(r≥1) r q^r/(1−q^(2r)),  |q|<1.
Indeed c_m=σ₁(m)−σ₁(m/2), with the second divisor sum zero unless m even, since geometric powers of 2 in σ₁ subtract leaving exactly the largest power. The two Lambert sums for σ₁(q) and σ₁(q²) subtract to the claimed expression. Now T_n=2^(n−1)M²(θ₃(q_n)⁴−θ₄(q_n)⁴), and ξ_n−L=Σ_(j≥0)T_(n+j). Each exponent m appears in exactly one dyadic layer of the latter sum, giving the all-orders identities
 ξ_n−L=2^(n+3) M² S(q_n),    L−η_n=−2^(n+3) M² S(−q_n).
The second follows also from ξ_n−η_n=2T_n. The positive and alternating Lambert series extend the precise expansion at every iteration, not only a fixed β regime. The first coefficients c₁,c₂,c₃,c₄,c₅,c₆=1,2,4,4,6,8 recover the opposite signed quadratic corrections.

A simple certified truncation: c_m≤m(1+log m)≤m² from σ₁(n)/n=Σ_(d|n)1/d≤1+log n. For |q|<1, dropping m≥N therefore loses at most
 |q|^N [N²/(1−|q|)+2N|q|/(1−|q|)²+|q|(1+|q|)/(1−|q|)³].
This follows from the elementary geometric sum and its first two derivatives. The v3 independent replay computes from both series, uses direct literal four-square coefficient convolution and theta duplication, and checks AGM elliptic-ratio intervals against a rational logarithm series.

## Scope

AGMCF.lean has 13 strict Lean 4.33.1 reports. Its propositions include the single-step gap, paired reciprocal algebra, finite harmonic telescope, propagation of the width bound, symmetry numerator identity, binary divisor-layer arithmetic, modulus algebra, and the quadratic tail identity. The analytic Gauss expansion, theta series, classical four-square input, and proof of Lambert identities remain paper-level. Independent exact replay: 650 finite brackets, 65 harmonic endpoint checks, 64 independent initial Taylor coefficients, 95 binomial-symmetry rows, 256 literal four-square coefficients, 11 theta-duplication and nome pairs, 22 Lambert comparisons, 22 comparisons against the original normalized tail, and five wholly rational AGM-limit brackets checked against direct quadrature. This is the same #39 stage, not another official problem or PR.
