# MO 130638 continued: exact elliptic mixture and sharp local error law

This develops the Catalan error law in the prior same-stage PROOF.md. No first-discovery claim for classical special-function formulas. Original MO/archived official problem asks for the telescope, not the distributional extension. New research, formal scope and replication are separated below.

Write K(z), E(z) for complete elliptic integrals with **parameter** z (not modulus). Let F be the normalized AGM error and H=F−1 its probability generating function. Put Z=(Y−1)/2 where Y has pgf H, and write p_n=P(Z=n), B(z)=Σp_n zⁿ. Then
 B(z) = (1-E(z)/K(z))/z, with B(0)=1/2.                                            (1)
There is a variable U∈(0,1) with distribution function
 A(u)=(2/π) arctan(K(u)/K(1−u)),                                                 (2)
and, conditional on U, Z is geometric with mass (1−U)Uⁿ. In particular U is symmetric about 1/2, and the ratio K(U)/K(1−U) is standard half-Cauchy. All forward differences satisfy (−1)^k Δ^k p_n>0, and p_(n+1)^2<p_n p_(n+2) for every n,k≥0. Moreover for λ_n=log(16n)+γ,
 p_n=(2/n)[λ_n⁻²−3ζ(2)λ_n⁻⁴+O(λ_n⁻⁵)],                                         (3)
 P(Z>N)=2/(log(16N)+γ)−2ζ(2)/(log(16N)+γ)³+O((log N)⁻⁴).                           (4)
The local law (3) is strictly stronger than a logarithmic upper/lower tail.

## Derivation of the elliptic quotient and positive recurrence

Put G(z)=(1−√(1−z))/(1+√(1−z)). The earlier Landen approximation law H(t)=t(1+H(G(t²)))/2 implies B(z)=(1+H(G(z)))/2. For real 0<z<1, the pair a=1,b=√(1−z) has (a−b)/(a+b)=G(z). The earlier limit formula gives
 1−H(G(z)) = 2(E(z)/K(z)−(1−z))/z.
This proves (1). The Cayley map sends the right half-plane to the disk, and the principal √(1−z) is right-half-plane-valued on ℂ\[1,∞), so B is holomorphic on that slit plane.

On the slit, K(z)=∫(1-zS)⁻¹ᐟ² dθ, E(z)=∫(1-zS)¹ᐟ² dθ, S=sin²θ, θ∈[0,π/2], with principal roots. These integrals are locally holomorphic by dominated differentiation. K has no zero: the integrands for non-real z have real parts strictly positive, and at real z<1 they are positive. Consequently (1) extends from the real interval by holomorphic uniqueness.

Write K normalized by π/2, with a_n=binom(2n,n)²/16ⁿ. The binomial series integrated termwise uses ∫sin^(2n)θ= (π/2)binom(2n,n)/4ⁿ, obtained from integration by parts or the elementary Wallis recurrence. For E, its nth coefficient is −a_n/(2n−1) for n≥1. Dividing (K−E)/z by K and scaling b_n=16^(n+1)p_n gives
 b₀=8,    b_n=4 C_n C_(n+1)−Σ_(j=1)^n C_j² b_(n-j),  C_j=binom(2j,j).
The factor 4 uses (2n+2)/(2n+1) C_(n+1)=4C_n.

Alternatively, E=(1−z)K+2z(1−z)K', since the right side is (1−z)∫(1-zS)⁻³ᐟ², and the difference from E is z times the integral of the derivative of sinθcosθ/√(1-zS), which vanishes at both endpoints. The a_n coefficient ratio yields the hypergeometric ODE
 z(1−z)K''+(1−2z)K'−K/4=0.
For l=K'/K we have B=1−2(1−z)l, and combining these two identities yields 2z(1−z)B'=1−2B+zB². The algebraic elimination is Lean checked in AGMGeneric.riccati_algebra. Therefore
 p₀=1/2,  2(n+1)p_n=2(n−1)p_(n−1)+Σ_(j=0)^(n−1) p_j p_(n−1−j), n≥1.
This gives the positive exact recurrence for b_n with 32(n−1)b_(n−1) instead of 2(n−1)p_(n−1); the denominator is unchanged. The two integer recurrences are independent verification routes.

## Herglotz sign, explicit measure, and the CDF

The quotient (1) can also be written
 B(z)=∫S w_z(S)dθ / ∫w_z(S)dθ,   w_z(S)=(1-zS)⁻¹ᐟ².
For Im z>0 every such weight has phase ψ(S)∈[0,π/2), increasing strictly in S. Indeed d(arg(1-zS))/dS=−Im z/|1-zS|². The imaginary part of the numerator times the conjugate denominator is
 (1/2)∫∫(S−T)|w_z(S)w_z(T)| sin(ψ(S)−ψ(T)) dθ dφ > 0.
Thus B is a Herglotz function. Use the classical Herglotz–Nevanlinna representation
 B(z)=a+bz+∫_[1,∞)(1/(s-z)−s/(1+s²)) dμ(s), b≥0,
with μ supported on [1,∞) because B is analytic and real on (−∞,1). For z=−R, R≥2,
 ∫ S(1+RS)⁻¹ᐟ² dθ ≤1/√R,
while K(−R)≥log R/(2√(2R)) by integrating θ∈[1/√R,1], using sinθ≤θ. Thus B(−R)→0. Subtract B(−R) from B(0), let R→∞ and use monotone convergence of R/(s(s+R)); get b=0 and ∫dμ(s)/s=B(0). Therefore
 B(z)=∫_[1,∞) dμ(s)/(s-z).
Expansion at zero gives p_n=∫s⁻ⁿ⁻¹ dμ(s). Since B(1−)=1 from the pgf, μ has no atom at 1, and ∫dμ(s)/(s-1)=1.

For real s>1, split the boundary integral K(s+i0) at sinθ=1/√s. Direct substitutions sinθ=sinφ/√s in the first piece and cosθ=√(1−1/s)sinφ in the second give
 K(s+i0)=s⁻¹ᐟ² [K(u)+iK(1−u)],   u=1/s.
The singularity at the split is integrable; on compact subintervals of s>1 the derivative with respect to θ of 1-s sin²θ is bounded away from zero near the split, yielding uniform integrability, so these are actual boundary values. The ODE has analytic coefficients away from 0,1; continuing the solution from the upper side through a small disk around each s>1 makes the boundary derivative the derivative of this displayed expression. Here K is the chosen upper-side branch; no continuation through 1 is used.

The two real solutions K(u), K(1−u) have Wronskian
 W=K(u)(K(1−u))'−K'(u)K(1−u)=−π/[4u(1−u)].
Indeed the ODE (invariant under u↔1−u) gives (u(1−u)W)'=0. As u↑1, E(u)→1, K(u)=O(log(1/(1−u))), so the derivative identity gives K'(u)∼1/[2(1−u)]. Meanwhile K(1−u)→π/2 and its u derivative stays bounded. This fixes the constant −π/4. Thus for the argument θ(s)=arg[K(s+i0)],
 θ'(s)=π/[4(s−1)(K(u)²+K(1−u)²)].
Since B(s+i0)=1+2(s−1)K'(s+i0)/K(s+i0), Stieltjes inversion yields
 μ'(s)=Im B(s+i0)/π = 1/[2(K(u)²+K(1−u)²)].
There is no singular part in (1,∞): the upper branch extends locally analytically, so its imaginary boundary values converge locally uniformly there and the inversion formula on each compact interval gives precisely this density. The possible endpoint atom at 1 was excluded.

Now p_n=∫₀¹ uⁿ⁻¹/[2(K(u)²+K(1−u)²)]du. Setting
 dP_U(u)=du/[2u(1−u)(K(u)²+K(1−u)²)]
gives a probability law and the stated geometric mixture. This density is the derivative of (2) by the Wronskian and its integral is also seen from A(0+)=0, A(1−)=1. Positive density gives strict alternating finite differences, since they are integrals of uⁿ(1−u)^(k+1), and strict log-convexity is Cauchy–Schwarz with nonconstant u. The CDF and exact moment expressions are alternate independent ways to verify finite coefficients.

## Sharp local and tail asymptotics from the mixture

Put v=1−u. The real complementary small-parameter estimate from the earlier integral proof is K(1−v)=½log(16/v)+O(v log(1/v)), while K(v)=π/2+O(v). Thus with L=log(16/v),
 1/[2(K(v)²+K(1−v)²)] = 2/(L²+π²)+O(v/L²).
When n→∞, substitute x=nv in the moment integral, and put L₀=log(16n). The range x<n⁻¹ᐟ⁴ contributes O(n⁻⁵ᐟ⁴/(log n)²), and x>n¹ᐟ⁴ decays exponentially because the moment kernel is (1−x/n)^(n−1), with the factor 1/[2(K²+K²)] bounded over the entire interval. On the remaining range use
 (1−x/n)^(n−1)=e⁻ˣ[1+O((x+x²)/n)]
and expand the denominator uniformly:
 1/[(L₀−log x)²+π²] =
 L₀⁻²+2(log x)L₀⁻³+[3(log x)²−π²]L₀⁻⁴+O((1+|log x|³)L₀⁻⁵).
This is the Taylor expansion in log x/L₀ and π/L₀; on the chosen range |log x|/L₀≤1/4. The omitted terms and complementary K error are dominated by integrable exponential-log moments. With ∫e⁻ˣ log x dx=−γ and ∫e⁻ˣ(log x)² dx=γ²+π²/6 (equivalently, Γ'(1), Γ''(1)), integrating and substituting λ_n=L₀+γ proves (3). Summing and comparing to ∫_N∞dr/[r(log(16r)+γ)^j] gives (4); each integral comparison error is O(1/[N(log N)^j]) by monotonicity. In terms of Y=2Z+1 the leading constant in the denominator is log 8+γ after using log Y in place of log Z.

## Scope and verification

The finite telescope for the actual root-function recurrences, nested enclosures, Archimedean convergence given a common separator, algebraic characterization of an elliptic separator, both change-of-variable polynomial identities, the Riccati elimination, and Wronskian algebra are now kernel checked over **any ordered field** with the stated elementary root properties where needed. No real integration, analytic continuation, Herglotz representation or asymptotic estimates are claimed kernel-checked. The Real/Finset adapter for the exact archived official target still requires pinned Mathlib. No stock-verdict or new-PR claim. The new independent replay checks 641 exact coefficients by two integer recurrences, 64 more via Catalan composition history, strict log-convexity through 639 positions and 15,108 positivity/difference checks, 321 symmetric CDF enclosures and 32 independent rigorous CDF moment enclosures. All entries supplement the earlier stage; do not count as separate solved tasks.
