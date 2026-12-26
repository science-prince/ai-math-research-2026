# MO 130638: modified AGM convergence, exact tails and a Catalan law

Original queue #39 (Find a Proof). The original and the archived official theorem ask for the finite telescoping identity, not convergence. The checked-out OMA snapshot lists statements/mo-130638.lean, blob 7bc22218a987f3a8eaa8b36361654301995355d5, and no same-path proof. This is not a live status or priority claim. The Dec 13 archived dot candidate and its joint invariant are prior to this note; the contribution below is the limit, error law and independently verifiable refinements. The elliptic identities are classical; no novelty claim for them.

## 1. Joint invariant and the original result

Start a > b > 0, with a₀=a, b₀=b and a'=(a+b)/2, b'=√(ab) at each stage. Allow a common shift k for the original modified recurrence: ξ₀=a²+k, η₀=b²+k, ζ₀=k. At every n put w=2ⁿ. Direct induction gives
ξ−ζ=w aₙ², η−ζ=w bₙ², and √((ξ−ζ)(η−ζ))=w aₙbₙ.
Indeed the two new differences from ζ' are respectively
w(aₙ²+bₙ²)/2+w aₙbₙ=2w a'² and 2w aₙbₙ=2w b'².
Let Cₙ=aₙ²−bₙ², Tₙ=2ⁿCₙ/2. Then
ξₙ−ξₙ₊₁=Tₙ,  ξₙ−ηₙ=2Tₙ,  ηₙ₊₁−ηₙ=2ⁿbₙ(aₙ−bₙ).
This telescopes to the archived exact target for a=β, b=1, k=0. No convergence theorem or library theorem is needed for that target. The file AGMError.lean proves the trace identities and all-index telescope over rational scalar traces satisfying the displayed square-root equations. The real case follows by the algebra and uniqueness of the nonnegative square root; no end-to-end formal real or official check is claimed.

## 2. Exact limit and monotone enclosure

Set tₙ=(aₙ−bₙ)/(aₙ+bₙ)∈(0,1),
g(t)=(1−√(1−t²))/(1+√(1−t²)) = t²/(1+√(1−t²))².
Then tₙ₊₁=g(tₙ)<tₙ², Cₙ₊₁=(aₙ−bₙ)²/4=Cₙ tₙ/4, and Tₙ₊₁/Tₙ=tₙ/2. In particular 2ⁿ Cₙ→0. Ordinary AGM sequences are monotone, bounded and their difference goes to zero, so their common limit M exists and is positive. The modified ξ decreases, η increases, both bounded because ξₙ≥ηₙ≥η₀; hence both have a common limit L and ζₙ/2ⁿ→−M². All inequalities in ηₙ<L<ξₙ₊₁<ξₙ are strict. If a=b, the modified ξ,η are constant, t=0, and all statements about ratios are by continuous extension at zero.

Define
I(a,b)=∫₀^{π/2} (a²cos² θ+b²sin² θ)^(−1/2) dθ,
J(a,b)=∫₀^{π/2} (a²cos² θ+b²sin² θ)^(1/2) dθ.
Then L=k+J(a,b)/I(a,b)=k+a² E(m)/K(m), where m=√(1−(b/a)²) is the modulus.

Proof without invoking an elliptic transformation. Via x=b tan θ, I=∫₀^∞ dx/√((x²+a²)(x²+b²)). With c=(a+b)/2, d=√(ab), use u=(x−ab/x)/2, mapping (0,∞) to ℝ. The denominator is 2x√(u²+c²), and du/dx=√(u²+d²)/x. Symmetry gives I(a,b)=I(c,d). Iteration and limit give I=π/(2M). The same x substitution gives J=b² I−b(a²−b²)∂₂I. The derivatives are legitimate by dominated differentiation locally at positive a,b, including endpoints (in x coordinates a bounded neighborhood of positive parameters remains bounded away from zero, so the tails and their differentiated integrands are integrable). Homogeneity gives c ∂₁I(c,d)+d ∂₂I(c,d)=−I and the chain rule gives 2b ∂₂I(a,b)=b ∂₁I(c,d)+d ∂₂I(c,d). Substitution yields J(a,b)=2J(c,d)−ab I (the derivative identity is kernel checked in AGMError.derivative_landen). So if Rₙ=J(aₙ,bₙ)/I(aₙ,bₙ), then Rₙ₊₁=(Rₙ+aₙbₙ)/2. Induction with ζ' yields k+R₀=ζₙ+2ⁿRₙ. Since bₙ²<Rₙ<aₙ² by the weighted-average definition, this lies strictly between ηₙ and ξₙ, proving the formula.

Cauchy–Schwarz on the positive functions √(a²cos²+b²sin²) and its reciprocal gives JI>(π/2)² for a>b, hence L−k>M². Also x₂−k=(a+b)²/4, so L−k<(a+b)²/4. Thus ab<M²<L−k<((a+b)/2)² for a>b. The first inequality holds as b₂>b₁=√ab.

## 3. Certified tails and asymptotic rate

Let rⱼ=tⱼ/2. For every m≥1, with Sₙ,ₘ=Σ_{j=n}^{n+m−1}Tⱼ,
 Sₙ,ₘ+Tₙ₊ₘ ≤ ξₙ−L ≤ Sₙ,ₘ+Tₙ₊ₘ/(1−rₙ₊ₘ).
The first inequality retains the first omitted positive term. All later ratios are at most rₙ₊ₘ, proving the other inequality by comparison with a geometric series. The rational finite inequality (1−r)∑≤first term is verified by induction in Lean, separately from the infinite limit.

Normalize F(t)= (ξₙ−L)/Tₙ at t=tₙ; the recurrence by ratios implies
 F(t)=∑_{k≥0}2^(−k)∏_{i=0}^{k−1}gⁱ(t)=1+(t/2)F(g(t)).
Empty product = 1, and gⁱ means i iterations. In particular η's normalized error is 2−F(t). A uniform small-t polynomial enclosure is
 0 ≤ F(t)−1−t/2−t³/16 ≤ t⁵/2,   0≤t≤1/2.
Indeed t²/4≤g(t)≤t² and 0≤g(t)−t²/4≤t⁴: putting s=√(1−t²), the difference is g(t)(1−s)(3+s)/4, with (1−s)≤t². The terms of order k≥3 in F have sum at most 2(t/2)(t²/2)(t⁴/2)=t⁷/4, bounded by t⁵/16 on this interval. The approximate formula's remaining error is at most t⁵/4.

A precise double-exponential constant is q=lim (tₙ/4)^(1/2ⁿ)∈(0,1). To see it, write
 log(t' /4)=2log(t/4)+ε(t), ε(t)=2log(2/(1+√(1−t²))).
Then log q=log(t₀/4)+Σ_{j≥0}2^(−j−1)ε(tⱼ). Nonnegative ε≤log 4 gives t₀/4≤q≤t₀<1. If u=q^(2ⁿ), the rescaled remaining log correction is O(tₙ²) because ε(t)=O(t²) and the tⱼ decrease. Thus tₙ=4u(1+O(u²)). Also aₙ₊₁−M≤aₙ₊₁−bₙ₊₁=2 aₙ₊₂ tₙ₊₁=O(u²), and Tₙ=2^(n+1)aₙ₊₁²tₙ. Therefore
 ξₙ−L=2^(n+3) M² u (1+2u+O(u²)),
 L−ηₙ=2^(n+3) M² u (1−2u+O(u²)).
The signs of the first correction differ even though the leading scale is the same.

## 4. A heavy-tail law hidden in the normalized error

Write H=F−1. The expansion g(t)=C(t²/4)−1, C(x)=(1−√(1−4x))/(2x), has coefficients Catⱼ/4ʲ at t^(2j), j≥1. Thus every summand of H has nonnegative coefficients, starts odd (contains one t and other factors even), and for k=2 gives positive coefficients in every odd degree ≥3. The degree-one coefficient is 1/2. Monotone convergence at t↑1 gives H(1−)=Σ_{k≥1}2^(−k)=1, because g(1−)=1. Therefore H is the pgf of an odd positive integer Y. Its first terms are
 H=t/2+t³/16+t⁵/32+41t⁷/2048+… .
The probability law is exact, not a finite-fitting conjecture. The series starts at degrees 2ᵏ−1, which makes coefficient computation finite. Equivalently Y=1 with probability 1/2; otherwise Y=1+Σ_{i=1}^{Y'} Xᵢ where Y' has the same law and Xᵢ are iid even-valued with pgf g, independent of Y'. This is the pgf equation H(t)=t(1+H(g(t)))/2.

Despite rapid convergence for each t<1, this law has a logarithmic tail. Take a=1, b=(1−t)/(1+t)=s. From the exact limit formula at n=0,
 1−H(t)=2−F(t)=2(J(1,s)/I(1,s)−s²)/(1−s²).
As s↓0,
 I(1,s)=log(4/s)+O(s² log(1/s)),  J(1,s)=1+O(s² log(1/s)).
For I, subtract ∫₀¹ dx/√(x²+s²)=asinh(1/s)=log(2/s)+O(s²). In the residual replace 1/√(x²+s²) by 1/x. The two resulting integrals are
 ∫₀¹ ((1+x²)^(−1/2)−1) dx/x + ∫₁^∞ (1+x²)^(−1/2) dx/x = log 2,
using the antiderivative log(x/(1+√(1+x²))) for the common integrand. For the error on (0,s), the factor (1+x²)^(−1/2)−1 is O(x²), and the error integrates to O(s²). On (s,1), use |1/√(x²+s²)−1/x|≤s²/(2x³), resulting O(s² log(1/s)); beyond 1 the bound is O(s²). For J, rationalize √(cos²θ+s²sin²θ)−cosθ; the cosθ≥s region gives O(s² log(1/s)), while the cosθ<s region has length O(s) and integrand ≤s. This proves
 1−H(t)=2/log(4(1+t)/(1−t))+O((1−t)²).
With D(v)=1−H(exp(−v)), this yields D(v)=2/(log(1/v)+O(1))+O(v²). The transfer to a discrete tail is elementary: for N>1,
 D(v)−Nv ≤ Pr(Y>N) ≤ D(v)/(1−exp(−Nv)).
For the lower bound split at N and use 1−e^(−vY)≤Nv on Y≤N. For the upper bound each Y>N pays at least 1−e^(−Nv). Choose v=1/(N log²N) in the lower bound and v=2loglog(N)/N in the upper. Hence
 Pr(Y>N)=2/log N+O(loglog N/(log N)²).
In particular every positive moment is infinite. This is an extension of the mathematical original, not part of the archived official target.

## Validation and limits

AGMError.lean uses stock Lean 4.33.1, trust=0, warnings as errors, no Mathlib. All declared kernel checks cover exactly rational trace identities, finite geometric tail inequalities, the derivative algebra, a small PGF coefficient recurrence and the small-t bound's arithmetic. Replay verifies 63 Catalan coefficients and two exact series recurrences to degree 127, 120 PGF truncation/radical interval intersections, 216 modified-iteration interval transitions and 72 normalized error comparisons, with independent exact positive quadrature in 9,216 intervals for 24 initial pairs. The analysis and transfer from scalar square equations to genuine real functions are not end-to-end kernel claims. No GitHub or official stock checker accessed in this phase. The cached statement and prior Candidate.lean are preserved separately in the project; this packet is an additive research stage, not an external submission or a substitute for the official check.
