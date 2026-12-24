# Two noise/time scales in a resonant three-vertex path

This is a paper theorem about the large-time, weak-Gaussian-noise regime of the original MO problem. It neither proves nor shortens the separate registered fixed-time quadrature claim. The algebraic core is kernel-checked in Core.lean; the analytic arguments below are paper-only.

## The model and the result

Fix A,B,q>0, a_0=0, a_1=A, a_2=A+B. Let D=diag(a_0,a_1,a_2). In a real symmetric path matrix C, put C_01=C_10=sqrt(2Aq), C_12=C_21=sqrt(Bq), and all other entries zero. For standard real Gaussian X and σ>0, form M=D+σXC and U=exp(itM). Write λ_j(v) for the ordered eigenvalues, where v=(σX)^2. This is well-defined: the sign of the common edge factor is removed by conjugation by diag(1,-1,1). At v=0 the eigenvalues are the distinct a_j.

Use additive angles modulo 2π, and put Θ_j=t(λ_j(σ²X²)-a_j) mod 2π. Define

    β = q(-2, 1, 1)
    Γ = ( 2q²(2A+B)/(A(A+B)),
         -q²(A+2B)/(AB),
          q²(A-B)/(B(A+B)) )
    c = 2q²(A²+AB+B²)/(AB(A+B)) > 0
    T = {(θ_0,θ_1,θ_2) : θ_0+θ_1+θ_2=0 mod 2π}
    H = {(-2u,u,u) : u mod 2π}.

As σ tends to 0 through positive values, for any deterministic t=t(σ)≥0:

1. If tσ²→s<∞, the pair (X,Θ) converges weakly to (X,sβX²).
2. If tσ²→∞ and tσ⁴→τ<∞, the pair converges weakly to
   (X,τΓX⁴+(-2V,V,V)), where V is uniform modulo 2π and independent of X.
   In particular τ=0 gives a Haar-circle plateau independent of X, with Θ_1=Θ_2. For τ>0, the conditional angle law given X is Haar on a translated circle, and the circle's transverse phase is -cτX⁴ modulo 2π.
3. If tσ⁴→∞, the pair converges weakly to (X,Z), where Z is independent of X and Haar on all of T. There is no hypothesis on tσ⁶.

All angle equalities and sums in the limits are on the torus. In case 2 with τ>0 the unconditional joint phase law is not Haar on T: the transverse phase has the wrapped one-sided cusp below. In case 3 the entire angle pair is jointly uniform in the independent coordinates of T, not just the individual marginal angles. For A=1, B=2, q=1/2 the path edges are both of weight 1, Γ=(2/3,-5/8,-1/24), and c=7/12.

## Exact algebra and the analytic eigenvalue branches

For d=A+B, direct determinant expansion gives

    p_v(z)=z(z-A)(z-d)-v q[(2A+B)z-2Ad].

The three roots near v=0 are real analytic by the analytic implicit-function theorem: the derivatives of p_0 at 0,A,d are Ad,-AB,Bd, all nonzero. Ordered branches agree with these locally by continuity. On every fixed compact set of X, sufficiently small σ places v in this neighborhood. The identity Σ_j(λ_j(v)-a_j)=0 holds for all v≥0 by the trace.

At a root a=a_j of p_0, set z=a+β_j v+Γ_j v²+O(v³), and use the exact expansion of p_0 about a. The first two coefficient conditions are

    p_0'(a) β_j = q[(2A+B)a-2Ad],
    p_0'(a) Γ_j = q(2A+B)β_j - (3a-2A-B)β_j².

Substituting the three derivatives yields the β,Γ above. Their sums vanish. In particular Γ_1−Γ_2 simplifies to -c. If k=(k_0,k_1,k_2) is an integer character: k·β=0 means k_1+k_2=2k_0. In that case, modulo a multiple of the trace character, k=(0,j,-j) with j=k_1-k_0. Thus k·Γ=-cj, and both pairings vanish only for a trace character, which is already identically 1 on T.

### A quantitative nominal check

For A=1, B=2, q=1/2, multiply the root coordinate by 24. The rescaled characteristic polynomial 24³ p_v(x/24) equals x³−96x²+1728x−(1152x−41472)v. Substitution of the quadratic approximants x_0=−24v+16v², x_1=24+12v−15v², x_2=72+12v−v² gives residuals

    v³(41472+3072v−18432v²+4096v³),
    v³(27648−11880v+8100v²−3375v³),
    v⁴(−312+36v−v²),

respectively. In particular the upper branch has zero v³ coefficient and v⁴ coefficient 13/3456 in λ_2. Indeed the unscaled residual at order v⁴ is −13/576 and p'_0(3)=6. For 0≤v≤1/100, the true roots and approximants x_j/24 lie within 1/4 of their respective a_j: the former by the symmetric eigenvalue perturbation bound with ||C||=sqrt(2), the latter by the displayed coefficients. On each such interval, |p_v'|>1: on the first interval the minimum is at 1/4 and is at least 19/16−1/50; on the second interval p'_v≤−21/16; on the third interval p'_v≥6−5/2−1/50. The residuals divided by 24³ have absolute values bounded by 4v³, 4v³ and v⁴/40, respectively. The mean-value theorem gives those same absolute error bounds on the corresponding unscaled roots. The replay verifies exact sign brackets on 512 nonzero v-values; this check is neither used in the limit proof nor presented as a substitute for it.

## Joint weak convergence

Let Φ_k(v)=Σ_j k_j(λ_j(v)-a_j). Test the joint distribution against h(X)exp(i k·Θ), with h smooth and compactly supported. Gaussian tails allow approximation of arbitrary bounded continuous joint tests: the X marginal is fixed and tight, and on each compact X interval finite sums of products of continuous X-tests and torus characters are uniformly dense. Smooth compactly supported X-tests suffice by ordinary uniform or Gaussian-L¹ approximation. The trace character is exactly handled because the angle sum is identically zero.

In case 1, on each fixed X interval, tΦ_k(σ²X²)→s(k·β)X² uniformly by the analytic Taylor expansion. This gives the first assertion.

For case 2, if k annihilates H, then k·β=0 and tΦ_k(σ²X²)→τ(k·Γ)X⁴ uniformly on each fixed X interval, since tσ⁶=(tσ⁴)σ²→0. The limit agrees with the stated distribution. If k does not annihilate H, averaging exp(i k·(-2V,V,V)) over V gives zero. The corresponding Fourier integral for Θ tends to zero by the exact-phase argument below with m=1 and tσ²→∞. This argument permits arbitrary bounded τ and needs no independence claim at finite σ.

For case 3 every nontrivial torus character has a first nonzero Taylor coefficient either at m=1 (quadratic in X) or m=2 (quartic in X). Write Φ_k(v)=v^m L_k(v) with L_k analytic near 0 and L_k(0)=b_k≠0. The exact normalized phase

    Q_σ(x)=Φ_k(σ² x²)/σ^(2m)=x^(2m)L_k(σ² x²)

converges in C² on every fixed compact real x interval to b_k x^(2m). Let R enclose supp(h), and fix δ>0. On each of [-R,-δ] and [δ,R], Q'_σ is bounded away from zero and Q''_σ is bounded uniformly when σ is small. Put L=tσ^(2m); integration by parts against amplitude h(x)exp(-x²/2)/sqrt(2π) on these two intervals bounds the integral by a constant depending on h,R,δ,k times 1/L. Here L→∞ for both m=1 and m=2. The integral omitted on |x|<δ has magnitude at most 2δ||h||∞/sqrt(2π). Taking σ→0 then δ→0 gives a zero limit. This uses the exact phase, not a truncation of tΦ_k, so no upper bound on tσ⁶ or any higher scale is needed. The vanishing nontrivial Fourier coefficients prove case 3 and, with m=1, complete case 2.

## An observable diagonal-entry contrast and its cusp

On fixed compact X sets, the spectral projectors P_j(v,X) of M tend to the coordinate projectors, by the polynomial spectral-projector formula and separation of the a_j. Therefore (U_jj−exp(itλ_j)) tends to zero uniformly on the compact X sets and uniformly in all t, since all spectral phase factors have modulus one. Gaussian tails give convergence in probability of this difference for any choice of t. The actual matrix-entry observable

    exp(it(a_2-a_1)) U_11 conjugate(U_22)

therefore differs by o_P(1) from exp(i(Θ_1−Θ_2)). (Indices are 0,1,2.) In case 2 let R denote the limiting negative angle of this observable, modulo 2π oriented in [0,2π). Then R is (cτX⁴) mod 2π. For τ>0, put w=cτ. For y>0 the density of wX⁴, by the two inverse branches x=±(y/w)^(1/4), is

    g_w(y) = w^(-1/4)/(2 sqrt(2π)) * y^(-3/4) * exp[-sqrt(y/w)/2].

Consequently the density of R at 0<r<2π is Σ_{j≥0}g_w(r+2πj). The j≥1 sum is bounded uniformly for 0≤r≤2π by inverse powers times exp(-constant*sqrt(j)), so the full density is asymptotic to w^(-1/4)r^(-3/4)/(2 sqrt(2π)) as r→0+, and has a finite one-sided limit at 2π−. It is a nonuniform one-sided power cusp, unlike the earlier fixed-noise logarithmic singularity for a different observable. It also shows why making tσ² large alone does not make the trace torus uniform.

One can quantify how this crossover law approaches its Haar quotient. For any fixed n≠0, as τ→∞, its n-th characteristic coefficient is asymptotic to

    ΓEuler(1/4) exp(i sign(n)π/8) / [2 sqrt(2π) (|n|cτ)^(1/4)].

For n>0, substitute u=(ncτ)^(1/4)x in the Gaussian Fourier integral over x≥0 and use symmetry. After multiplying by (ncτ)^(1/4), the integral is 2/sqrt(2π) times ∫_0^∞ exp(iu⁴) exp(-u²/(2 sqrt(ncτ))) du. The integrals over u≥R are uniformly O(R^-3), by one integration by parts and monotonicity of the damping factor. The improper limiting integral is ΓEuler(1/4) exp(iπ/8)/4, by u⁴ substitution and the Laplace integral with positive real damping then tending to zero. For n<0 take complex conjugates. This is the τ→∞ asymptotic of the crossover law itself; it is not claimed as a uniform expansion of the original finite-σ law over every joint sequence.

## Off-diagonal formulas in the concrete path

For A=1,B=2,q=1/2, set z_j=exp(itλ_j(σ²X²)). In probability, uniformly over the choice of t,

    σ^(-1) U_01 - X(z_1-z_0) → 0,
    σ^(-1) U_12 - X(z_2-z_1)/2 → 0,
    σ^(-2) U_02 - X²(z_0/3-z_1/2+z_2/6) → 0.

Indeed P_j=(M−λ_l I)(M−λ_m I)/[(λ_j−λ_l)(λ_j−λ_m)], where l,m are the other indices. For pair (0,2) the numerator is exactly σ²X², since M_02=0 and (M²)_02=σ²X². For each adjacent pair (r,s) the numerator is σX(λ_j−a_h), with h the omitted index, by the trace identity. The denominators tend to 3,-2,6, respectively. The approximation is uniform on compact X intervals and extends in probability by tails. To infer a fixed limiting law for these raw baselines rather than for the contrast, one must also fix a convergent subsequence of the deterministic torus baselines exp(it a_j).
