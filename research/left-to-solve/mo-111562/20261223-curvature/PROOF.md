# Bounded-noise Fisher tradeoff: chord curvature, cusp rates and extremizers

Original queue #50, [MO111562](https://mathoverflow.net/questions/111562/worst-case-error-and-cramer-rao-lower-bound-is-there-any-mathematical-relatio).
Wider / Dot + GPT-6.2 Sol (max). Paper theorem with exact auxiliary algebra and replay. Previous [personal #334](https://github.com/science-prince/ai-math-research-2026/pull/334) proved the unconstrained longest-chord optimum. We quantify how it is approached when transverse Fisher information is limited. No priority or official acceptance claim.

## Result

Let \(K\subset\mathbb R^{d+1}\), \(d\ge1\), be a compact convex body with interior. Use orthonormal coordinates \((z,t)\) with scalar location direction \(t\), so the observation is \(Y=\theta e_t+W\). Write the chord at \(z\) as \([a(z),b(z)]\), its length as \(l(z)\), and \(V(z)=4\pi^2/l(z)^2\) (infinity for zero length). Assume that the longest chord is unique, at an interior projection point translated to \(z=0\), with \(a,b\) locally Lipschitz there. Suppose
\[
 V(z)=V_0+W_p(z)+o(|z|^p),\qquad V_0=4\pi^2/l(0)^2,
\]
where \(p>0\) and \(W_p\) is continuous, positive off zero and homogeneous of degree \(p\). The symbol \(W_p\) denotes a potential, not the noise random vector \(W\).

For nonnegative unit \(L^2\) square root \(\phi\in H_0^1(\operatorname{int}K)\), zero extended, set
\[
 D(\phi)=4\|\partial_t\phi\|_2^2,\qquad T(\phi)=4\|\nabla_z\phi\|_2^2,\qquad
 D_B=\inf_{T(\phi)\le B}D(\phi).
\]
For sufficiently large \(B\) this infimum is attained. Define \(E_p\) as the lowest variational energy of \(-\Delta+W_p\) on \(\mathbb R^d\), with the usual finite form domain. Then
\[
 \boxed{D_B=V_0+\mu_p B^{-p/2}+o(B^{-p/2}),\qquad
   \mu_p=\frac{2E_p}{p+2}\left(\frac{4pE_p}{p+2}\right)^{p/2}.}
\]
The scalar Cramér–Rao **variance lower bound**, not an assertion of actual estimator risk, has constrained supremum \(D_B^{-1}=V_0^{-1}-V_0^{-2}\mu_p B^{-p/2}+o(B^{-p/2})\). The scalar location derivative has been normalized to unit length; scaling it scales Fisher by its squared length.

When \(V\) has positive definite Hessian \(2A\) at its minimum, \(p=2\) and \(\mu_2=(\operatorname{tr}\sqrt A)^2\). For a radius-\(R\) ball, \(\mu_2=\pi^2 d^2/R^4\), and in fact \(D_B\ge \pi^2/R^2+\pi^2d^2/(R^4 B)\) whenever feasible. In contrast, a diagonal chord of the square \([-a,a]^2\) has \(p=1\), a strictly slower \(B^{-1/2}\) approach. Its explicit coefficient is given below.

## 1. Reduction and compactness

For almost every \(z\), zero extension and one-dimensional Sobolev slicing identify \(\phi(z,\cdot)\) with an \(H_0^1(a(z),b(z))\) function. The norm on a transverse slice
\[
 u(z)=\|\phi(z,\cdot)\|_{L^2(dt)}
\]
is in \(H^1(\mathbb R^d)\), with \(\|u\|=1\) and \(\|\nabla u\|_2^2\le T(\phi)/4\). For detail, smooth approximation of the Hilbert-valued map \(z\mapsto\phi(z,\cdot)\) gives the gradient estimate for \((\|\phi(z,\cdot)\|^2+\varepsilon^2)^{1/2}-\varepsilon\) by Cauchy–Schwarz; weak semicontinuity then gives the estimate for the norm, with strong \(L^2\) convergence because the norm is 1-Lipschitz. The interval Dirichlet ground state yields
\[
 D(\phi)\ge\int V(z)u(z)^2\,dz .
\]
These reductions are the regular Fisher square-root and chord mechanism of #334, applied without a directional supremum. Densities in this class are differentiable in quadratic mean for translations, as established there. Direct weak compactness in \(H^1_0\) and compact \(L^2\) embedding on this bounded domain give attainment whenever a finite competitor exists: a minimizing sequence has bounded transverse and longitudinal energies, stays nonnegative in the \(L^2\) limit, and both energies are weakly lower semicontinuous.

The chord length is upper semicontinuous on the compact projection: take convergent subsequences of endpoints in \(K\). The unique maximum therefore gives a uniform positive gap in \(V-V_0\) away from any fixed neighborhood of zero. On a small ball the homogeneous expansion, compact unit sphere and positivity imply \(V-V_0\ge c|z|^p\). Increasing the domain of this bound by reducing \(c>0\) gives it throughout the bounded projection (at infinity-valued points \(u=0\) a.e.). Thus directional excess controls transverse \(p\)th moment.

Put \(F_B(x)=B^{-d/4}u(x/\sqrt B)\). If \(T\le B\), its norm is one and its kinetic energy is at most \(1/4\). If \(B^{p/2}(D-V_0)\) remains bounded, its \(p\)th moments are uniformly bounded. Local Rellich compactness plus the estimate outside radius \(R\) by \(O(R^{-p})\) give strong \(L^2\) compactness and weak \(H^1\) compactness. Along any convergent subsequence with limit \(F\), the scaled potentials converge uniformly on every fixed ball to \(W_p\). Therefore
\[
 \liminf B^{p/2}(D(\phi)-V_0)\ \ge\ \int W_p(x) F(x)^2\,dx\ \ge\ \widehat\mu_p,
 \quad
 \widehat\mu_p=\inf_{\|F\|=1,\;\|\nabla F\|^2\le1/4}\int W_p F^2 .
\]
To see the first inequality, drop the nonnegative contributions outside the ball, take the limit on it using strong \(L^2\), and increase the radius. This proof does not require a global second derivative bound or differentiating a moving-domain eigenfunction to obtain the lower bound.

## 2. Sharp upper bound by moving chord ground states

Nonnegative smooth compactly supported \(F\) with \(\|F\|=1\) and kinetic strictly less than \(1/4\) suffice to approximate \(\widehat\mu_p\). Indeed dilate slightly to create slack, apply smooth cutoffs tending to one, mollify on the resulting compact set, and normalize. Weighted \(L^2\) convergence for the cutoffs follows from finite moment and continuity of the potential. The absolute value map does not raise kinetic energy.

Choose one such \(F\), put \(u_B(z)=B^{d/4}F(\sqrt B z)\), and on the chord take
\[
 v_z(t)=\sqrt{2/l(z)}\sin\bigl(\pi(t-a(z))/l(z)\bigr),\qquad
 \phi_B(z,t)=u_B(z)v_z(t),
\]
where \(v_z=0\) off the interval. For large \(B\) the transverse support lies in a fixed small ball of Lipschitz endpoints and positive length. On each compact transverse subball, \(z\mapsto v_z\) has uniformly bounded weak \(L^2(dt)\) derivatives: differentiate the amplitude and affine interval argument, and use zero endpoint values to avoid boundary distribution terms. Also \(\langle v_z,\nabla_z v_z\rangle=0\) a.e. by differentiating the unit norm. The product is in \(H_0^1(\operatorname{int}K)\): approximate the unit-interval sine in \(H_0^1(0,1)\) by compact-support smooth functions and use the locally bi-Lipschitz affine-in-\(t\) strip map. Each transformed product has interior compact support and belongs to \(H^1\), hence is approximable by inner mollification. The graph faces over projection-interior points have interior chord points, by the supporting-plane argument of #334.

Consequently \(D(\phi_B)=\int V u_B^2\) exactly and
\[
 T(\phi_B)=4B\|\nabla F\|_2^2+
        4\int u_B(z)^2\|\nabla_z v_z\|_{L^2(dt)}^2\,dz
       \ \le\ 4B\|\nabla F\|_2^2+O(1)\ \le B
\]
eventually. Uniform local expansion on the rescaled compact support gives \(B^{p/2}(D(\phi_B)-V_0)\to\int W_p F^2\). Taking the infimum over these \(F\) proves the upper bound and feasibility.

## 3. Constant, and rigidity of all asymptotically extremal shapes

The form energy \(K(F)+P(F)=\|\nabla F\|^2+\int W_pF^2\) attains its infimum \(E_p\) by the same tightness and local compactness argument. A normalized minimizer has \(K,P>0\). Dilation \(F_a(x)=a^{d/2}F(ax)\) gives energy \(a^2K+a^{-p}P\). Differentiating at \(a=1\) for an energy minimizer gives \(2K=pP\), so \(K=pE_p/(p+2)\) and \(P=2E_p/(p+2)\). Dilation to \(K=1/4\) yields moment equal to the displayed \(\mu_p\). Conversely for any feasible \(F\) with finite \(P\), dilate it to the scale with \(2K_a=pP_a\). Its energy is at least \(E_p\), so its new potential is at least \(2E_p/(p+2)\). The product \(K^{p/2}P\) is scale invariant; in the balanced scale it is \((p/2)^{p/2}P_a^{1+p/2}\). The constraint \(K\le1/4\) yields \(P\ge \mu_p\). Hence \(\widehat\mu_p=\mu_p\), and every minimizer of \(\widehat\mu_p\) saturates the kinetic budget, since a further dilation lowers \(P>0\) if \(K<1/4\).

If \(B^{p/2}(D(\phi_B)-V_0)\to\mu_p\) with \(T\le B\), every subsequence of \(F_B\) has a further subsequence converging in \(H^1\) to some nonnegative constrained model minimizer: the compactness proof gives the limit and its kinetic saturation, and weak convergence plus the norm bounds then yields strong \(H^1\). A more precise longitudinal conclusion follows from the second interval eigenvalue. Put \(b_z=\langle\phi(z,\cdot),v_z\rangle\ge0\). Uniformly in \(z\) with \(l(z)>0\),
\[
 4\|\partial_t\phi(z,\cdot)\|^2-V(z)u(z)^2\ge3V_0(u(z)^2-b_z^2),\qquad
 \|\phi(z,\cdot)-u(z)v_z\|^2\le2(u(z)^2-b_z^2).
\]
The estimates use the interval sine series and \(2u(u-b_z)\le2(u^2-b_z^2)\). Both \(D-V_0\) and \(\int (V-V_0)u^2\) have the same leading asymptotic for an extremal sequence by the lower-limit proof, so this total squared \(L^2\) difference is \(o(B^{-p/2})\). In rescaled coordinates, along every convergent subsequence the joint square roots converge in \(L^2\) to \(F(x)v_0(t)\): on a fixed ball the endpoint parameters, and hence their zero-extended normalized sines, converge uniformly in \(L^2(dt)\); the transverse tails are tight. This implies total variation convergence of the corresponding probabilities.

## 4. Examples, including an explicit non-Gaussian rate

**Quadratic case.** Put \(H=\sqrt A\) and \(S=\operatorname{tr}H\). Integration by parts against the vector field \(Hx\) gives \(S\|F\|^2=-2\langle HxF,\nabla F\rangle\); use cutoffs then weighted \(H^1\) approximation if necessary. Cauchy–Schwarz gives \(4KP\ge S^2\). Among normalized functions with \(K\le1/4\), equality is possible and forces \(\nabla F=-HxF/(2S)\). Multiplication by the integrating factor in the distributional equation makes \(F\exp(x^THx/(4S))\) locally constant, so the sole nonnegative minimizer is
\[
 F(x)=C\exp[-x^THx/(4S)].
\]
Thus the entire sequence of asymptotically extremal rescaled transverse square roots converges in \(H^1\), and joint probabilities converge in total variation to this Gaussian density (covariance \(S H^{-1}\)) times the longest-chord squared-sine density. For a ball \(V=\pi^2/(R^2-|z|^2)\), the potential difference is globally at least \(\pi^2 |z|^2/R^4\), giving also the finite-budget bound in the Result.

**Square along a diagonal.** Write \(R=\sqrt2 a\); the chord is \(|t|\le R-|z|\), so \(V=\pi^2/(R-|z|)^2\), \(W_1(z)=w|z|\) with \(w=2\pi^2/R^3\). In one dimension the ground energy of \(-d^2/dx^2+|x|\) is \(e_1\), the smallest positive number with \(\operatorname{Ai}'(-e_1)=0\). For detail, the form minimizer solves the differential equation weakly, so is \(C^1\) and solves on each half-line. The only \(L^2\) solution on the positive half-line is a multiple of \(\operatorname{Ai}(x-E)\), by the Airy equation's asymptotic basis. One may symmetrize a nonnegative ground-state eigenfunction by adding its reflection: the linear equation, nonzero positivity and even potential give a nonzero even ground-state eigenfunction. Its derivative is zero at 0, so its energy meets the displayed root condition. Conversely the even reflection of the Airy function at the least such root is in the form domain with that Rayleigh quotient, so indeed realizes the minimum. See [DLMF Airy §9.2](https://dlmf.nist.gov/9.2), [§9.7](https://dlmf.nist.gov/9.7), [§9.9](https://dlmf.nist.gov/9.9). Scaling gives \(E_1=w^{2/3}e_1\), hence \(\mu_1=4 w e_1^{3/2}/(3\sqrt3)\). This is not the same as a quadratic perturbation around a smooth center. Both examples use a scalar location submodel, not the inverse Fisher block with unknown transverse nuisance parameters.

## Verification boundary

The continuum theorem, Sobolev compactness, Airy value and convergence are paper claims. Lean checks auxiliary rational identities for local ball/square potentials, the quadratic completion, and polynomial scale relations for \(p=1,2\); no material part of the continuum analysis is claimed kernel-formalized. Independent exact replay checks finite instance algebra and a discrete integration-by-parts identity; it is not a proof of the asymptotics or official validation.

