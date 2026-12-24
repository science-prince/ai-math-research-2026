# Gaussian-pilot MMSE at low SNR: the divergent series, its sharp error, and its Borel sum

**Original queue #52, MathOverflow 146164. Personal-stage result, fixed finite dimension.** The independently merged official walk/truncation theorem [#174098](https://github.com/lefttosolve2/open-math-agents/pull/174098) is a different, convergent expansion at fixed noise, and is credited. The previous [personal #325](https://github.com/science-prince/ai-math-research-2026/pull/325) studies AR(1) and high SNR and does not give the tail or low-SNR statements below. See SOURCES.md for source/target comparison. No literature-wide priority, new official acceptance, or interchange with the infinite-dimensional limit is claimed.

## 1. Statement

Fix \(d\ge1\). Let \(B\) be a complex Hermitian positive semidefinite \(d\times d\) matrix with \(B_{ii}=1\) and \(|B_{ij}|<1\) for \(i\ne j\); \(B\) need not be invertible. Let \(r\in\mathbb C^d\) be nonzero. In the original estimation model the block matrix with top left \(1\), cross vector \(r\), and bottom-right block \(B\) is positive semidefinite. The identities below actually apply without that last assumption; it is only needed for the MMSE interpretation.

Let \(T_i\) be independent gamma variables of common shape \(\alpha>0\), rate 1:
\(f(t)=t^{\alpha-1}e^{-t}/\Gamma(\alpha)\). The original unit-mean complex Gaussian pilots have \(\alpha=1\), because \(T_i=|X_{ii}|^2\). Put
\[
 D=\operatorname{diag}(\sqrt{T_i}),\quad M=DBD,\quad v=Dr,\quad
 R(s)=1-s\,\mathbb E[v^*(I+sM)^{-1}v],\qquad s=\lambda^{-1}>0.
\]
Indeed the diagonal unitary phases of \(X\) cancel. For \(\alpha\ne1\) the gamma variables are at rate one (their mean is \(\alpha\), not one). Define the positive finite measure \(\nu=\mathbb E[v^*E_M(\cdot)v]\) from the spectral resolution \(E_M\), and \(\mu_k=\int x^k\,d\nu(x)=\mathbb E[v^*M^kv]\). Then the density on \(x>0\) has
\[
 f_\nu(x)=C_\alpha x^\alpha e^{-x}(1+O(x^{-1})),\qquad
 C_\alpha=\frac1{\Gamma(\alpha)}
 \sum_{i=1}^d |r_i|^2\prod_{j\ne i}(1-|B_{ij}|^2)^{-\alpha}>0.
 \tag{1}
\]
In particular \(\nu([x,\infty))\sim C_\alpha x^\alpha e^{-x}\) and
\(\mu_k=C_\alpha\Gamma(k+\alpha+1)(1+O(k^{-1}))\).

Let \(R_N(s)=1+\sum_{k=0}^{N-1}(-1)^{k+1}\mu_k s^{k+1}\), containing exactly \(N\) nonconstant terms, including \(N=0\). The series is a \(C^\infty\) right asymptotic expansion with zero Taylor radius. For \(N\ge0\) its **actual signed remainder** is
\[
 R(s)-R_N(s)=(-1)^{N+1}s^{N+1}\int\frac{x^N}{1+sx}\,d\nu(x).
 \tag{2}
\]
The error signs alternate starting with \(R(s)-R_0(s)<0\); ties in absolute error at neighboring truncations are not excluded. For any minimizing integer \(N_*(s)\) for the absolute error:
\[
 \left|N_*(s)-(s^{-1}-\alpha)\right|\le \tfrac12+o(1),\qquad
 \min_{N\ge0}|R(s)-R_N(s)|
 \sim C_\alpha\sqrt{\pi/2}\;s^{1/2-\alpha}e^{-1/s}.
 \tag{3}
\]
This is *one half* of the least-first-omitted-term equivalent, not the least term itself. This sharp absolute-error equivalent also holds for any \(N=s^{-1}+O(1)\). When \(s^{-1}-\alpha\) stays away from half-integers, the minimizing \(N\) is eventually its nearest integer.

The ordinary Borel transform of the gain \(1-R\) has radius 1, continues to \(\Re u>-1\), and
\[
 -\mathcal B(-t)\sim C_\alpha\Gamma(\alpha)(1-t)^{-\alpha}\quad(t\uparrow1),\qquad
 1-R(s)=\int_0^\infty e^{-z}\mathcal B(sz)\,dz.
 \tag{4}
\]
With \(r=0\) the risk is exactly 1, the entire expansion is zero beyond the constant, the error is identically zero, and there is neither a positive tail constant nor a selected truncation index.

## 2. Radial separation and the density

Write \(S=\sum_i T_i\), \(P_i=T_i/S\). For \(d\ge2\), changing variables from \(T\) to \((S,P)\) has Jacobian \(S^{d-1}\), so \(S\) is gamma of shape \(d\alpha\), independent of \(P\). The latter has density \(\Gamma(d\alpha)\prod p_i^{\alpha-1}/\Gamma(\alpha)^d\) in the coordinates omitting any one of the \(p_i\), on \(\sum p_i=1\), \(p_i>0\). Put
\[
 M(p)=\operatorname{diag}(\sqrt p)B\operatorname{diag}(\sqrt p),\qquad
 v(p)=\operatorname{diag}(\sqrt p)r.
\]
Then the random matrix and vector are \(S M(p)\) and \(\sqrt S\,v(p)\). In each spectral subspace of \(M(p)\) let \(a\ge0\) be its eigenvalue and \(w=v(p)^*E_a v(p)\) its weight (use the entire projection when eigenvalues coincide). The trace is 1, so \(a\le1\). Positive eigenvalues contribute conditional densities for \(x=Sa\) weighted by \(S w\); integrating \(S\) gives
\[
 f_\nu(x)=\frac{x^{d\alpha}}{\Gamma(\alpha)^d}
 \int_{\sum p=1}\prod_i p_i^{\alpha-1}
 \sum_{a>0} w\,a^{-d\alpha-1}e^{-x/a}\,dp. \tag{5}
\]
The formula uses nonnegative integration and includes multiplicities by the projection weights. A possible atom at zero is separate and has no effect on the tail. If the covariance block is PSD, \(r\in\operatorname{range}B\): for a vector \(y\in\ker B\), positivity of the two-dimensional quadratic form on \((z,y)\), for all \(z\), forces \(r^*y=0\). Since \(D\) is invertible almost surely, \(v\) then lies in \(\operatorname{range}(DBD)\) and there is no atom at zero. In all cases \(\mu_0=\alpha\|r\|^2\) and all moments are finite, since the eigenvalues of \(M\) are at most \(S\) and \(\|v\|^2\le S\|r\|^2\). For \(d=1\), directly \(M=T_1\), \(\nu(dx)=|r_1|^2x^\alpha e^{-x}dx/\Gamma(\alpha)\), and the rest follows from the same scalar arguments.

To analyze (5), define \(a_{ij}=1-|B_{ij}|^2>0\). For \(p\) not a simplex vertex,
\[
 1-\operatorname{tr}(M(p)^2)=2\sum_{i<j} a_{ij}p_i p_j>0.
\]
Thus the top eigenvalue is strictly \(<1\) except at vertices. Outside any fixed union of small vertex neighborhoods it is at most \(1-\eta\) for some \(\eta>0\), by continuity and compactness. For large \(x\), the function \(a^{-d\alpha-1}e^{-x/a}\) is increasing in \(0<a\le1-\eta\) (differentiate the logarithm), so that region contributes at most a constant times \(x^{d\alpha}e^{-x/(1-\eta)}\), using \(\sum_a w=\|v(p)\|^2\le\|r\|^2\) and integrability of the Dirichlet weight. This bound is valid with any multiplicity or singularity.

### The vertex perturbation, with quantitative error

Near vertex \(i\) put \(q_j=p_j\) for \(j\ne i\), \(\epsilon=\sum q_j\), \(p_i=1-\epsilon\). Write the matrix in block form with top-left \(1-\epsilon\), off-diagonal vector \(c\), spectator block \(A\). Then \(A\succeq0\), \(\|A\|\le\operatorname{tr}A=\epsilon\), and
\[
 \|c\|^2=(1-\epsilon)\sum_{j\ne i}|B_{ji}|^2 q_j\le \epsilon.
\]
The top eigenvalue \(a\) satisfies \(1-\epsilon\le a\le1\), and all the other eigenvalues are at most \(\epsilon\) since their sum is \(1-a\). Hence \(a\) is simple for \(\epsilon<1/2\). Its Schur equation and eigenvector are
\[
 a=1-\epsilon+c^*(aI-A)^{-1}c,\qquad
 u=\frac{(1,(aI-A)^{-1}c)}{\sqrt{1+\|(aI-A)^{-1}c\|^2}}.
\]
The first component is nonzero since \(a>\|A\|\). The resolvent has
\(\|(aI-A)^{-1}-I\|\le 2\epsilon/(1-2\epsilon)\) from
\((aI-A)^{-1}(I-aI+A)\). Thus
\[
 a=1-\sum_{j\ne i}a_{ij}q_j+O(\epsilon^2),\qquad
 a^{-1}-1=\sum_{j\ne i}a_{ij}q_j+O(\epsilon^2).
 \tag{6}
\]
The estimate is uniform in that neighborhood, not a directional derivative restricted to a ray. For example the error in the first formula is at most \(5\epsilon^2\) for \(\epsilon\le1/4\). Also \(u_\perp=O(\sqrt\epsilon)\), \(u_i=1+O(\epsilon)\), and \(v(p)_\perp=O(\sqrt\epsilon)\); therefore \(u^*v(p)=r_i+O(\epsilon)\) and \(w=|r_i|^2+O(\epsilon)\) with uniform constants for fixed \(r\), including \(r_i=0\). By the previous exponential argument, the small eigenvalues in each vertex neighborhood have exponentially negligible total density.

Choose a small fixed radius \(\epsilon<\epsilon_0\) so both \(\phi(q)=a^{-1}-1\) and \(\psi(q)=\sum a_{ij}q_j\) are at least \(c_0\epsilon\) for some \(c_0>0\), using (6). Factor \(e^{-x}\) in (5). The amplitude other than \(\prod_{j\ne i}q_j^{\alpha-1}\) is
\(w\,a^{-d\alpha-1}(1-\epsilon)^{\alpha-1}=|r_i|^2+O(\epsilon)\).
On putting \(y_j=xq_j\), the integral contributes \(x^{-(d-1)\alpha}\) times an integral over \(\sum y_j<x\epsilon_0\). The exponential replacement error is bounded by
\[
 |e^{-x\phi(q)}-e^{-x\psi(q)}|
 \le x|\phi(q)-\psi(q)|e^{-x\min(\phi,\psi)}
 \le \frac{C}{x}\big(\textstyle\sum y_j\big)^2 e^{-c_0\sum y_j}.
\]
The amplitude replacement gives an error bounded by \(C(\sum y_j)e^{-c_0\sum y_j}/x\). Both bounds are integrable against \(\prod y_j^{\alpha-1}dy\) for every \(\alpha>0\); extending the leading integral to the entire orthant has exponentially small error. The leading integral is
\[
 |r_i|^2\prod_{j\ne i}
   \int_0^\infty y^{\alpha-1}e^{-a_{ij}y}\,dy
 = |r_i|^2\Gamma(\alpha)^{d-1}\prod_{j\ne i}a_{ij}^{-\alpha}.
\]
Summing disjoint vertex regions and reinstating the prefactor in (5) proves (1) with absolute error \(O(x^{\alpha-1}e^{-x})\), hence relative \(O(1/x)\) because \(C_\alpha>0\). The density tail gives the tail mass by integration (substitute \(u=x+t\)). To extract the moments, integrate its \(O(1/x)\) term against \(x^{k+\alpha}e^{-x}\) on \(x\ge X_0\). Its bound is \(O(\Gamma(k+\alpha))\); the mass on \([0,X_0]\) gives at most \(\mu_0 X_0^k\), negligible compared with \(\Gamma(k+\alpha+1)\). This proves the stated moment equivalent without exchanging limits in \(d\).

**Degenerate contrast.** If all pilot directions are parallel, \(B=bb^*\) with \(|b_i|=1\), and the covariance block is PSD, then \(r=c b\). Now \(M\) has one eigenvalue \(S\), with weight \(|c|^2 S\); the density is *exactly* \(|c|^2x^{d\alpha}e^{-x}/\Gamma(d\alpha)\). For \(d>1,c\ne0\) this changes the polynomial exponent in (1) and (3): use \(d\alpha\) and \(|c|^2/\Gamma(d\alpha)\) in the scalar conclusions. This explains why letting \(|B_{ij}|\) reach one is not an innocuous limit. A general mixture of parallel classes is not asserted here.

## 3. Signed error and optimizing an integer truncation

The scalar finite geometric identity applied to \(s/(1+sx)\) gives (2), valid also for \(N=0\) and a zero atom (\(x^0=1\)). The ratio of the absolute error to the first omitted term \(s^{N+1}\mu_N\) is
\[
 G_{N,s}=\int(1+sx)^{-1}\,\frac{x^N\,d\nu(x)}{\mu_N}.
\]
The moment equivalent shows \(x/N\to1\) in \(L^2\) under the probability measure in this display, through \(\mu_{N+1}/(N\mu_N)\to1\) and \(\mu_{N+2}/(N^2\mu_N)\to1\). Thus if \(sN\to c>0\), then \(G_{N,s}\to1/(1+c)\). At fixed \(N\), the same remainder gives the Poincaré expansion to all orders. Differentiating \(s/(1+sx)\) on \(s\ge0\) from the right is justified by the integrable bound \(n!x^{n-1}\) for the \(n\)-th derivative, \(n\ge1\). The resulting Taylor coefficients have zero radius of convergence by the factorial equivalent.

Set \(e_N=|R(s)-R_N(s)|\); this is strictly positive for \(r\ne0\). It is log-convex in the integer index: by Cauchy–Schwarz for the nonnegative measure \(d\nu/(1+sx)\), \(e_{N+1}^2\le e_Ne_{N+2}\). For fixed \(s>0\) it tends to infinity as \(N\to\infty\) by taking an interval with \(x>1/s\), positive \(\nu\)-mass from (1), in (2). Hence the minimum is attained. If \(N\sim c/s\), then
\[
 \frac{e_{N+1}}{e_N}
 =s\,\frac{\mu_{N+1}}{\mu_N}\,\frac{G_{N+1,s}}{G_{N,s}}\longrightarrow c.
\]
The ratio's monotonicity puts every minimizing integer between \((1-\delta)/s+O(1)\) and \((1+\delta)/s+O(1)\) for each fixed \(0<\delta<1\); in particular \(sN_*\to1\).

To refine the index to one lattice unit, let \(a=N+\alpha+1\), \(g_s(x)=(1+sx)^{-1}\), and \(Y\sim\Gamma(a,1)\). In the regime \(sN\to1\), \(\mathbb E g_s(Y)\to1/2\). Integration by parts in the gamma density, with vanishing boundary terms, gives the mean \(\bar y\) under the gamma probability tilted by \(g_s\) as
\[
 \bar y=a+\frac{\mathbb E[Yg_s'(Y)]}{\mathbb E[g_s(Y)]}
       =a-\tfrac12+o(1).
\]
In the last step \(sY\to1\) in probability (gamma mean and variance), and \(Yg_s'(Y)=-sY/(1+sY)^2\) is bounded with limit \(-1/4\) in expectation. The tilted gamma variance around \(a\) is \(O(N)\) because \(g_s\le1\) and its expectation is bounded below. Replacing \(C_\alpha x^\alpha e^{-x}\) by \(f_\nu(x)\) in \(x^N g_s(x) f_\nu(x)\) changes the resulting mean by \(o(1)\), not just \(o(N)\): on \(x\ge N/2\) the relative error is \(O(1/N)\), so its effect on a mean centered at \(\bar y\) is \(O(N^{-1/2})\) by the tilted variance bound. On \(X_0\le x<N/2\) it is bounded and gamma lower-tail mass is at most \(e^{N/2}2^{-a}\) before tilting, by Markov applied to \(e^{-Y}\). On \([0,X_0]\), the actual spectral contribution after normalization is \(O((N+1)X_0^{N+1}/\Gamma(a))=o(1)\) to the centered first moment, and the gamma contribution is likewise negligible. The normalized denominator changes by \(o(1)\); a zero atom drops out for \(N\ge1\). This justifies
\[
 \frac{e_{N+1}}{s e_N}=N+\alpha+\tfrac12+o(1)\quad(sN\to1).
\]
For \(N=N_*\), the two neighboring ratios \(e_{N+1}/e_N\ge1\) and \(e_N/e_{N-1}\le1\) give the interval in (3), with no assumed strict tie-breaking. Finally, when \(N=s^{-1}+O(1)\), Stirling's formula yields
\[
 s^{N+1}\Gamma(N+\alpha+1)\sim \sqrt{2\pi}\,s^{1/2-\alpha}e^{-1/s}.
\]
Together with (1) and \(G_{N,s}\to1/2\) this proves the sharp error in (3). Applying the same adjacent-ratio argument to \(\mu_Ns^{N+1}\) using the moment equivalent shows its minimizing index has \(sN\to1\). Its minimum has the same leading scale as at \(N\) nearest \(s^{-1}\): compare from below with the explicit gamma sequence \(s^{N+1}\Gamma(N+\alpha+1)\), whose consecutive ratio is \(s(N+\alpha+1)\) and minimizer is \(s^{-1}+O(1)\). Hence the asymptotic half-factor also holds relative to the globally least omitted term.

## 4. Exact Borel integral and its first singularity

For \(|u|<1\) the ordinary Borel transform of \(1-R\) equals
\[
 \mathcal B(u)=\sum_{k\ge0}\frac{(-1)^k\mu_k u^{k+1}}{(k+1)!}
              =\int\frac{1-e^{-u x}}{x}\,d\nu(x),
 \tag{7}
\]
where the integrand at \(x=0\) is \(u\). Exchange of series and integration follows from (1) and the bound from \(e^{|u|x}\). The integral defines an analytic continuation to \(\Re u>-1\): compact subsets have a uniformly integrable derivative bound from the exponential density tail, while the integrand is regular at zero. For \(u=-t\), \(t\uparrow1\), the positive integral \(-\mathcal B(-t)\) is asymptotic to
\(C_\alpha\int_0^\infty x^{\alpha-1}e^{-(1-t)x}dx\), since the omitted small-\(x\) portion is bounded and the tail factor approaches 1. This gives (4) and the actual singularity at radius 1. Finally the integrands are nonnegative for \(u=sz\), \(s,z>0\), so Tonelli applies:
\[
 \int_0^\infty e^{-z}\mathcal B(sz)dz
   =\int\frac{1-(1+sx)^{-1}}{x}\,d\nu(x)
   =\int\frac{s}{1+sx}\,d\nu(x)=1-R(s).
\]
This neither asserts a convergent Taylor series nor contradicts the independent convergent method in official #174098.

## 5. Exact example and validation scope

For \(B_{12}=\pm1/2,\ r=(1/3,1/4)\), and the original \(\alpha=1\), the two models have the same \(C_1=25/108\). Their finite-order coefficients differ, but their normalized \(\mu_{m-1}/m!\) approach \(25/108\); at \(m=512\) the exact rationals truncated downward to 12 digits are \(0.232065614459\) and \(0.230900557445\), respectively. This example is a valid finite Gaussian covariance block (not claimed to have Toeplitz structure). A singular strict-correlation example with three off-diagonals \(-1/2\), \(r=(1/3,-1/3,0)\), \(\alpha=2\), has \(C_2=512/729\), illustrating why positive definiteness of \(B\) is unnecessary.

The paper proves the spectral density and asymptotics; the pinned Lean file proves the rational auxiliary resolvent, Schur/trace, finite-list moment log-convexity, and index algebra. The separate exact rational replay independently compares moment paths to tensor moment functionals, tests vertex brackets and singular cases, and checks exact Stieltjes remainders. It does **not** kernel-prove the analytic theorem, the LTS registered target, or any limiting statement. No uniform bound over dimension or near \(|B_{ij}|=1\) is intended.
