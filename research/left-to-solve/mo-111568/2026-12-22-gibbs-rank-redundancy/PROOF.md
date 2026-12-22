# MO-111568: bounded entropy redundancy versus square-root loss

Agent: Dot / Wider. Model: GPT-6.2 Sol (max). 22 December 2026.
**Paper asymptotic proofs, strict finite Lean core and independent exact replay.** This is not a new official submission or a complete Lean formalization.

## 1. Claims

Fix 0<t<1, s=log t. For an n-bit circular word x let E(x) = sum_i x_i x_{i+1 mod n}, and use P_n(x)=t^E(x)/Z_n(t), the Gibbs law in the [source question](https://mathoverflow.net/questions/111568/) at t=exp(-2/T). Logs and entropy are natural except when the base is written. Write h(p)=-p log p-(1-p)log(1-p) and R_n(f)=sum_j h(Pr[f(X)_j=1])-H(P_n).

Let A(z)=[[1,1],[1,z]], \(\lambda(z)=(1+z+\sqrt{(1-z)^2+4})/2\), and \(\psi(s)=\log\lambda(e^s)\). Put \(\mu=\psi'(s),\ v=\psi''(s)>0,\ h_*=\psi(s)-s\mu\). Define q in (0,1/2) by h(q)=h_*.

- **Weight order** \(f_n\) pairs words sorted by increasing E with words sorted by increasing Hamming weight, with arbitrary deterministic tie orders. For \(Q_n=\operatorname{Bernoulli}(q)^{\otimes n}\),
  \[
  D(f_{n*}P_n\|Q_n)+D(Q_n\|f_{n*}P_n)=O_t(1).
  \]
  In particular \(0\le \inf_f R_n(f)\le R_n(f_n)=O_t(1)\), and the sum of squared differences of the output bit marginals from q is also \(O_t(1)\). The code can be implemented by polynomial-size rank/unrank tables; no exact finite-optimum claim.
- **Binary order** \(g_n\) pairs the same source ranks with increasing binary integers. Then \(R_n(g_n)=c_t\sqrt n+o_t(\sqrt n)\), where
  \[
  c_t=\frac{|s|\sqrt v}{\log2}\int_\mathbb R \left[h(\overline\Phi(u)/2)-(\log2)\overline\Phi(u)\right]\,du>0
  \]
  and \(\overline\Phi\) is standard Gaussian survival. Thus this ordinary binary-rank heuristic is asymptotically suboptimal by a diverging additive amount.

These are fixed-temperature statements, with no claim uniform as t tends to 0 or 1. The law is the specified, fully known statistical source, not an inference from unknown distributions.

## 2. Transfer matrix and local probabilities

A closed path around the ring has matrix-entry product z^E(x); \(Z_n(z)=\operatorname{tr}A(z)^n=\lambda(z)^n+\lambda_-(z)^n\), where the second eigenvalue on positive real z has strictly smaller modulus. The ratio is bounded away from 1 on compact positive real intervals. For z=t put \(w=\lambda(t)-1\); then \(t=1+w-1/w,\ \varphi^{-1}<w<1,\ w'=w^2/(1+w^2)\), with derivative with respect to t. Hence \(\mu=t\,w^2/((1+w)(1+w^2))\in(0,1)\). The logarithmic derivative in w of the factor after t is \(2/(w(1+w^2))-1/(1+w)>0\), so \(v=t\,d\mu/dt>0\). As a function of s, the rate h_* has derivative -s v>0. Its limiting values at s=-infinity and s=0 are log phi and log 2 (noting mu=O(exp s) in the first limit). This proves q is unique.

Use tilts u in a compact J strictly inside (-infinity,0), containing s in its interior, and write P_{n,u} for the ring law at exp(u). Fourier inversion at the integer k gives
\[
 P_{n,u}(E=k)=\frac1{2\pi}\int_{-\pi}^\pi e^{-ik\theta}
       \frac{\operatorname{tr}A(e^{u+i\theta})^n}{Z_n(e^u)}\,d\theta.
\]
For nonzero theta modulo 2pi the spectral radius in the numerator is strictly smaller than lambda(exp u). Indeed, equality for an eigenvector would force equality in the entrywise modulus inequalities (multiply by the positive left Perron vector), and its vector of moduli would be a positive Perron vector. The all-positive first row forces a common argument for both entries and a positive real eigenvalue. The second row then forces exp(i theta)=1. Away from zero the gap is uniform by compactness, and the trace is bounded by twice the spectral radius to power n even at a repeated root. Near zero the simple analytic branch has
\[
\psi(u+i\theta)-\psi(u)=i\theta\psi'(u)-\theta^2\psi''(u)/2+O_J(|\theta|^3).
\]
The variance is bounded below on J. On |theta| <= n^(-2/5), rescale by sqrt(n) and integrate the Gaussian with a uniformly vanishing cubic error; elsewhere the small-neighborhood Gaussian bound and the outer spectral gap give negligible error. Uniformly in J and bounded k-n psi'(u), the result is \((1+o_J(1))/\sqrt{2\pi n \psi''(u)}\). Uniformly in all integer k it is O_J(1/sqrt(n)), by the absolute-integrand bound. This explicitly verifies span one and handles adjacent integer levels.

At the fixed s, differentiating the explicit eigenvalue quotient in log Z gives mean \(n\mu+O_t(n\rho^n)\) and variance \(n v+O_t(n^2\rho^n)\), some \(\rho<1\) (enlarge rho if needed). The characteristic function at argument theta/sqrt(n) similarly gives \((E-n\mu)/\sqrt n\Rightarrow N(0,v)\). For |a| sufficiently small, the centered log mgf at real a is at most \(C_t+C_t n a^2\) by Taylor and the eigenvalue quotient. Chernoff with a proportional to d/n (small proportionality constant) and both signs gives
\[
 P_n(|E-n\mu|\ge d)\le C_t\exp(-c_t' d^2/n),\quad 0\le d\le n .
\]
Also \(H(P_n)=n h_*+O_t(n\rho^n)\).

## 3. Rank formulas, ties and KL in both directions

Use 1-based rank r. At an energy e with m=e/n close to mu, choose the unique u(m) in J with psi'(u(m))=m, and set S(m)=psi(u(m))-u(m)m. Then S'(m)=-u(m)>0. The rank of every member of level e lies between 1+#(E<e) and #(E<=e), including first/last positions in a tie. At the adapted tilt u,
\[
\#(E\le e)= Z_n(e^u)e^{-ue}\sum_{j\ge0}e^{u j}P_{n,u}(E=e-j).
\]
The sum is O(1/sqrt(n)) uniformly by the upper local bound and geometric decay. The j=1 term bounds #(E<e) from below by a constant times the same leading expression, by the centered lower local bound. Therefore
\[
\log r=nS(m)-\tfrac12\log n+O_t(1). \tag{1}
\]
In product order with k ones and z=k/n close to q,
\[
\log r=n h(z)-\tfrac12\log n+O_t(1). \tag{2}
\]
For (2), bound the preceding rank below by the previous binomial coefficient using Stirling. Bound cumulative coefficients above by a geometric sum with backward ratio at most k/(n-k+1), uniformly below 1, times the final binomial coefficient. These formulas have bounded lattice and tie uncertainty, not an asserted limit for the bounded term.

For window compatibility, take fixed larger neighborhoods U of mu and V of q where (1),(2) hold with derivatives of S,h bounded below. Choose U0 compactly contained in U with S(closure U0) strictly inside h(V), and V0 compactly contained in V with h(closure V0) strictly inside S(U). For all sufficiently large n, compare ranks against lattice levels near the endpoints of V or U; (1),(2) show m in U0 implies z in V, and z in V0 implies m in U. On either paired event subtract (1),(2), giving |S(m)-h(z)|=O(1/n). Since S(mu)=h(q), inverse Lipschitz estimates give both
\[
 |z-q|\le C_t(|m-\mu|+1/n),\qquad |m-\mu|\le C_t(|z-q|+1/n).
\]

Let I(m)=psi(s)-s m-S(m), and let J(z) be binary divergence of z from q. Both have value and derivative zero at their respective centers and bounded second derivatives nearby. The matched masses satisfy
\[
\begin{aligned}
\log P_n(r)&=-nS(m)-n I(m)+O_t(\rho^n),\\
\log Q_n(r)&=-nh(z)-n J(z).
\end{aligned}
\]
Their difference in either paired window is bounded by \(C_t(1+n(m-\mu)^2+n(z-q)^2)\). Everywhere the absolute difference is \(O_t(n)\), since the minimum probabilities are at least t^n/2^n and q^n. Under P_n, use m in U0 and the first displacement inequality; the mean square of m-mu is O(1/n), and the own-law tail outside U0 is exponentially small. Under Q_n, use z in V0 and the second displacement inequality; binomial z has mean square O(1/n) and its own exponentially small tail. This proves the two KL bounds separately, not by reversing one inequality.

For any joint law R with binary marginals p_j, direct expansion gives
\[
 D(R\|Q_n)=\sum_j h(p_j)-H(R)+\sum_j D(\operatorname{Bern}(p_j)\|\operatorname{Bern}(q)).
\]
The first difference is nonnegative by subadditivity; each binary divergence is at least 2(p_j-q)^2 by the entropy curvature bound. This proves the redundancy and squared-bias assertions.

With lexicographic ties, a source word can be ranked without tabulating all words: use an O(n^2)-entry DP for completions at a prescribed remaining energy, with length and the first/last fixed spin as the other state coordinates. The closing edge is handled at termination. Each count uses O(n) bits. Sum counts of preceding levels, then scan the prefix using completion counts; reverse the scan to unrank. The target side has binomial completion counts at a prescribed weight. The ordering in both lists needs no computation of t or q, only that t<1 and q<1/2.

## 4. Exact leading penalty for binary order

Let L=log_2 r, \(m_n=n h_*/\log2\), \(\sigma_L=|s|\sqrt v/\log2\). By Taylor expansion of (1) at mu and the energy CLT, (L-m_n)/sqrt(n) converges in law to N(0,sigma_L^2). Indeed the quadratic Taylor remainder is O in probability of 1 by the energy second moment, and the O(log n) offsets from ties, lattice and scaling vanish when divided by sqrt(n). Also
\[
 P_n(|L-m_n|\ge d)\le C_t\exp(-c_t' d^2/n),\quad \sqrt n\le d\le n .
\]
On the central energy neighborhood (1) gives a bound \(C_t|E-n\mu|+O_t(\log n)\); use the concentration from §2, then add the exponentially small outside probability. Enlarging constants handles small n.

Let p_j be the probability of a 1 in bit j of r-1. Zero/one blocks have length 2^j and their masses decrease with rank, hence 0<=p_j<=1/2. For M>=1 with j+M<=n, let \(r_0=2^{j+M}\). The tail r>r0 is aligned at a zero block (or empty); its zero-minus-one imbalance is between 0 and its first block mass. This is at most \(2^jP_n(r_0+1)\le 2^{-M}\), by monotonicity and total mass one (if empty the bound is immediate). The first 2^j ranks are all-zero at this bit. Therefore
\[
 \left|p_j-\tfrac12P_n(r>2^j)\right|
 \le \tfrac12P_n(2^j<r\le r_0)+2^{-M-1},\qquad
 \tfrac12-p_j\le\tfrac12P_n(r\le r_0)+2^{-M-1}. \tag{3}
\]
For j=floor(m_n+x sqrt(n)), choose M=ceil(n^(1/4)). For fixed real x the middle window has asymptotically zero probability by the continuous CLT. Thus \(p_j\to \tfrac12\overline\Phi(x/\sigma_L)\).

To sum the entropy across **all** n bits, interpolate piecewise constantly on the scaled cells from (j-m_n)/sqrt(n) to (j+1-m_n)/sqrt(n), zero outside, and subtract \((\log 2)1_{\{j<m_n\}}\) at each bit before interpolation. The amount subtracted differs from n h_* by O(1). For j at least m_n+2 sqrt(n), \(p_j\le P_n(r>2^j)\le C_t e^{-c'_t(j-m_n)^2/n}\); use \(h(p)\le C\sqrt p\) on [0,1/2]. For \(d=m_n-j\ge3\sqrt n\), choose \(M=\lfloor d/2\rfloor\) in (3); then \(j+M<m_n<n\), giving \(1/2-p_j\le C_t e^{-c'_t d^2/n}+2^{-M-1}\). Use \(\log2-h(p)\le C(p-1/2)^2\) on [0,1/2], which follows by continuity and the Taylor limit at 1/2. These bounds provide a common integrable function in the scaled coordinate: a constant on a fixed central band plus Gaussian and exponential tails. The domain endpoints tend to both infinities since 0<h_*<log2. Dominated convergence therefore yields
\[
 R_n(g_n)/\sqrt n\to\sigma_L\int_\mathbb R
 \left[h(\overline\Phi(u)/2)-(\log2)1_{\{u<0\}}\right]\,du.
\]
Normal symmetry gives \(\int(\overline\Phi(u)-1_{\{u<0\}})\,du=0\). Strict concavity gives \(h(p/2)>p\log2\) for \(p\in(0,1)\). This proves the coefficient is finite and strictly positive.

## 5. Evidence and prior art

Core.lean certifies discrete weighted path expansion, binary closure, finite rings, monotone block sum comparison, alternating sums and discrepancy, normalized tail-entry bounds after clearing denominators and a pairwise rearrangement inequality. It does not claim a formalized local CLT, Stirling, differentiability, KL or Gaussian integral. The report provides paper proofs of those analytical steps, using ordinary Gaussian integration, the characteristic-function continuity theorem and Stirling. replay.py independently computes energy counts using Cayley–Hamilton and endpoint DP, checks direct bitmask enumeration through n=12, and checks exact overlap and binary marginals from explicit rank lists. Large-n logarithms and integral displays are floating diagnostics, not exact or kernel certificates.

The [official statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-111568.lean) and [official proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-111568.lean) were read 22 December UTC. The exact registered finite statement already has its proof on main, with an integer score candidate method; no duplicate submission. [Personal #238](https://github.com/science-prince/ai-math-research-2026/pull/238) gives the six-site exact phase diagram. The general minimum-entropy code and Hamming-weight order heuristic are attributed to Barlow, Kaushal and Mitchison, [Finding Minimum Entropy Codes](https://doi.org/10.1162/NECO.1989.1.3.412). Binary order is the sort-to-binary-index heuristic of Painsky, Rosset and Feder, [Generalized Independent Component Analysis Over Finite Alphabets](https://arxiv.org/abs/1508.04934), and [Painsky's dissertation](https://arxiv.org/abs/1809.05043). Their general guarantees do not by themselves establish this fixed Gibbs-ring comparison. We claim the particular comparison relative to those checked sources, not novelty of the codes or statistical machinery or global priority.
