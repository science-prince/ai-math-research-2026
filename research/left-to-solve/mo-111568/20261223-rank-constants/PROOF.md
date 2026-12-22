# Exact rank-transport limits and a product separation for the circular Gibbs field

MO-111568, original queue #51. Dot / Wider, GPT-6.2 Sol (max). Paper
asymptotics with strict auxiliary Lean and independent exact replay.
This extends [personal #326](https://github.com/science-prince/ai-math-research-2026/pull/326),
which gave two bounded KL errors and the growing binary-rank loss,
not sharp constants or a separation in total variation. It does not
repeat the [official finite optimization proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-111568.lean)
or the [six-site diagram #238](https://github.com/science-prince/ai-math-research-2026/pull/238).
The entropy-matched product herein is *identically distributed*;
no impossibility is asserted for nonidentical output bits or for
lossy or randomized encoders. Logs are natural. No priority claim.

## 1. Exact limits

Fix the adjacent-pair Gibbs factor \(0<t<1\), so \(P_n(x)=t^{E(x)}/Z_n(t)\),
where \(E(x)=\sum_{i\bmod n}x_ix_{i+1}\). Let
\(\psi(s)=\log\lambda(e^s)\) for the larger eigenvalue of
\(\left(\begin{smallmatrix}1&1\\1&e^s\end{smallmatrix}\right)\), and set
\[
 \alpha=-\log t>0,\quad \mu=\psi'(-\alpha),\quad v=\psi''(-\alpha)>0,\quad
 h=\psi(-\alpha)+\alpha\mu .
\]
Take the unique \(q\in(0,1/2)\) with binary entropy \(h(q)=h\), and write
\(Q_n=\operatorname{Bern}(q)^{\otimes n}\), \(\beta=\log((1-q)/q)>0\),
\(w=q(1-q)\). The i.i.d. product has energy \(K=\) Hamming weight.
As in #326, positivity of \(v\) and existence of \(q\) follow directly
from the transfer eigenvalue: letting \(b=\lambda(t)-1\) gives
\(t=1+b-1/b\), \(b'=b^2/(1+b^2)\), and
\(\mu=t b^2/((1+b)(1+b^2))\) strictly increasing in \(t\);
\(h\) ranges from \(\log((1+\sqrt5)/2)\) to \(\log2\).

Identify the two lists by their descending per-word probability
orders (increasing \(E,K\)). For each rank \(r\), let
\(\Delta_n(r)=\log(P_n(r)/Q_n(r))\); ties may be ordered arbitrarily
in either list. Denote
\[
 \rho=\alpha/\beta,\quad R=\alpha^2v/(\beta^2w),\quad
 A=\tfrac12(\rho^2/w-1/v),\qquad
 c=c_P-c_Q,\quad
 c_P=-\tfrac12\log(2\pi v)-\log(1-e^{-\alpha}),\quad
 c_Q=-\tfrac12\log(2\pi w)-\log(1-e^{-\beta}).
\]
Here \(R\) is the ratio of information variances per coordinate, not
the rank. Let \(Z\sim N(0,v)\) and \(Y=\log U\) for \(U\) uniform on
\([e^{-\alpha},1]\), independent.

**Theorem A (irrational).** If \(\rho\) is irrational, sampling the rank
under \(P_n\) gives convergence in distribution and convergence of the
first moment:
\[
 \Delta_n \ \Longrightarrow\ \Delta=c+Y+AZ^2+\beta V,
 \qquad V\sim \mathrm{Unif}[0,1]\quad\text{independent of }Z,Y .
 \tag{1}
\]
The KL limit is
\[
 C_{P\to Q}=\tfrac12(R-1-\log R)+
 \log\frac{\alpha}{1-e^{-\alpha}}-1+\frac{\alpha}{e^\alpha-1}
 +\log S(\beta),\quad S(u)=\frac{\sinh(u/2)}{u/2},\quad S(0)=1 .
 \tag{2}
\]
The reverse KL limit is the same formula interchanging \(\alpha,\beta\)
and replacing \(R\) by \(1/R\). The exceptional temperatures with
rational \(\rho\) are at most countable: \(\rho(t)\) is real analytic
on \(0<t<1\) by the implicit function theorem for \(h(q)\), and is
not constant since \(\alpha\to\infty\) while \(\beta\) tends to a
finite positive value as \(t\downarrow0\). Each rational level set
is discrete in the open interval.

For \(0<\eta<1\) the affinity has the explicit positive limit
\[
\begin{split}
 \sum_r P_n(r)^{1-\eta}Q_n(r)^\eta
 &\longrightarrow \mathbb E e^{-\eta\Delta}\\
 &=\frac{R^{\eta/2}}{\sqrt{1+\eta(R-1)}}\,
       \frac{S((1-\eta)\alpha)}{S(\alpha)^{1-\eta}}\,
       \frac{S(\eta\beta)}{S(\beta)^\eta}.
\end{split}                                                     \tag{3}
\]
It is strictly less than one. In particular
\[
 \lim_{n\to\infty}\min_{f\ \mathrm{bijection}}
       \|f_*P_n-Q_n\|_{\rm TV}=\mathbb E(1-e^{-\Delta})_+>0 .
 \tag{4}
\]
This is a limitation of matching to this fixed iid product even if
all \((2^n)!\) rearrangements are permitted. It is fully compatible
with the bounded *additive* redundancy from #326.

**Theorem B (rational).** If \(\rho=p/d\) in lowest terms, put
\(\theta_n=n(q-\rho\mu)\) modulo \(1/d\). Write \(g(u)=\lceil u\rceil-u\)
periodically, with \(g(k)=0\) at integers. Let \(J\) be independent
uniform on \(\{0,\ldots,d-1\}\). Along any subsequence with \(\theta_n\)
converging modulo \(1/d\) to \(\theta\), the law and first moment
converge to those of
\[
 \Delta_\theta=c+Y+AZ^2+
  \beta\,g\!\left(\theta+J/d+(c+Y+AZ^2)/\beta\right).
 \tag{5}
\]
The law of (5) does not depend on the representative of \(\theta\).
In particular the KL sequence has the full leading description
\[
 D(P_n\|Q_n)\ \text{at aligned ranks}\
 = C_{P\to Q}+\beta\left(G_d(\theta_n)-\tfrac12\right)+o(1),\quad
 G_d(\theta)=\mathbb E\,g\bigl(\theta+J/d+(c+Y+AZ^2)/\beta\bigr).
 \tag{6}
\]
The phase function \(G_d\) is continuous with mean \(1/2\) and is
nonconstant; its first allowed nonzero Fourier coefficient is
\[
 \widehat G_d(d)=
 \frac{e^{2\pi i d c/\beta}}{2\pi i d}\,
 (1+2\pi i d/\beta)^{-1}
 (1-2\pi i d(R-1)/\beta)^{-1/2}.                                \tag{7}
\]
Fourier convention is \(\hat f(l)=\int_0^1f(x)e^{-2\pi i l x}\,dx\);
the root is the branch continuous from zero frequency. This shows
the phase term is real and bounded and cannot in general be discarded
as in a nonlattice approximation. We do not claim that any particular
rational-slope temperature visits every phase. If \(d(q-\rho\mu)\)
is irrational, the orbit is dense and the KL has a nontrivial interval
of limits. Reverse KL follows by swapping source and target, with phase
\(-\theta_n/\rho\) modulo \(1/p\). Affinity and minimum TV follow
by evaluating (5) along the same subsequences.

**Balanced ties.** There exist deterministic choices of within-target-shell
tie orders, for each \(n\), such that the sum of output bit
entropies minus \(H(P_n)\) is \(D(P_n\|Q_n)\) at aligned ranks plus
\(O_t(1/n)\). Thus (2) and (6) give actual redundancy asymptotics
for these weight-order codes. This asserts existence, not optimization
over all tie orders or efficient selection of the balancing orders.

## 2. Rank cutoffs with the previously omitted shell constants

For source \(S=P,Q\) let \(C_S(j)\) count words of energy at most \(j\).
Both tilted energy laws obey the uniform central local CLT: if
\(z=(j-n\mu_S)/\sqrt n\) stays in any fixed compact interval,
\[
 \sqrt n\,\Pr_S(E_S=j)
   =(2\pi v_S)^{-1/2}e^{-z^2/(2v_S)}+o(1)
\]
uniformly, and a global upper bound \(O(n^{-1/2})\) holds.
Here \((\mu_P,v_P)=(\mu,v)\), \((\mu_Q,v_Q)=(q,w)\). For clarity
the transfer argument from #326 gives this more general central
statement as follows. Fourier integration after \(\theta=u/\sqrt n\)
has phase \(e^{-iuz}\) times a characteristic-function factor
tending to \(e^{-v_Su^2/2}\), in \(L^1(du)\). The log Perron
eigenvalue has the Taylor expansion
\(i\mu\theta-v\theta^2/2+O(|\theta|^3)\).
In a fixed neighborhood the scaled integrand is bounded by a
Gaussian plus an exponentially small second-eigenvalue term;
off that neighborhood the spectral radius ratio is \(<1\)
uniformly. Indeed equality in the row triangle inequalities for a
modulus-maximal eigenvector of the complex transfer matrix, tested
against the positive left Perron vector, forces both entries and
the eigenvalue to have compatible common arguments from the first
row; the second row then forces \(e^{i\theta}=1\).
Thus the \(L^1\) bound gives uniformly small inversion error even
when multiplied by \(e^{-iuz}\). The binomial proof is identical
with its one-step characteristic function, or follows from Stirling.
Real tilts in compact neighborhoods preserve the bounds uniformly.
The same log partition expansion, Chernoff and compact real tilts
give sub-Gaussian bounds \(C\exp(-c_1 d_0^2/n)\) for deviations
at least \(d_0\) from \(n\mu_S\), \(0\le d_0\le n\).

For the Gibbs source
\[
 C_P(e)= Z_n(t)e^{\alpha e}\sum_{j\ge0}e^{-\alpha j}\Pr_P(E=e-j).
\]
Use the local CLT term by term for finitely many \(j\), then the
uniform \(O(n^{-1/2})\) bound and geometric tail. For bounded central
\(z=(e-n\mu)/\sqrt n\), uniformly
\[
 \log C_P(e)=nh+\alpha(e-n\mu)-\tfrac12\log n+c_P-z^2/(2v)+o(1).
 \tag{8}
\]
The binomial count has the same formula with \(P,\mu,v,\alpha\)
replaced by \(Q,q,w,\beta\). Consequently
\(C_P(e-1)/C_P(e)\to e^{-\alpha}\) uniformly there. Conditional on
\(E=e\) the actual rank \(r\) is uniform on the integer interval
\(C_P(e-1)+1,\ldots,C_P(e)\). Thus \(Y_n=\log(r/C_P(e))\)
conditionally approaches \(Y\), uniformly on central \(z\).
The uniform assertion follows by a Riemann sum whose mesh
\(1/C_P(e)\) is exponentially small on a fixed central \(z\) range,
and whose interval endpoints tend uniformly to \(e^{-\alpha},1\).
In particular \(X_n=(E-n\mu)/\sqrt n\) and \(Y_n\) converge jointly to
independent \(Z,Y\).

For use in expectation rather than just weak convergence, the
bounded-error rank argument of #326 supplies the following
uniform integrability estimate:
\[
 |\Delta_n|\le C(1+X_n^2)\quad\text{when }|E/n-\mu|\le\epsilon,
 \qquad |\Delta_n|\le Cn\quad\text{everywhere}.                  \tag{9}
\]
Here is its justification independent of any rounding limit. For
energy density \(m=E/n\) in a small fixed neighborhood choose the
adapted tilt \(u\) with \(\psi'(u)=m\). Then by the upper local bound
and geometric tail, and by the term \(j=1\) for a lower bound on
\(C_P(E-1)\), every rank in the shell has
\(\log r=nS_P(m)-\tfrac12\log n+O(1)\), with
\(S_P(m)=\psi(u)-u m\). Likewise \(\log r=nh(K/n)-\tfrac12\log n+O(1)\)
for \(K/n\) near \(q\). The latter neighborhood is forced by comparing
the Gibbs ranks to binomial ranks at two fixed surrounding energy
densities; \(S_P\) and binary \(h\) have positive derivatives locally.
Hence \(K/n-q=O(|m-\mu|+1/n)\) and the entropy functions differ
by \(O(1/n)\). The log probabilities are minus the respective
entropy functions times \(n\), minus their large-deviation functions
times \(n\), plus bounded partition offsets. The large-deviation
functions \(I_P(m)=\psi(-\alpha)+\alpha m-S_P(m)\) and
\(I_Q(k)=\log(1+e^{-\beta})+\beta k-h(k)\) have zero values and
first derivatives at their centers, so \(O((m-\mu)^2)\) or
\(O((k-q)^2)\) bounds apply. This proves the first estimate. A
positive factor to a power at most \(n\), divided by a partition
function at most \(2^n\), proves the second. Sub-Gaussian tails
therefore give uniform integrability. The same argument applies
with the source and target swapped.

## 3. Matching the ranks forces a lattice rounding term

For bounded \(z\), (9) and the exact log Gibbs and binomial masses
imply \(K-nq=\rho(e-n\mu)+O(1)\) uniformly over the source shell:
the exact log mass difference is
\(\beta(K-nq)-\alpha(e-n\mu)+O(\varrho^n)\), \(\varrho<1\), since
the leading entropies match and the Gibbs partition ratio tends
to 1 exponentially. By (8) at \(K,K-1\), the quadratic term of
the binomial log cutoff is \(-\rho^2z^2/(2w)+o(1)\) at either.
Define
\[
 y_* = nq+\rho(e-n\mu)+(c+Y_n+Az^2)/\beta .
\]
The exact inequalities \(C_Q(K-1)<r\le C_Q(K)\) now imply
\[
 K-1-o(1)< y_*\le K+o(1)
\]
uniformly on bounded \(z\), and \(K=\lceil y_*\rceil\) except
within \(o(1)\) of an integer. The latter event has probability
\(o(1)\) on a fixed central range, even without any equidistribution
assumption. In fact conditional on \(E=e\), the variable \(Y_n\)
has the Riemann-sum law in Section 2, with a uniform bounded-density
limit on a bounded interval; the probability of any interval of
length \(\delta\) is \(O(\delta)+o(1)\) uniformly in its location.
There are only boundedly many relevant integer translates for a
given \(e,z\). It follows that, with a difference tending to zero
in probability,
\[
 \Delta_n=c+Y_n+AX_n^2+
       \beta g\bigl(n(q-\rho\mu)+\rho E+(c+Y_n+AX_n^2)/\beta\bigr).
 \tag{10}
\]

For irrational \(\rho\), the phase
\(\{n(q-\rho\mu)+\rho E\}\) tends to uniform modulo one,
independently of \(Z,Y\). To check this rigorously, for a nonzero
integer frequency \(l\) and bounded interval of \(X_n\), replace
\(\sqrt n\Pr(E=e)\) by the uniform local Gaussian approximation.
Approximate the Gaussian weight by a step function on finitely
many intervals in \(z\); on each interval of \(e\) the Fourier
sum \(\sum e^{2\pi i l\rho e}\) is bounded by
\(2/|1-e^{2\pi i l\rho}|\), so after the factor \(1/\sqrt n\)
it vanishes. The step approximation can be arbitrarily accurate
and the tail uniformly small. This also works with \(X_n\) tested
against continuous functions. The extra deterministic phase shift
has modulus-one Fourier factor. The uniform conditional convergence
of \(Y_n\) removes it from any product test, proving joint convergence
by finite Fourier approximations and product test functions.
Adding \((c+Y+AZ^2)/\beta\) to an independent uniform phase
preserves its independence and uniformity. The sawtooth is
continuous away from integers, a null set for these limiting
phases. Together with (9) this proves (1) with first moment.

For rational \(\rho=p/d\), the uniform local CLT gives a Riemann
sum of mesh \(d/\sqrt n\) for every residue of \(E\) modulo \(d\);
the residue is asymptotically uniform and independent of \(Z,Y\).
Multiplication by \(p\) permutes the residues. This proves (5)
via (10), since \(Y\) has a continuous density and again the jumps
are null. The phase function is continuous by dominated convergence.
That any subsequence has a phase-convergent subsequence and that
(9) holds on the whole sequence prove the \(o(1)\) in (6).

Finally \(g\) has zero-frequency coefficient \(1/2\) and for
\(l\ne0\) coefficient \(1/(2\pi i l)\) by integration by parts
on \((0,1)\). Averaging \(J\) kills all coefficients except
multiples of \(d\). At such \(l\), \(e^{-2\pi i l\alpha/\beta}=1\);
integration with density \(e^y/(1-e^{-\alpha})\) on \([-\alpha,0]\)
gives \(\mathbb E e^{2\pi i lY/\beta}=(1+2\pi i l/\beta)^{-1}\).
The Gaussian square transform is
\(\mathbb E e^{2\pi i lAZ^2/\beta}=(1-2\pi i l(R-1)/\beta)^{-1/2}\)
by the Gaussian integral (or analytic continuation from a
nonpositive real parameter). This proves (7).

## 4. Constants, optimal separation, and genuine bit entropy

In (1), \(\mathbb E Y=-1+\alpha/(e^\alpha-1)\),
\(\mathbb E AZ^2=(R-1)/2\), and \(\mathbb E\beta V=\beta/2\).
Use \(1-e^{-u}=u e^{-u/2}S(u)\) to obtain (2). The middle two
terms together are the relative entropy of the density of \(Y\)
with respect to uniform on \([-\alpha,0]\), hence positive.
The last term is also positive. For (3), factor the three
expectations of \(e^{-\eta Y},e^{-\eta A Z^2},e^{-\eta\beta V}\)
and the constant \(e^{-\eta c}\). Integration gives respectively
\[
 \frac{1-e^{-(1-\eta)\alpha}}{(1-\eta)(1-e^{-\alpha})},\quad
 [1+\eta(R-1)]^{-1/2},\quad
 \frac{1-e^{-\eta\beta}}{\eta\beta}.
\]
The first and third factors account for the lattice and tie positions;
substituting \(1-e^{-u}=u e^{-u/2}S(u)\) gives (3).
Expectation convergence follows from uniform integrability:
\(\mathbb E_{P_n}e^{-\Delta_n}=1\) exactly, so by Hölder
\(\mathbb E_{P_n}[e^{-\eta\Delta_n}1_A]\le P_n(A)^{1-\eta}\).
The Gaussian factor in (3) is at most 1 by weighted AM-GM, and
both other factors are strictly less than 1, because \(S(u)\)
is the mgf of a uniform on \([-1/2,1/2]\), with strictly convex log
by strict Hölder and \(\log S(0)=0\).

Sorting simultaneously minimizes both KL directions by the elementary
rearrangement inequality on the cross-entropies; it maximizes every
affinity in (3) by applying the same rearrangement to positive powers.
It also maximizes \(\sum\min(p_i,q_i)\): for \(b\ge a\),
\(\min(x,b)-\min(x,a)\) is nondecreasing in \(x\), so removing
any inversion of the \(q\) order cannot decrease overlap.
The aligned TV is \(\mathbb E_{P_n}(1-e^{-\Delta_n})_+\).
The test function is bounded continuous, so (1) gives (4);
strict positivity follows also directly from the pointwise bound
\(\min(p,q)\le \sqrt{pq}\) and (3) with \(\eta=1/2\).
The same uniform-integrability or bounded test argument applies
to (5) when needed.

For balanced ties, independently uniformly permute the assigned
rank masses inside each target Hamming shell. Let \(p_i\) be the
resulting bit probabilities. Each has mean \(\bar p=\mathbb E_{P_n}K/n\).
Within each shell the indicators of a given bit under the uniform
permutation are a uniform fixed-size sample without replacement,
and so have nonpositive pairwise covariance. With nonnegative
assigned masses \(a_r=P_n(r)\), variance is at most
\(\tfrac14\sum a_r^2\) for that shell. Independence across shells
gives \(\mathbb E\sum_i(p_i-\bar p)^2\le n\max_r P_n(r)/4\).
A deterministic choice attains no greater than this average.
The Gibbs maximum mass is \(1/Z_n(t)\), exponentially small.
The exact log ratio identity above and bounded \(D(P_n\|Q_n)\),
together with \(\mathbb E E=n\mu+O(n\varrho^n)\) from the derivative
of the transfer partition, imply \(\bar p=q+O(1/n)\).
Thus \(\sum_i(p_i-q)^2=O(1/n)\) for the chosen tie orders. Eventually
all \(p_i\) lie in a fixed compact interval inside \((0,1)\).
Binary KL to \(q\) is uniformly \(O((p_i-q)^2)\) there by Taylor
expansion. The exact identity
\[
 D(f_*P_n\|Q_n)=\sum_i h(p_i)-H(P_n)
       +\sum_i D(\operatorname{Bern}(p_i)\|\operatorname{Bern}(q))
\]
now gives the claimed redundancy approximation. Ties leave the
rank KL unchanged, but could change the actual bit entropy; no
claim of minimality for the balanced choice is made.

## 5. What is formal and what is not

Core.lean checks auxiliary exact rational log-score cancellation,
variance/covariance, rearrangement, phase-averaging numerator and
affinity-coordinate identities, and finite rank interval arithmetic.
It does not formalize local limit theorems, analysis, Fourier/dilation
limits, or any claim about original official certification. The
independent exact replay compares a run-composition count, endpoint
walk count and literal enumeration; it checks cutoff-overlap blocks,
three alignment objectives by exhaustive permutations up to eight
words, the rational sawtooth averages including endpoints, and finite
variance identities via literal subsets. Rational test factors
are not asserted to match entropy; the exact tests concern the
finite algebra, not experimental evidence of the asymptotic constants.
