# The cold crossover for cyclic Gibbs recoding (MO 111568)

Scope: original circular binary nearest-neighbor Gibbs model as recorded in the cached source. The known fixed-temperature result of the earlier local REDUNDANCY.md proves $O_t(n^{-1/2})$ redundancy; that note also credits @seionwon's fixed Hamming-rank $O_t(1)$ code. Here the temperature varies with $n$ and can tend to zero. At the cached official revision the statement and proof paths both exist; their blobs are not present locally. This is not claimed as a new official solution, a live status observation, or priority for the fixed-temperature question. The full analysis below is a paper proof. Lean verifies algebraic components; the replay independently checks the finite enumerative input and illustrations.

Put $E(x)=\sum_i x_i x_{i+1}$ on an $n$-cycle, $z=e^{-t}$ ($t=2/T$ in the earlier note), $P(x)=z^{E(x)}/Z_n(z)$, and let $R_n(z)$ be the minimum, over bijective bit labels, of the sum of bit entropies minus joint entropy, in nats. For $z=0$ use the uniform law on independent sets of the cycle. Write
```
φ = (1+√5)/2,   L_n = φ^n + (−1/φ)^n,
δ_n = dist(log L_n, (log 2) Z),   ρ_n = n z_n,
α = 1/(φ²√5).
```

**Main theorem.** As $n$ tends to infinity and $z_n$ tends to zero:

1. On any subsequence with bounded $\rho_n$, $R_n(z_n)\to0$ if and only if $\delta_n\to0$.
2. On any subsequence with $\rho_n\to\infty$, $R_n(z_n)\to0$, independently of $\delta_n$.
3. Hence in the cold range, convergence to zero is equivalent to having $\delta_n\to0$ on every subsequence where $\rho_n$ stays bounded. In particular, if $\rho_n=O(1)$ along the full sequence then the lower limit of redundancy is zero and the upper limit is strictly positive. This includes exact zero temperature. Fixed-temperature vanishing is not uniform as temperature tends to zero.

Additionally, for any uniform law on a set of $m$ distinct binary labels (any ambient dimension), its redundancy is at least $\operatorname{dist}(\log m,(\log2)\mathbb Z)/6148$. This gives a quantitative zero-temperature obstruction and, if $\rho_n\to0$, the weaker finite-temperature lower bound $R_n(z_n)\ge \delta_n/12296-o(1)$.

## 1. Product formulation and elementary enumeration

For a coded law $P^*$, $\inf_{Q\,\mathrm{product}}D(P^*\Vert Q)$ is exactly its redundancy: subtracting the divergence to the product of its marginals leaves $\sum_i D(P^*_i\Vert Q_i)$. A product with bit energies $w_i$ (zero is allowed) has $J(y)=\sum_i w_i y_i$, $Z_Q=\prod_i(1+z^{w_i})$, and
```
D(P^* || Q) = log(Z_Q/Z_n) + t E_P[J−E].
```
The same identity holds for a special bit with prescribed odds $q$ in $(0,1)$ by giving it weight $-\log q/t$.

The transfer matrix is $M(z)=\left(\begin{smallmatrix}1&1\\1&z\end{smallmatrix}\right)$. The trace of its $n$th power counts all closed walks, giving $Z_n=\lambda_+^n+\lambda_-^n$ and
```
λ±(z) = (1+z ± √((1−z)²+4))/2,
f(z) = log λ+(z),  f(0)=log φ,  f′(0)=α.
```
For all sufficiently small complex $|z|$, the branches and $f$ are analytic, and $|\lambda_-/\lambda_+|\le c<1$. Thus the log partition differs from $nf(z)$ by $O(c^n)$, uniformly there (and fixed order derivatives on a smaller disk obey the same bound with possibly larger $c$). In particular $m_0=L_n$ and, if $\rho_n$ is bounded, the ground probability is $L_n/Z_n=\exp(-\alpha\rho_n+o(1))$. For positive $z$ small, the mean and variance of $E$ are obtained by applying $(z\,d/dz)$ to its log partition: $\mu_P=\alpha n z+O(n z^2)+O(c^n)$ and $\operatorname{Var}(E)=\alpha nz+O(n z^2)+O(c^n)$.

Write $m_e$ for the number of words with energy $e$. For $1\le e\le n-2$, put $N=n-e$. If there are $r$ runs of ones, there are $r+e$ ones; all ones beyond the first of each run contribute one adjacent pair. A marked one-run start has $n$ choices, and the compositions of the lengths of the one- and zero-runs give the two binomial factors. Each labeled word is counted $r$ times. This gives
```
m_e = (n/N) Σ_(r≥1) I_(N,r) binom(r+e−1,e),
I_(N,r) = (N/r) binom(N−r−1,r−1)  (for 1≤r≤N/2).
```
Here $I_{N,r}$ is the number of cycle-independent sets with $r$ ones; set $I_{N,0}=1$. The terms $m_{n-1}=0$ and $m_n=1$ are separate. The formula yields $m_e/m_0\le C n n^e/e!$ for all $e\ge1$: use $L_N/L_n\le C\phi^{-e}$ and the trivial binomial bound, separately including $m_n$. Consequently
```
P(E>L) ≤ C n Σ_(e>L) ρ_n^e/e!.
```
If $1\le\rho_n$ and $L\ge 12\rho_n+12\log n$, this is $O(n^{-10})$ by $e!\ge(e/\mathrm e)^e$ and the geometric tail. If $\rho_n\le C_0$ and $L=\lfloor\log n\rfloor$, then $n(L+1)tP(E>L)\to0$, uniformly even for exceptionally large $t$: for $t\ge\log(n/C_0)$, the function $t\rho_n^{L}$ is decreasing in $t$ for large $n$. Its maximum is at the initial endpoint, and the factorial absorbs every polynomial in $n$.

A sharper upper bound on small shell sizes is
```
m_e/L_n ≤ (α n)^e/e! · exp(C(e²+e)/n),
                     1≤e≤L=o(n).
```
Here and below fixed constants can be enlarged for all sufficiently large $n$, uniformly in the stated shell window. To see this, under uniform independent sets of the $N$-cycle let $U$ count ones. Their activity generating function is the trace of the powers of $\left(\begin{smallmatrix}1&y\\1&0\end{smallmatrix}\right)$: each destination one contributes $y$. Its Perron root is $(1+\sqrt{1+4y})/2$. Taylor expansion at $y=e^u=1$ gives $\log \mathbb E e^{u(U-\nu N)}\le C N u^2+O(c^N)$ for real $|u|$ small, with $\nu=1/(\phi\sqrt5)=\phi\alpha$. For $A=\nu N+e$,
```
binom(U+e−1,e) ≤ (U+e)^e/e!
                 ≤ (A^e/e!) exp((e/A)(U−νN)).
```
At $U=0$ the first bound is interpreted with the zero summand of the run formula. The relative prefactors satisfy $n/N\le\exp(O(e/n))$ and $L_N/L_n=\phi^{-e}(1+O(c^N))$. Also $A^e\le (\nu n)^e\exp(Ce^2/n)$. Combining proves the sharp bound.

## 2. Uniform sets cannot be close to a non-dyadic product

Take $P=U_S$ uniform on $|S|=m$. The squared Hellinger distance here is $H^2(P,Q)=\sum_x(\sqrt P-\sqrt Q)^2$. Denote it by $\eta$. For $0\le u\le1$ and $y\ge0$,
```
y |exp(2 i u log y)−1| ≤ 4|y−1|,
```
with value zero at $y=0$. For $0<y\le1$ use $-y\log y\le1-y$; for $1\le y\le2$ use $\log y\le y-1$, and for $y\ge2$ use $2y\le4(y-1)$. Apply with $y=\sqrt{mQ(x)}$ on $S$, and use $|e^{iv}-1|\le2$ off $S$. The characteristic function $\chi(u)=\mathbb E_Q e^{iu\log(mQ(x))}$ satisfies $\mathrm{Re}\chi(u)\ge1-8\eta$.

Orient each product bit so its one probability $p_i\le1/2$, and write $\ell_i=\log((1-p_i)/p_i)$. Ignore deterministic bits. Independence gives
```
|χ(u)|² = ∏_i (1−4p_i(1−p_i) sin²(uℓ_i/2)).
```
When $\eta\le1/32$, the product is $\ge1-16\eta\ge1/2$. Using $-\log(1-v)\ge v$ and $-\log(1-v)\le2v$ on $[0,1/2]$ then integrating yields
```
Σ_i p_i(1−p_i) min(ℓ_i²,1) ≤ 384 η.
```
Indeed $\int_0^1\sin^2(u\ell/2)du\ge\min(\ell^2,1)/48$: for $\ell\le2$ use $\sin s\ge s/2$, and for $\ell\ge2$ use $1/2-\sin\ell/(2\ell)$.

Round $p_i$ to $1/2$ when $\ell_i\le1$, and to zero otherwise. For the latter, squared Hellinger cost is $2(1-\sqrt{1-p_i})\le2p_i\le4p_i(1-p_i)$. For the former, $p_i\ge1/4$, $1/2-p_i\le\ell_i/4$, and rationalizing differences of square roots bounds the cost by $4(p_i-1/2)^2\le2p_i(1-p_i)\ell_i^2$. Product affinity multiplies, so the rounded product $U_A$ (uniform on one coordinate cube) has $H^2(Q,U_A)\le1536\eta$. Triangle yields $H^2(P,U_A)\le3074\eta$. If $\eta>1/32$, any cube gives the weaker bound $H^2\le2<3074\eta$.

The affinity of uniforms on $S$ and a $k$-cube is $|S\cap A|/\sqrt{m2^k}\le\exp(-|\log m-k\log2|/2)$. As the nearest dyadic distance $d\le(\log2)/2\le1$, $2(1-e^{-d/2})\ge d/2$. Thus $D(P\Vert Q)\ge H^2(P,Q)\ge d/6148$. In the regime $nz\to0$, $H^2(P,U_{S_0})=2(1-\sqrt{P(E=0)})=o(1)$; by the metric triangle, the same ground argument bounds $D(P\Vert Q)$ below by $\delta_n/12296-o(1)$. The label map can be arbitrary throughout.

## 3. Necessity when nz is bounded

Suppose $R_n\to0$ along a bounded-$nz$ subsequence with $z>0$; choose minimizing labels and products $Q$ (the product marginals suffice). $H^2(P^*,Q)\to0$, hence total variation goes to zero and $\log(Q/P^*)\to0$ in $Q$-probability. For the latter, bound the event $|\log(Q/P^*)|>\epsilon$ by $H^2/(1-e^{-\epsilon/2})^2$. The self-information variable
```
S = −log Q(Y) − log Z_n,     Y~Q
```
therefore has mass bounded below in any fixed neighborhood of zero, no mass asymptotically in fixed compact intervals away from zero, and negligible probability below any fixed negative threshold. This follows from its closeness in probability to $tE$ and separation $t\to\infty$. Let $S_0$ be the labeled ground support. Its $Q$-mass stays bounded away from zero, and under $Q$ the event $|S|<1/4$ differs from membership in $S_0$ with probability $o(1)$.

Orient product bits with $p_i\le1/2$. Apart from deterministic shifts, $S$ is a sum of independent $\ell_i B_i$, where $B_i$ is Bernoulli $p_i$. Split into large ($\ell_i>1$) and small ($\ell_i\le1$). Deterministic bits, if present, are fixed. The sum $\Lambda$ of $p_i$ over large bits is bounded: represent each large bit as a fair bit retained independently with probability $2p_i$. Conditional on the retained set and on all small bits, subsets whose weighted sums fall in an interval of width less than one are an antichain (strict inclusion adds more than one), so the probability is at most $2^{-K}\binom K{\lfloor K/2\rfloor}$ by Sperner, where $K$ is the retained count. If $\Lambda$ diverged then $K\to\infty$ in probability by its mean and variance, which would contradict a uniformly positive spike at zero. It follows that the event $A$ of all large bits zero has $Q$-probability at least $\exp(-2\Lambda)$.

The variance $V=\sum_{\mathrm{small}}p_i(1-p_i)\ell_i^2$ is bounded as well. For $|u|\le1$, small-bit characteristic factors bound $|\chi_S(u)|\le \exp(-Vu^2/8)$. Integrate against $1-|u|$ on $[-1,1]$: the inverse kernel $2(1-\cos x)/x^2$ is nonnegative and at least $1/2$ on $|x|<1/4$, so the spike is $O((1+V)^{-1/2})$. Write the small-bit centered sum plus deterministic shift as $X$, so $S=X+W$ with $W\ge0$ the independent large-bit contribution. The shift is bounded: a subsequence tending to $+\infty$ kills the spike by the bounded variance; a subsequence tending to $-\infty$ gives negative mass on $A$. Thus $X$ is tight. Conditional on $A$ it has the law of $S$ there, so bounded-away-from-zero probability of $A$ and the absence of mass on compact sets away from zero force $X\to0$ in probability. The centered small summands have absolute value at most one, so their fourth central moment is $\le V+3V^2$. Bounded fourth moment, bounded shift and convergence in probability give $\mathbb E X^2\to0$ and hence $V\to0$.

Now $Q(A\triangle S_0)\to0$: on $A$ the information is $X=o_P(1)$, while off $A$ it is at least $1+X$. The small bits conditional on $A$ are still product, and their squared Hellinger distance to independent fair bits is at most $2V$ by the coordinate bound and tensorization. So $Q(\cdot\mid A)$ approaches the uniform law on its coordinate cube. Since $Q(A\triangle S_0)\to0$, $\|Q-P^*\|_{\rm TV}\to0$, and $Q(A)$ stays bounded below, it also approaches $P^*(\cdot\mid S_0)=U_{S_0}$ in total variation (restrict the signed measures and normalize by their masses). Two uniform laws within $o(1)$ in total variation must have size ratio $1+o(1)$, by the uniform affinity or the exact overlap formula. Hence $\delta_n\to0$. Any zero-$z$ terms in the subsequence use the argument of Section 2 directly.

## 4. Sufficiency when nz is bounded

Assume $\delta_n\to0$ and choose nearest $k$, $B=2^k$. If $m_0>B$, put $d=(m_0-B)/B=o(1)$ and assign the surplus ground configurations to a block with a special bit one, odds $d$; if $m_0\le B$ no such special bit is required. Use $k$ fair bits and $r=\lceil(\alpha+\epsilon_n)n\rceil$ unit-energy bits, with $\epsilon_n\to0$ slowly enough that $\epsilon_n\gg d+(L+1)/n$ (omit $d$ if no surplus). Give all remaining bits the energy $L+1$, where $L=\lfloor\log n\rfloor$. There are enough coordinates: $k/n\to\log_2\phi<.7$, $\alpha<.2$.

For $1\le e\le L$ the unit-energy layer with special bit zero has capacity $B\binom re\ge (B/e!)(r-L)^e\ge m_e$ by the sharp shell bound. Group assignments for these energies and the ground are disjoint. In the ground use as many as possible with the special bit zero; if there is a surplus it fits in that bit's one block since $d=o(1)$. Complete the unused labels arbitrarily. $Z_Q$ has base factor $B$ when $m_0\le B$ and factor $B(1+d)=m_0$ otherwise. Since $rz=\alpha nz+o(1)$, $\log(Z_Q/Z_n)=o(1)$. The energy cost is zero except on the surplus (bounded by $d\log(1/d)$ in log units) and on $E>L$, with error $o(1)$ from the factorial tail and $tJ\le n(L+1)t+n\log2$ (use $d\ge1/B$ if it exists). This proves sufficiency. For $z=0$, a cube when $m_0\le B$ and a cube plus surplus splitter when $m_0>B$ similarly give bounds $\log(B/m_0)$ and $\frac d{1+d}\log(1/d)$ with $d=(m_0-B)/B$ respectively.

## 5. Cold with a diverging mean: sparse-defect construction

Assume $1\ll\rho=nz\le n^{1/3}$, and take $L=\lceil12\rho+12\log n\rceil$. Put $k=\lfloor\log_2 m_0\rfloor$, $B=2^k$, $d=\log(m_0/B)\in[0,\log2)$. Use $k$ fair bits, one splitter of odds $\rho^{-1/8}$, and
```
r = ceil(α n+(d+ε)/z),     ε=10ρ^(−1/4)+C L ρ/n
```
unit-energy bits, with sufficiently large fixed $C$; $\epsilon\to0$ and $r/n\to\alpha$. Unused bits have energy $L+1$. From the sharp shell bound, for all $1\le e\le L$,
```
B binom(r,e)/m_e ≥ exp(−d + e log((r−L)/(α n)) − C₀e(L+1)/n).
```
Choosing $C$ large gives the logarithmic coefficient of $e$ nonnegative and at least $(d+\epsilon/2)/(\alpha\rho)$, using $\log(1+x)\ge x-O(x^2)$ for $x=O(1/\rho)$. Thus both splitter blocks together suffice for every layer through $L$ (including ground), and the zero splitter block alone suffices for $e\ge\alpha\rho(1-\rho^{-1/4})$ through $L$. Chebyshev with mean $\alpha\rho+o(1)$ and variance $O(\rho)$ shows the small-energy events that might need the splitter have probability $O(\rho^{-1/2})$. Their log-energy cost is at most $\log\rho/8$ per event. The high tail $E>L$ has probability $O(n^{-10})$, and arbitrary completion of the labels costs at most $nt(L+1)+\log\rho/8=O(n^3)$ there. Finally
```
log(Z_Q/Z_n) = −d + rz − α nz + O(nz²) + o(1)
             = ε + o(1).
```
This proves vanishing uniformly in the dyadic phase throughout this regime.

## 6. Cold with a diverging mean: denser defects

Use this construction when $\rho\ge n^{1/3}$ and $z\to0$. Let $b_j(z)=\log(1+z^j)$, $p_j=z^j/(1+z^j)$. Choose real $u,v$ solving
```
u b₁ + v b₂ = f(z)−f(0),
u p₁ + 2v p₂ = z f′(z).
```
The determinant is $z^3(1+O(z))$ and Taylor expansion (subtract the equations for the second coefficient) gives $u\to\alpha$, $v\to(\alpha+f''(0))/2=\beta_2$. Here
```
f″(0)=2/(5√5 φ)−α²,
0.170<α<0.171,   0.126<β₂<0.127,   α+β₂<0.298.
```
For example, use $2.2360679<\sqrt5<2.2360680$ to check the strict rational bounds. Since $\phi^{10}=55\phi+34<128$, $\log_2\phi<.7$. Thus the available unfixed coordinates exceed the sum of the two limiting hot fractions.

Use $k=\lfloor\log_2 L_n\rfloor$ fair bits and $r_1,r_2$ bits of energies 1 and 2, where $r_1$ is $nu+(\log L_n-k\log2)/b_1$ rounded to a nearest integer and $r_2$ is $nv$ rounded. Give the rest energy $n+1$. Then $r_1/n\to\alpha$, $r_2/n\to\beta_2$, $\log(Z_Q/Z_n)=O(z)+O(c^n)$, $\mu_Q-\mu_P=O(1)$, and both variances are $\alpha\rho+O(z\rho+1)$.

We give details of the local estimate needed for rank coupling. Let $U$ denote either $E$ under $P$ or $J$ under $Q$; write $p_U(j)=\Pr(U=j)$, $\mu_U$ and $\sigma_U^2$ for its mean and variance, and $s=(j-\mu_P)/\sqrt\rho$. For any fixed $A$, uniformly on $|s|\le A\sqrt{\log n}$,
```
log p_U(j) =
 −(1/2)log(2π σ_U²) − (j−μ_U)²/(2σ_U²)
 + O_A((1+|s|³)/√ρ).
```
To prove it, the centered log-mgf has derivatives of orders two and three bounded by $C\rho$ on a fixed disk after its linear term, by the two analytic partition functions. For $Q$ even the energy-$n+1$ terms are negligible on this disk. For $P$, real tilts $|h|$ small replace $z$ by $ze^h$. The real part of $f(ze^{h+i\theta})-f(ze^h)$ is at most $-c z(1-\cos\theta)$: the linear coefficient $\alpha$ is positive, and higher-series terms are $O(z^2(1-\cos\theta))$ using $1-\cos j\theta\le j^2(1-\cos\theta)$. The other eigenvalue contributes $O(c_1^n)$. For $Q$, the linear number of unit-weight bits directly gives this same characteristic function bound, with $\rho$ replacing $z$ in the exponent after taking the product. Tilt at $h=(j-\mu_U)/\sigma_U^2$. The tilted mean and variance are $j+O(1+s^2)$ and $\sigma_U^2+O(\sqrt\rho(1+|s|))$. Fourier inversion at the mean gives its mass $1/\sqrt{2\pi\sigma_U^2}+O((1+s^2)/\rho)$: for $|\theta|$ small compare the exponential to the centered Gaussian, dominated after interpolation by
```
C e^(−cρ θ²) [(1+s²)|θ| + √ρ(1+|s|)θ² + ρ|θ|³],
```
and use the characteristic bound away from zero. Reversing the tilt contributes the displayed Gaussian exponent with cubic error. The estimates hold on a slightly enlarged window as needed. Chernoff similarly yields subgaussian tails up through this window, and the probability outside can be made $O(n^{-M})$ for any fixed $M$ by choosing $A$ large.

Let $N_U(j)$ count labels at energies at most $j$. The exact geometric sum
```
N_U(j)=Z_U z^(−j) Σ_(i≥0) z^i p_U(j−i)
```
is $Z_U z^{-j}p_U(j)(1+O(z))$ on this window. Terms with $i\le B_0\log n$ have $p_U(j-i)/p_U(j)\le2$ by the local formula (with $n^{1/3}\le\rho$); for the other terms use geometric decay and the polynomial lower bound for $p_U(j)$. Similarly $N_U(j+1)/N_U(j)\ge 1/(2z)$ inside the window. In particular, writing $\xi_j=\log(N_Q(j)/N_P(j))$,
```
|ξ_j| ≤ C_A[z(1+s²) + (1+|s|³)/√ρ].
```

Match ordered ranks, sorting from low to high energy. For $|s|\le(A/2)\sqrt{\log n}$ the maximal upward displacement is at most $1+2|\xi_j|/t$, rounded up if needed: start from $N_Q(j)$ and use the adjacent growth at least $e^{t/2}$ until reaching $N_P(j)$, an index shift much smaller than the margin of the larger window. For $|s|\le K$ where $K^2=C_0\log t$, $\xi_j=o(1)$ uniformly, so upward displacement is at most one. Upward mismatches at source energy $j$ number at most $(N_P(j)-N_Q(j))_+$. Multiplying by $z^j/Z_n$ and using $N_P(j)z^j/Z_n\le(1+O(z))p_E(j)$ gives total contribution to $t\mathbb E (J-E)_+$ on this part at most
```
O(t [z(1+K²) + (1+K³)/√ρ]) = o(1).
```
Here $t\le\log n$ eventually and $t z\log t\to0$. On the intermediate window $K<|s|\le(A/2)\sqrt{\log n}$ the displacement bound contributes at most $O(t\Pr(|s|>K)+z+\rho^{-1/2})=o(1)$, using bounded Gaussian-tail moments through the window and choosing $C_0$ large. Beyond the window, $J\le n(n+1)$ and the high-probability estimate $O(n^{-M})$ for large fixed $M$ bounds the remaining contribution. Thus $D(P^*\Vert Q)\le\log(Z_Q/Z_n)+t\mathbb E(J-E)_+\to0$. This proves the remaining part of the main theorem.

## 7. Consequences and scope

$\log_2\phi$ is irrational: a positive power $\phi^a=2^b$ would have field norms of absolute values 1 and $4^b$ respectively. Hence the fractional parts of $n\log_2\phi$ are equidistributed (geometric sums and Weyl), as are those of $\log_2 L_n=n\log_2\phi+O(\phi^{-2n})$. Infinite subsequences approach a dyadic phase from either side, while infinitely many phases stay away. For a uniformly bounded expected-defect parameter, necessity shows that the latter subsequences have strictly positive lower limit of redundancy (otherwise select a further zero subsequence). Along phase-aligned subsequences sufficiency yields zero. For arbitrary oscillations of $nz$, sequential compactness in $[0,\infty]$ gives assertion 3.

The proof does not give the exact positive redundancy limit at each nonzero dyadic phase, nor a sharp convergence rate in the transition $nz\to\infty$. It gives an exact zero-vs-nonzero-asymptotic criterion and explicit constructions throughout the low-temperature regime; fixed-temperature novelty and current official eligibility are not asserted.

## 8. Sharp asymmetry at exact zero temperature

Here is a refinement for arbitrary uniform sources. Let $R(m,n)$ be the optimal redundancy of uniform $m$-point support in an $n$-cube, where $2^n\ge m$. Let $B=2^k$, and suppose $m/B\to1$, $m\ne B$. Uniformly in the ambient dimension,
```
m<B, s=(B−m)/B:  R(m,n)=log(B/m)+O(s² log(1/s)),
m>B, s=(m−B)/m:  R(m,n)=s log(B/(m−B))+O(s² log(1/s)).
```
At $m=B$ the optimum is zero. Thus the leading cost approaching the same degree of dyadic matching from above is larger by a logarithmic factor. For $m=L_n$ this applies to both types of arbitrarily well-aligned phase subsequences.

The upper bounds are the cube and cube-plus-overflow constructions in Section 4. Let $P=U_S$ be an optimum and $Q$ its product marginals. These upper bounds imply $R=o(1)$, so by Section 2 the rounded cube $A$ has $H^2(P,U_A)=O(R)$ and size $B$ for all sufficiently small $s$: its dyadic size must have ratio $1+o(1)$ to $m$, and only the displayed $B$ is possible. Set $a=P(A^c)$ and $b=|A\setminus S|/B=1-(1-a)m/B$; then $a=O(R)$ since $H^2(P,U_A)\ge a$. Let $F$ denote the fair coordinates of $A$ and $H$ the rare coordinates (all zero on $A$). Put $P_0=P(F\mid A)$ and $P_1=P(F\mid A^c)$ when the latter exists. On $A$, the uniform law on the complement of its holes has marginal bias equal to $-b/(1-b)$ times the bias of the uniform law on the holes.

For a Bernoulli bias $v$ from $1/2$, its divergence to fair is between $2v^2$ and $4v^2$ (Pinsker and the chi-square upper bound). For any distribution on the $k$ fair coordinates the sum of marginal divergences to fair is at most the joint divergence to uniform. The hole law has joint divergence $\log(1/b)$, so $\sum_i v_{0,i}^2\le C b^2\log(1/b)$, interpreting the zero case by continuity. The outside fair law satisfies
```
D(P₁||U_B) ≤ log(B/(am)) + H(H | Aᶜ),
```
since $P(\cdot\mid A^c)$ is uniform on $am$ labels. Therefore $\sum_i v_{1,i}^2$ is at most half the right side. The actual fair-coordinate bias is $(1-a)v_{0,i}+a v_{1,i}$, whose square is at most $2v_{0,i}^2+2a^2 v_{1,i}^2$. Finally let $G=\sum_{i\in H} H(P_i)$. We have $G\ge H(P_H)=h(a)+aH(H\mid A^c)$ since $H$ determines membership in $A$. The exact expression $R=\log(B/m)+G-\sum_{i\in F}D(P_i\Vert\mathrm{fair})$ now gives
```
R ≥ log(B/m)+(1−Ca)G−C[b² log(1/b)+a² log(1/a)].
```
All constants here are absolute for $m/B$ near one and $a$ small, and conventions at zero are continuous.

If $m<B$, $a=O(s)$ by the upper bound, and $b=s+(1-s)a=O(s)$. Drop the nonnegative rare term to obtain the asserted lower bound. If $m>B$, $a\ge s$, $b=(a-s)/(1-s)\le2a$. Replacing $G$ by $h(a)$ gives $R\ge\log(B/m)+h(a)-C'a^2\log(1/a)$. For sufficiently small $a$, the last two terms as a function of $a$ are increasing, so use $a=s$. The identity $\log(B/m)+h(s)=s\log(B/(m-B))$ finishes the proof. No assertion that binary initial segments are always globally optimal is needed.

**Finite cross-check.** Minimize uniform redundancy over order ideals: coordinate-compress a singleton pair to the zero side once that coordinate is oriented with one marginal at most $1/2$. This lowers that marginal and preserves all others. Compression in a second coordinate preserves earlier down-closure (sections become the union and intersection of two earlier down-closed sections). Every support therefore has an at-least-as-good down-closed representative. For an ideal of size $m$, if the coordinate counts are $c_i$, minimizing redundancy is exactly maximizing the integer $\prod_i c_i^{c_i}(m-c_i)^{m-c_i}$, with $0^0=1$. Exhaust over all ideals through six coordinates by the section rule $I_1\subseteq I_0$, and independently over all supports through four coordinates. The finite replay finds ordinary initial binary segments optimal in these ranges, not a theorem for larger $n$.

## 9. Strict positivity at every finite size and finite nonzero temperature

For $n\ge3$ and $0<z<1$ the optimal redundancy is never literally zero. In fact,
```
R_n(z) ≥ (z^n/Z_n(z)) (1−e^(−t/8))²,      t=−log z.
```
Indeed if $D(P^*\Vert Q)$ were smaller for a product $Q$, the pointwise bound $H^2(P^*,Q)\le D$ and $P^*(y)\ge z^n/Z_n$ would imply $|\log(Q(y)/P^*(y))|<t/4$ at every label. For the upper side use $2-e^{-t/8}\le e^{t/8}$. A full-support product satisfies $Q(y)Q(\bar y)=\prod_i p_i(1-p_i)$ constant under bitwise complement. Thus all the integer sums $E(y)+E(\bar y)$ lie in the same open interval of length one; they must be identical. The extremes $0,n$ force this sum to be $n$. But there are words of energy one and none of energy $n-1$, as the run counting shows (or a single zero already removes two bonds). Contradiction. This bound is not asserted sharp for fixed positive temperature in the large-$n$ limit.
