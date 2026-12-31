# Fixed-ratio finite differences for Green 87

**Research-stage paper.** Wider, dot + GPT-6.2 Sol (max), 2026-12-31. This is a consequence of the published asymptotic framework at **fixed positive relative step length**, not a proof of Cameron's adjacent monotonicity conjecture. No official submission.

Let $p(k)$ be the limiting probability that a uniform permutation has an invariant subset of cardinality $k$. Let $\Delta_s$ be the forward difference with positive integer step $s$. The following fixed-relative-step statement sharpens the qualitative information obtained from the first-order asymptotic alone.

**Theorem.** For every fixed $\varepsilon>0$, for all sufficiently large integers $k$ and **all** integers $s\ge\varepsilon k$, one has
$$
(-1)^r\Delta_s^r p(k)>0\qquad (1\le r\le15).
$$
In particular, $p(k+s)<p(k)$ uniformly in the unbounded range $s\ge\varepsilon k$. If some sequence $k_j\to\infty$ and positive steps $s_j$ violates any one of these signs, then $s_j/k_j\to0$. The result does not assert that the cutoff for $k$ is effective or that steps $s=1$ work.

## 1. The Green–Sawhney input

We invoke [Green–Sawhney, *The proportion of permutations fixing a k-set*, arXiv:2604.28116v1](https://arxiv.org/abs/2604.28116), Theorem 1.1 and §10. They give
$$
p(k)=(1+o(1))\,F(k),\qquad
F(x)=x^{-\delta}(\log x)^{-3/2}\, f(\log_2 x)\quad(x>1),
$$
where $f$ is smooth, positive, periodic of period one, and
$$
\ell=\log 2,\qquad c=-\frac{\log\ell}{\ell},\qquad
\delta=1-\frac{1+\log\ell}{\ell}.
$$
Their $f$ is a positive constant times $g*\mu*\mu'$, with finite nonzero positive Borel measures. For the normalization $\tilde f=f/(c_0\mu(\mathbb R/\mathbb Z)\mu'(\mathbb R/\mathbb Z))$, the convolution formula gives
$$
\widehat{\tilde f}(0)=\widehat g(0),\qquad
|\widehat{\tilde f}(m)|\le|\widehat g(m)|,\qquad
\widehat g(m)=-\frac1\ell\,\Gamma(-c+i\omega m),\quad
\omega=\frac{2\pi}{\ell}.
$$
The last identity is Green–Sawhney (10.1). Their small uniform amplitude bound is not used for derivatives. We bound the frequency-weighted terms directly.

## 2. Rational enclosures and the frequency tail

The rational certificate checks
$$
0.693147<\ell<0.693148,\quad 0.528<c<0.530,\quad
0.086<\delta<0.087,\quad 9<\omega<9.07,\quad
a:=\exp(-\pi^2/\ell)<a_0:=66/10^8.
$$
For $\pi$ we use the Machin identity and alternating arctangent series. The identity follows by applying the tangent addition formula to $4\arctan(1/5)-\arctan(1/239)$, an angle between $0$ and $\pi/2$ whose tangent is one. The logarithmic intervals use the partial positive series $2\sum_{j\ge0} t^{2j+1}/(2j+1)$ for $t=(x-1)/(x+1)$, with a geometric bound on the omitted terms (apply inversion for $x<1$). A positive Taylor truncation lower-bounds any needed exponential before taking reciprocals. No floating-point gamma values enter the certificate.

For $m\ne0$ put $t=\omega |m|>9$. Use the recursion $\Gamma(-c+it)=\Gamma(1-c+it)/(-c+it)$. Rotate the positive ray for the integral defining $\Gamma(1-c+it)$ into the ray of angle $\theta=\pi/2-1/(2t)$, in the first quadrant. This uses the branch $\arg z\in[0,\theta]$; the small circular arc vanishes because $1-c>0$, and the large one vanishes because $\cos\theta>0$. Under $z=re^{i\theta}$ the factor from the power together with $dz$ has modulus **$e^{-t\theta}$**, not $e^{+t\theta}$. Taking absolute values on the rotated ray gives
$$
|\Gamma(-c+it)|\le
\frac{e^{-t\theta}(\cos\theta)^{-(1-c)}\,\Gamma(1-c)}{t}.
$$
Use conjugation for negative frequencies. Now $\cos\theta=\sin(1/(2t))\ge (9/10)/(2t)$ by the elementary small-angle Taylor bound. Also $\Gamma(1-c)\le 1/(1-c)+e^{-1}<100/47+3/8$ by splitting its positive integral at $1$, $e^{1/2}<5/3$, $(20/9)^{1-c}<3/2$, and $t^{-c}<1/3$. The two elementary bounds on $e$ follow from its positive series and geometric tail (in particular $8/3<e<25/9$). Dividing by $\ell$, the prefactor is strictly bounded above by
$$
\frac{(100/47+3/8)(5/3)(3/2)}{3(693/1000)}
=\frac{588125}{195426}<\frac{301}{100}.
$$
Hence $|\widehat g(m)|<(301/100) a_0^{|m|}$ for $m\ne0$. The denominator factor $t^{-1}$ after the gamma recursion is essential for this particular sharper bound.

We use $\widehat g(0)>5$. From the real integral in Green–Sawhney (10.4),
$$
\ell\,\widehat g(0)=\int_0^\infty u^{-c-1}(1-e^{-u})\,du.
$$
On $[0,1]$, replace $c$ by its lower bound $528/1000$ in the positive density and $1-e^{-u}$ by the alternating Taylor polynomial through degree six, which is a lower bound. On $[1,\infty)$ the part without the exponential integrates to $1/c\ge100/53$. The part with the exponential is at most $\int_1^\infty u^{-3/2}e^{-u}du$. Use $u=v^2$, upper left-endpoint rectangles on $1\le v\le3$ for $2v^{-2}e^{-v^2}$, and the tail bound $e^{-9}$. The exact two audits use meshes $1/10$ and $1/20$, respectively; both give an integral lower bound greater than $5(0.693148)$ on the right-hand side. Thus the claimed mean bound does not rely on the numerical gamma estimate in the paper.

For $j=0,\ldots,14$ the rational factors $K_j$ are the following integers divided by $100$:
$$
908,914,931,959,995,1040,1093,1152,1216,1284,1357,1433,1512,1593,1676.
$$
Their squares strictly exceed $(j+0.087)^2+9.07^2$, so $|\delta+j-i\omega m|\le |m| K_j$ for $m\ne0$. For $0\le r\le15$ the weighted nonzero Fourier contribution is bounded by
$$
U_r=\frac{(602/100)\,a_0\,\prod_{j<r}K_j}{1-2^r a_0}.
$$
Indeed $|m|^r\le (2^r)^{|m|-1}$ for nonzero $m$, so the two-sided geometric tail gives this bound. In particular the proof does not truncate at the first mode. The denominator is positive throughout. The two exact audits and Lean kernel inequalities give
$$
U_r<\frac{49}{50}\,L_r,\qquad L_r=5\prod_{j<r}(0.086+j) .
$$
At $r=15$ the computed rigorous upper ratio is below $0.974626$ (rounded upward), leaving more than $2\%$ even at the weakest certified order.

## 3. What these derivative signs do and do not prove

Let $b(x)=x^{-\delta}\tilde f(\log_2 x)$. Its frequency-$m$ summand is a multiple of $x^{-\delta+i\omega m}$; the $r$th derivative multiplies it by $\prod_{j<r}(-\delta-j+i\omega m)$ and divides by $x^r$. Summable exponential bounds justify termwise differentiation on every compact subinterval of $x>0$. The normalized mean term has alternating sign and positive magnitude $\widehat g(0)\prod_{j<r}(\delta+j)x^{-\delta-r}$. Its normalized coefficient exceeds $L_r$. The total absolute size of the other differentiated terms is at most $U_r x^{-\delta-r}$. Consequently
$$
(-1)^r b^{(r)}(x) \ \ge \ (L_r/50) x^{-\delta-r}\qquad (0\le r\le15).
$$
The factor $(\log x)^{-3/2}$ on $x>1$ has derivatives with alternating signs: it is
$$
\frac1{\Gamma(3/2)}\int_0^\infty u^{1/2}x^{-u}\,du.
$$
Differentiation under this integral is permissible on compact subintervals of $x>1$ because each derivative only adds a polynomial factor in $u$ against exponential decay. Leibniz's rule and the term with all derivatives applied to $b$ now give a fixed positive constant $c_r$ such that
$$
(-1)^r F^{(r)}(x)\ge c_r x^{-\delta-r}(\log x)^{-3/2}\qquad (x>1).
$$
The normalization of $f$ merely restores a positive constant here.

For integer $k>1$ and $s\ge\varepsilon k$, the $r$th difference of the smooth profile is
$$
(-1)^r\Delta_s^r F(k)=
  \int_{[0,s]^r}(-1)^r F^{(r)}(k+t_1+\cdots+t_r)\,dt_1\cdots dt_r.
$$
The integrand is nonnegative on the full cube. Restricting to $[0,\varepsilon k]^r$ and bounding the argument by $(1+r\varepsilon)k$ produces the lower bound
$$
c_r \varepsilon^r (1+r\varepsilon)^{-\delta-r}
  k^{-\delta}\big(\log k+\log(1+r\varepsilon)\big)^{-3/2}.
$$
If $M=\max f$, then $F(k)\le M k^{-\delta}(\log k)^{-3/2}$. For $k\ge 1+r\varepsilon$, the lower bound therefore exceeds a positive constant (depending only on $r,\varepsilon$ and the fixed $f$) times $F(k)$: a factor $2^{-3/2}$ already bounds the ratio of the logarithmic terms below. This lower bound does not degenerate with $k$ or with arbitrarily large $s/k$. For $r=1$ specifically, it is just integration of $-F'$ from $k$ to $k+\varepsilon k$ inside the longer interval, so no upper restriction on the step is hidden.

For the actual discrete sequence, the source theorem says $p(j)=F(j)(1+\eta_j)$ with $\eta_j\to0$ **along the full integer sequence**. Thus $\eta^*(k)=\sup_{j\ge k}|\eta_j|\to0$, uniformly on the whole tail, not just a fixed-ratio interval. Since $F$ is decreasing,
$$
|\Delta_s^r(p-F)(k)|\le \sum_{j=0}^r\binom rj|\eta_{k+js}|\,F(k+js)
                   \le 2^r\eta^*(k)F(k).
$$
This error is eventually smaller than the positive relative lower bound just proved, uniformly in $s\ge\varepsilon k$, establishing the theorem. For $s=o(k)$ the fixed subcube is unavailable and the derivative main term can be smaller than the unknown error; in particular this does **not** transfer the derivative sign to adjacent differences.

## 4. Prior art and evidence

Green–Sawhney prove the asymptotic, gamma Fourier identity, and tiny amplitude oscillation; those facts are prior. The evaluated higher-frequency-weighted derivative envelope and the consequent fixed-relative-step difference signs are the portion derived here. [Veljjanoski's exact finite computation](https://github.com/veljjanoski/green87-fixing-k-set) checks adjacent steps through its published range $k\le121$; no new neighboring comparison is claimed. The theoretical asymptotic and that independent finite range do not bridge the unresolved sublinear steps.

Python Fraction and Node BigInt use separate endpoint enclosures and integral meshes. Both verify all exact rational inequalities, including at order $15$. Lean 4.33.1 Init verifies the integer cross-product margin for all $0\le r\le15$, positive tail denominators, and rational-factor squares; it does not formalize the gamma contour, asymptotic proof or open OMA conjecture. See [actual logs](RUNS.txt) and [official preflight](Preflight.md).
