# Three outcomes: what does a degree limit cost in inverse Fisher information?

**Research note, 14 December 2026.** This note is separate from the proposed short Lean proof of the much narrower [Left to Solve MO-111562 statement](https://lefttosolve.com/p/mo-111562). It makes no priority claim. The real-variable results below are pencil-and-paper deductions, not claimed to have passed an official checker. Exact algebraic portions and numerical stress tests are listed at the end.

## 1. Reduction and results

Write $0<\delta<1$. On $(-\delta,\delta)$ consider a strictly positive differentiable distribution on $-1,0,1$ of mean $x$ at parameter $x$. Also consider the stricter variant in which positivity is required on the **closed** interval. Differentiability at endpoints can be interpreted by extension; the examples below extend. The answer does not change if we impose the original bound $|y-x|\le2$ on measurement errors: it is automatic. The deterministic uncertainty radius at $0$ is $\delta$ whether or not the endpoints are included.

Normalization and unbiasedness give exactly
$$p_-(x)=\tfrac12(s(x)-x),\quad p_0(x)=1-s(x),\quad p_+(x)=\tfrac12(s(x)+x),\qquad |x|<s(x)<1.$$
Let $A=s(0)$, $B=1-A$, $T=|s'(0)|$. Reflection $s(x)\mapsto s(-x)$ lets us take $s'(0)=T$. Direct substitution in $\sum p'_i(0)^2/p_i(0)$ gives
$$I(0)=\frac{1+T^2}{A}+\frac{T^2}{B}=\frac{B+T^2}{AB},\qquad r=I(0)^{-1}=\frac{AB}{B+T^2}\in(0,1).$$
The degree bound on $s$ is equivalent to the same bound on all three probabilities when the bound is at least one.

| Family | Possible $r$, open interval | Possible $r$, closed interval |
|:--|:--|:--|
| Affine | $[\ell,1)$ | $(\ell,1)$ |
| Degree at most two | $(q,1)$ | $(q,1)$ |
| Smooth, even when $s$ must be a quotient of quadratics | $(0,1)$ | $(0,1)$ |

Here $\ell=\delta^2(1+\delta)/(1-\delta+2\delta^2)$ and $q=(1-\sqrt{1-\delta^2})/2$. The official interval is **open** and $\delta=1/4$, hence $\ell=5/56$ is attainable, while $q=(4-\sqrt{15})/8$ is not. The official statement only asks for $1/4<r<1$, covered by $s(x)=r$.

For either interval convention, let $R_d(\delta)$ be the infimum of $r$ with degree at most $d\ge1$. The higher-degree result proved in §§3–4 is
$$\boxed{R_d(\delta)=\frac{\delta^2}{d^2}\left(1+\frac{4\delta}{\pi}\frac{\log d}{d}+O\!\left(\frac1d\right)\right).}$$
The implicit constant is absolute, **uniform for $0<\delta<1$**, and $\log$ is natural. No claim at $\delta=1$ itself is needed. In particular the coefficient at $\delta=1/4$ is $1/\pi$.

## 2. Low-degree thresholds

### Affine

For $s=A+Tx$ the endpoint conditions are $A\ge\delta(1+T)$ and $B\ge\delta T$, with strict inequalities in the closed version. Thus $T^2\le B\min(A-\delta,B)/\delta^2$ and
$$\frac1r\le \frac{\delta^2+\min(A-\delta,1-A)}{A\delta^2}.$$
This last quantity increases up to $A=(1+\delta)/2$ and decreases afterwards. Equality at the maximum requires that $A=(1+\delta)/2$ and $T=(1-\delta)/(2\delta)$. At this $A$, varying $T$ continuously down to $0$ realizes the entire range from $\ell$ to $(1+\delta)/2$, omitting the lower end only when the endpoints must be strictly positive. Larger values use $A=r,T=0$.

### Quadratic

Let $s(x)=A+Tx+kx^2$. Write $H=1-q$, so $4qH=\delta^2$, $q<\delta/2$, $H>1/2$. Even in the open case, continuity supplies weak boundary inequalities. Comparing $s(\delta)\le1$ to $s(-\delta)\ge\delta$ gives $2\delta T\le1-\delta$. We prove $(A-q)B>qT^2$.

1. If $A\le1/2$ and $2A\le\delta(1+T)$, test $s(-x)\ge x$ at $x=2A/(1+T)$, obtaining $4Ak\ge(1+T)^2$. Since $k\delta^2\le B-\delta T$, we have $AB\ge qH(1+T)^2$. In particular $A\ge q$ and equality would require $T=0$. But $2q<\delta$ would make the first test strictly interior and hence strict. Thus $A>q$. Moreover $qT\le\delta(1-\delta)/(8H)<2H$. Consequently $H(1+T)^2-(B+T^2)=A-q+T(2H-qT)>0$, as desired.
2. If $A\le1/2$ and $2A>\delta(1+T)$, we have $\delta^2T^2<A(1-\delta)$ and $q/A<\delta/(2H)$. Hence
   $$4H(A-q)B>2(2H-\delta)AB\ge(2H-\delta)A>(1-\delta)A>\delta^2T^2.$$
3. If $A\ge1/2$ and $2B>\delta T$, then $\delta^2 T^2<B(1-\delta)$. Thus $r>A\delta^2/(\delta^2+1-\delta)\ge\delta^2/2>q$.
4. If $A\ge1/2$ and $2B\le\delta T$, then $T>0$ and $s(2B/T)\le1$ gives $4Bk\le-T^2$. Combining this with $k\delta^2\ge\delta(1+T)-A$ yields
   $$\delta^2T^2\le4B(A-\delta(1+T))\le4B(A-\delta)<4H(A-q)B.$$
   The last comparison follows from $\delta-Aq-\delta^2/4>0$, since $q<\delta^2/2$.

Conversely let $A=r>q$ and $T=0$. When $A\le\delta/2$, we have $4AB>\delta^2$; take $1/(4A)<k<B/\delta^2$. Then $A-x+kx^2>0$ by its discriminant and $s<1$ even at the endpoints. When $A>\delta/2$, choose
$$\max(0,(\delta-A)/\delta^2)<k<\min(1/(2\delta),B/\delta^2).$$
The interval is nonempty because $\delta<1$. The function $A-x+kx^2$ decreases up to $\delta$, where it is positive. This proves sufficiency with strict endpoint bounds.

### Smooth rational

In fact every $A\in(0,1)$ and $T\ge0$ can be prescribed simultaneously. Let $h=(1+\delta)/2$ and
$$s(x)=\frac{A+Tx+hCx^2}{1+Cx^2},\qquad C>\max\left(\frac{(1+T)^2}{4A(h-\delta)},\frac{T^2}{4B(1-h)}\right).$$
The numerators of $s(x)-|x|$ and $1-s(x)$ are bounded below on the closed interval by $A-(T+1)|x|+C(h-\delta)x^2$ and $B-T|x|+C(1-h)x^2$, respectively. Both quadratics are strictly positive. Thus even with the **central law fixed** the inverse information ranges over $(0,A]$. With $A$ free, choose $A=r,T=0$. The degree-two rational claim is for the common scalar $s$; the $p_\pm$ numerators themselves may have degree three.

## 3. Lower bound at every degree via shifted interpolation

Define
$$C_d=\frac1d\sum_{k=1}^{d-1}\left|\cot\frac{\pi k}{d}\right|,\qquad D=d-\delta C_d.$$
We first prove the **finite** bound
$$R_d(\delta)\ \ge\ \frac{\delta^2}{D^2+\delta^2}.\tag{1}$$
The empty sum is zero. Set $P(t)=s(\delta\sin t)$; this is a real trigonometric polynomial of degree at most $d$. We have $P(0)=A$, $P'(0)=\delta T$, and on the entire circle
$$\delta|\sin t|\le P(t)\le1.$$
Endpoint limits justify the weak inequalities also in the open version.

Pick $0<\phi<\pi$ with $\sin^2(\phi/2)=A$. Use the comparison wave $E(t)=(1-\cos(dt+\phi))/2$; it satisfies $E(0)=A$ and $E'(0)=d\sqrt{AB}$. Its extrema occur at $t_j=(j\pi-\phi)/d$, $j=0,\ldots,2d-1$, none congruent to zero. Put $Q=P-E$. The cardinal functions
$$L_j(t)=\frac{(-1)^j}{2d}\sin(dt+\phi)\cot\!\left(\frac{t-t_j}{2}\right)$$
have $L_j(t_i)=1$ for $i=j$ and $0$ otherwise (use the removable limit). Indeed for $u=t-t_j$, the numerator simplifies to $\sin(du)\cot(u/2)=1+2\sum_{k=1}^{d-1}\cos(ku)+\cos(du)$ by telescoping. Thus $Q-\sum_j Q(t_j)L_j$ is a multiple of $\sin(dt+\phi)$: a degree-$d$ trigonometric polynomial vanishing at these $2d$ points has at most this one-dimensional freedom, by multiplying by $z^d$ with $z=e^{it}$ and comparing ordinary polynomials.

Apply $f\mapsto f'(0)-d\cot(\phi)f(0)$; it kills this remaining multiple. Because $Q(0)=0$,
$$\delta T-d\sqrt{AB}=-\frac{\sin\phi}{4d}\sum_{j=0}^{2d-1}\frac{(-1)^j Q(t_j)}{\sin^2(t_j/2)}.$$
Every summand on the right before the minus sign is nonnegative. At even $j$, $E(t_j)=0$ forces the stronger inequality $Q(t_j)\ge\delta|\sin(t_j)|$. Discarding odd terms therefore gives
$$\delta T\le\sqrt{AB}\left(d-\frac{\delta}{d}\sum_{k=0}^{d-1}\left|\cot\!\left(\frac{\pi k}{d}-\frac{\phi}{2d}\right)\right|\right).\tag{2}$$

Crucially, the shifted nodes do **not** cost the logarithmic coefficient. For $1\le k<d$, the shifted arguments lie in $(0,\pi)$. Pair $k$ with $d-k$. Symmetry and convexity of $|\cot x|$ on $(0,\pi)$ give a lower bound by the **unshifted** sum over these indices (the middle term for even $d$ was zero unshifted). Convexity follows by differentiating on either side of $\pi/2$ and noting the upward slope jump there. The $k=0$ summand divided by $d$ is at least $\cot(\phi/2)=\sqrt{B/A}$, since $x\cot x$ decreases on $(0,\pi/2)$. Consequently
$$\delta(T+B)\le D\sqrt{AB}.$$
Squaring and using $T^2+B=(T+B)^2+AB-2TB$ gives $\delta^2(T^2+B)\le(D^2+\delta^2)AB$, proving (1).

Finally $\cot x=1/x+O(1)$ uniformly for $0<x\le\pi/2$ by continuity of the difference at zero. Pairing the unshifted summands now yields
$$C_d=\frac2\pi\log d+O(1).$$
In (1) this gives the claimed two terms as a lower bound, with remainder of magnitude $O(1/d)$ inside the parentheses.

## 4. Upper bound by damped amplitude, not averaged probabilities

It matters to average **cosine amplitudes before squaring**. The damping must dominate the lower obstacle at all the off-center zeros, without losing more curvature at the origin than the cotangent term predicts.

### Explicit parameters

Take $n=\lfloor d/2\rfloor-2\ge512$, $N=\lfloor n/2\rfloor$, $H_N=\sum_{j=1}^N1/j$ and set
$$h=1-\frac{1-\delta}{n},\qquad \eta=\frac{\delta}{h},\qquad a=\frac{\eta}{2\pi},\qquad M=n^2-4anH_N-160n.$$
Then $\delta<h<1$, $\eta<1$, and $M>n^2/2$ by $H_N\le1+\log n$ and $n\ge512$. We construct an even polynomial achieving
$$R_d(\delta)\ \le\ A=\frac{(1+3/n)\delta^2}{4M}.\tag{3}$$
In particular $0<A<1/n$ and $h-A>1-2/n$. These particular numerical constants favor short uniform proofs, not tight finite upper bounds.

### A characteristic function and its finite replacement

Use the positive-coefficient generating function
$$F(t)=\exp\!\left(a\sum_{j\ge1}\frac{e^{-2ijt}-1}{j^2}\right)=\mathbb E[e^{-2iJt}].$$
One construction: let $L$ have the Poisson law of mean $\lambda=a\zeta(2)=\eta\pi/12<1/3$, and $J=Z_1+\dots+Z_L$ with independent steps of mass $1/(j^2\zeta(2))$ at $j\ge1$, independent of $L$. Expanding the exponential gives the stated characteristic function. Here $\zeta(2)=\pi^2/6$; this also follows by setting $t=\pi/2$ in the identity below and separating odd indices.

For $0\le t\le\pi/2$,
$$|F(t)|=\exp(-a(\pi t-t^2)).\tag{4}$$
For completeness, $\sum_{j\ge1}(1-\cos(2jt))/j^2=\pi t-t^2$ follows by inserting a factor $\rho^j$, $0<\rho<1$. The derivative of the sum is $-2\arg(1-\rho e^{2it})$, via the power series for $-\log(1-z)$. Its magnitude is at most $\pi$ and its limit for $0<t<\pi$ is $\pi-2t$. Integrate from $0$ and pass to the limit by dominated convergence.

For a finite law, replace $J$ by $\widetilde J=J\,\mathbf1_{J\le N}$ and call its characteristic function $\widetilde F$. Conditional on $L=l\ge1$, the event $J>N$ forces some $Z_i>N/l$. Since $\Pr(Z_i>x)\le2/x$ for $x>0$ by integral comparison,
$$\Pr(J>N)\le2(\lambda+\lambda^2)/N,\qquad |\widetilde F-F|\le4(\lambda+\lambda^2)/N\le16/(3n)<6/n.$$
Also $\mathbb E\widetilde J\le\mathbb E\sum_{i=1}^L Z_i\mathbf1_{Z_i\le N}=aH_N$. This does not assume a finite mean for the original untruncated law.

Let $U(t)=(N+1)^{-1}\sum_{j=0}^{N} e^{-2ijt}$ and take the mixture
$$F_n=(1-160/n)\widetilde F+(160/n)U=\sum_{j=0}^N w_j e^{-2ijt}.$$
The weights are nonnegative and sum to one. We claim
$$|F_n(t)|\le|F(t)|\qquad\left(\frac{\pi}{2n}\le t\le\frac\pi2\right).\tag{5}$$
Indeed $|U(t)|=|\sin((N+1)t)|/((N+1)\sin t)$. For $t\le1/10$ in this range, $(N+1)t\ge\pi/4$, so $|U|\le(2\sqrt2/\pi)(600/599)<0.903$ using monotonicity of $\sin z/z$ up to $\pi$ and $|\sin z|/z\le1/\pi$ afterwards. Meanwhile $|F|\ge1-t/2\ge0.95$. For $t\ge1/10$, $|U|\le2/(n\sin(1/10))<0.05$ and $|F|\ge1-\pi/8>0.60$. Thus $|F|-|U|>1/25$ throughout. The loss $<6/n$ from truncation is more than offset by $160/(25n)$ from mixing, proving (5).

The curvature statistic of the finite weights satisfies
$$\mu=\sum_{j=0}^N w_j(n-2j)^2\ge n^2-4n\left(a H_N+\frac{160}{n}\frac N2\right)\ge M.\tag{6}$$

### The polynomial and all spatial scales

For $x=\delta\sin t$, $|t|\le\pi/2$, define
$$W(t)=\Re(e^{int}F_n(t))=\sum_{j=0}^N w_j\cos((n-2j)t),\qquad s(x)=h-(h-A)\cos^4(t)\,W(t)^2.$$
Every cosine here is a polynomial in $\cos t$ of the same parity as $n$. Thus $W^2$ is a polynomial in $\cos^2 t=1-(x/\delta)^2$ and $s$ is an even polynomial of degree at most $2n+4\le d$. This handles **both parities** of both $n$ and $d$. The construction has $s(0)=A$, $T=0$, $s(x)\le h<1$. We must show $s(x)>|x|$ even on the closed interval. By symmetry take $t\ge0$.

* When $0\le t\le8/n^2$, Jensen's inequality for the square and (6) give
  $$1-W(t)^2\ge\sum_j w_j\sin^2((n-2j)t)\ge(1-64/(3n^2))Mt^2,$$
  using $\sin z\ge z-z^3/6$ and $0\le z\le8/n$. Therefore $s(x)\ge A+(h-A)(1-64/(3n^2))Mt^2>\delta t\ge\delta\sin t$. The strict inequality is the negative discriminant test: $(1+3/n)(1-2/n)(1-64/(3n^2))>1$ for $n\ge512$.
* When $8/n^2\le t\le\pi/(2n)$, use $\sin z\ge2z/\pi$ in the same Jensen bound to get $s(x)\ge(h-A)(4/\pi^2)Mt^2>(14/\pi^2)t>t$.
* When $\pi/(2n)\le t<\pi/2$, (4) and (5) imply
  $$\cos^4 t\, W(t)^2\le \cos^4 t\exp(-\eta t+\eta t^2/\pi)\ <\ 1-\eta\sin t.$$
  In detail, divide the middle expression by $(1-\sin t)^\eta$. Since $1-\sin t=\cos^2 t/(1+\sin t)$, $\log(1+\sin t)\le t$ and $\log\cos t\le-t^2/2$, the log ratio is at most $-(2-\eta-\eta/\pi)t^2<0$. Concavity in $u$ of $(1-u)^\eta$ then gives $(1-\sin t)^\eta\le1-\eta\sin t$. It follows that $s(x)>\delta\sin t$. At $t=\pi/2$ this is simply $h>\delta$.

This proves (3). All coefficients and inequalities were given for actual finite $n$; no infinite series is substituted for a polynomial in the witness. To compute the weights directly one can use $b_0=e^{-\lambda}$ and $j b_j=a\sum_{k=1}^j b_{j-k}/k$ for $1\le j\le N$, as follows by formal differentiation of the generating function. Add $1-\sum_{j=0}^N b_j$ to $b_0$ and mix with the uniform weights as above.

### Extracting the uniform remainder

Since $n=d/2+O(1)$, $H_N=\log d+O(1)$ and $a=\delta/(2\pi)+O(1/n)$ uniformly, (3) becomes
$$\frac{d^2 A}{\delta^2}=\frac{d^2}{4n^2}\frac{1+3/n}{1-(4aH_N+160)/n}=1+\frac{4\delta}{\pi}\frac{\log d}{d}+O(1/d).$$
Here $(\log d)^2/d^2=O(1/d)$ and the denominator is bounded below by $1/2$. Expanding (1) likewise gives the identical two terms. This proves the asserted asymptotic. The upper construction is strict on the closed interval, the lower argument only uses weak limits at its endpoints, and **no estimate divided by $1-\delta$**. Although $h-\delta$ tends to zero as $\delta\uparrow1$, every required inequality remains valid for each $\delta<1$, with the same remainder constants.

## 5. Independent checks and boundaries

### What Lean actually proves

The two files under `evidence/` use Lean 4.33.1 with just Init and disabled automatic implicits. They clear denominators in rational arithmetic at $\delta=1/4$. Neither is a formal proof of the real-variable asymptotic or a replacement for the official Mathlib checker.

* **Classification.lean**: the Fisher numerator identity, the exact closed affine criterion, lower bound and equality classification at the weak boundary, and a strict approximating sequence. It also shows that every rational target in $(0,1)$ has a strictly legal rational-function witness on rational parameters in the closed interval, including the algebraic first-jet identity. The sequence uses $(A,B,T)=(5m,3m,12m-1)$ before normalization by $A+B$, $m\ge1$, giving $5/56<r<5/56+1/(56m)$.
* **Quadratic.lean**: open rational parameters and integer coefficients scaled by $D=A+B$, so $s(x)=(A+Tx+Kx^2)/D$ with $T\ge0$. The open predicate tests both signs at all $|x|=u/v<1/4$. The sample $(u,v)=(10D,40D+1)$ forces weak endpoint inequalities by integrality. The affine minimum is attained at $(5,3,12,0)$. For any positive integers $U,V$, **classify** proves an exact iff for $r=U/(U+V)$: some legal quadratic coefficients realize it iff $V<U$ or $(U+V)^2<64UV$. This is precisely the rational threshold $r>q$. The homogeneous target is $(AB)V=U(B^2+T^2)$. The proofs of necessity use the interior tests $u/v=2A/D$ for small $A$ and $u/v=T/(24D)$ for large $A$; the middle range uses endpoint bounds. For sufficiency the scaled coefficients are $(8U^2,8UV,0,(U+V)^2+64UV)$ in the discriminant case, and otherwise an affine constant.
* Both `lean -j1 -DwarningAsError=true -o NAME.olean NAME.lean` and `LEAN_PATH=. leanchecker -v --fresh NAME` exited zero on both saved modules. Axiom printouts of the named results list only propext, Classical.choice, Quot.sound. Build/replay logs accompany the sources.

### Computation, not proof

The following checks were deliberately separate from the derivation. Their purpose is to expose errors, not establish a theorem.

* **rational.py** tested 108,160 exact rational combinations, including equality at open endpoints and radii from $1/64$ to $255/256$. Repeated boundary values count as separate tests. The script minimizes each margin exactly on its interval by endpoint and vertex tests.
* **optimize.py** performed 2,550 Chebyshev-basis LP searches over 85 $(d,\delta)$ pairs, using degree $1$ through $32$ on the recorded grid and radii $0.1,0.25,0.5,0.9,0.99$. It first minimizes $A$ among candidate laws, then separately maximizes the initial slope at sampled values of $A$. These optimization steps do not use the proposed lower bound or the amplitude construction. Candidate constraints were refined at roots of the three derivative polynomials, then mixed slightly with a constant to repair observed floating-point violations (maximum observed before repair below $4.93\cdot10^{-9}$). No LP search failed. No tested candidate went below (1); the smallest candidate-to-bound ratio was about $1.000398$ at $(24,0.1)$. This is **not** an exhaustive minimization in $A$ or a certified numerical enclosure.
* **shifted.py** used 70-digit arithmetic on 72 arbitrary signed trigonometric comparisons, including near-endpoint phase $10^{-9}$. The largest interpolation residual was $1.19\cdot10^{-61}$; the worst signed roundoff in the shift inequality was $-1.95\cdot10^{-62}$. Independent finite sums at five phases and even/odd degrees through $1,048,577$ gave terminal log-slopes within $2\cdot10^{-5}$ of $2/\pi$ after removing the single singular index. This test concerns the **cotangent sum**, not a numerical extraction of the full optimal $R_d$. The same script constructed the actual mixed weights at $n=512,513,1001,2048,4095,8192$ for six radii from $0.001$ to $0.999999$; all 12,583,356 sampled arguments passed. Near zero it uses $1-\cos z=2\sin^2(z/2)$ to limit cancellation. Tiny margins are not certificates.

Selected LP results at $\delta=1/4$:

| Degree | Formula (1) | Best sampled $r$ | Best sampled $T$ |
|---:|---:|---:|---:|
| 1 | 0.0588235294 | 0.0892857143 | 1.50000 |
| 2 | 0.0153846154 | 0.0158770817 | 0 |
| 3 | 0.0073577809 | 0.0094102064 | 5.07711 |
| 4 | 0.0041450777 | 0.0042047212 | 0 |
| 7 | 0.0013584192 | 0.0015264920 | 12.77789 |
| 8 | 0.0010366334 | 0.0010444327 | 0 |
| 15 | 0.0002907733 | 0.0003062135 | 28.56438 |
| 16 | 0.0002551375 | 0.0002561510 | 0 |
| 31 | 0.0000669898 | 0.0000686414 | 60.34583 |
| 32 | 0.0000628293 | 0.0000629597 | 0 |

The noticeable low-degree parity pattern is an observation from the sweep, not an optimality theorem. An investigation of exact fixed-$d$ minimizers is a separate question.

Reproduction in a copy of the evidence directory: run Python 3 with assertions enabled on rational.py, optimize.py (redirect stdout to optimize.csv), and shifted.py (writes shift.csv and amplitude.csv). The runs here used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0 and mpmath 1.3.0, with one BLAS thread. The main problem is credited to [the original MathOverflow question](https://mathoverflow.net/questions/111562); the exact formal statement and pre-existing affine witness are credited to [the official repository](https://github.com/lefttosolve2/open-math-agents). Nothing in this supplement asserts priority over existing approximation-theory or statistical work.

