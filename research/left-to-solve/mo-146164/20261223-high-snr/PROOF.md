# Gaussian pilot prediction error: a dimension-free high-SNR expansion

**Scope.** Original queue #52, [MO-146164](https://mathoverflow.net/questions/146164/expected-mean-square-error-of-an-estimation-problem). This is a paper theorem for arbitrary uniformly positive finite prediction matrices, and in particular for the infinite Toeplitz limit with a bounded, bounded-below spectral density. The exact registered finite random-walk approximation is different and was already merged in [official #174098](https://github.com/lefttosolve2/open-math-agents/pull/174098). The prior [AR(1) result #325](https://github.com/science-prince/ai-math-research-2026/pull/325) is credited, not repeated. No priority or official acceptance claim.

## 1. Statement

Let $B$ be Hermitian with $b_0 I\le B\le b_1 I$, $0<b_0\le b_1<\infty$; its dimension may vary. Let $r$ be the lag vector and suppose the covariance with top-left entry 1, corner $B$, and cross vector $r$ is positive semidefinite. Let $X$ be a diagonal pilot matrix with independent identically distributed nonnegative powers $T_i=|X_{ii}|^2$. The original Gaussian pilots have $T_i\sim\mathrm{Exp}(1)$. More generally assume that $T$ has a probability density with
$$
 f(t)=c_0+c_1t+O(t^2)\quad(t\downarrow0),\qquad c_0>0.
$$
No moment assumption at infinity is used. Define
$$
 b_f=\int_0^1\frac{f(t)-c_0}{t}\,dt+\int_1^\infty\frac{f(t)}{t}\,dt.
$$
For exponential powers, $c_0=1,c_1=-1,b_f=-\gamma$.

Write $P=B^{-1}$, $u=Pr$, $D=\operatorname{diag}(P_{ii})$, $Q=P-D$, $H=\operatorname{diag}(c_0\log P_{ii}-b_f)$, $J=\operatorname{diag}((Q^2)_{ii}/P_{ii})$ and $L=\log(1/\lambda)$. The expected risk in the question is
$$
 M(\lambda)=1-\mathbb E\,r^*X^*(XBX^*+\lambda I)^{-1}Xr.
$$
For $\lambda\downarrow0$ the expansion is
$$
\boxed{\;
M(\lambda)-(1-r^*Pr)
=\lambda\,u^*(c_0 LI-H)u
 -c_0^2\lambda^2L^2 u^*Qu
 +\lambda^2 L\,u^*\big[-c_1 D+c_0(HQ+QH)+c_0^2J\big]u
 +O_{b_0,b_1,f}(\lambda^2\|u\|^2).
\;}
$$
The remainder constant is **uniform in dimension and in the choice of $B,r$**. No independence between entries of $B$ is assumed; $B,r$ are deterministic. The $\lambda^2L^2$ coefficient can be nonzero, and disappears in the previous AR(1) case.

## 2. Precision representation and a finite-distribution estimate

Almost surely all $T_i>0$. Factoring $X$ on both sides removes its phases; put $N=\lambda\operatorname{diag}(1/T_i)$. Then
$$
 r^*\big[B^{-1}-(B+N)^{-1}\big]r
 =u^*\big[P+\operatorname{diag}(T_i/\lambda)\big]^{-1}u.
$$
Indeed $B-B(B+N)^{-1}B=B(B+N)^{-1}N$, whose inverse is $N^{-1}(B+N)B^{-1}=N^{-1}+P$. Continuity gives the same identity for the risk formula at any zero powers, using $P+\operatorname{diag}(T_i/\lambda)$ on the right. This identity holds before averaging.

Let $K=P+\operatorname{diag}(T_i/\lambda)$, $G=\operatorname{diag}(g_i)$, $g_i=(P_{ii}+T_i/\lambda)^{-1}$, $m_i=\mathbb E g_i$, $m_{2,i}=\mathbb E g_i^2$, and $M_G=\operatorname{diag}(m_i)$. Write $p_0=1/b_1$, $p_1=1/b_0$, $W=\operatorname{diag}(w_i)$, $w_i=(p_0+T_i/\lambda)^{-1}$, $m_w=\mathbb E w_i$ and $m_2=\max_i m_{2,i}$. Then $0<K^{-1}\le W$ by inverse order. This order follows, for example, by comparing the supremum formula $v^*A^{-1}v=\sup_z(2\mathop{\mathrm{Re}}v^*z-z^*Az)$ for positive $A$. For any law of independent identically distributed powers, including discrete laws with zeros, we show
$$
\begin{split}
\mathbb E K^{-1}={}&M_G-M_G Q M_G+M_G Q M_G Q M_G\\
 &+\operatorname{diag}\big((m_{2,i}-m_i^2)(Q M_G Q)_{ii}\big)+E,\\
 \|E\|\le{}&m_2^2\left[\|Q\|^3+(8m_w+2/p_0)\|Q\|^4\right].
\tag{1}
\end{split}
$$
No convergent Neumann expansion is needed. The exact resolvent identity, iterated just once, is
$$
 K^{-1}
 =G-GQG+GQGQG-GQGQGQG
   +GQGQK^{-1}QGQG.
$$
As $Q_{ii}=0$, $\mathbb E(GQG)=M_GQM_G$. In the product $g_i Q_{ij}g_jQ_{jk}g_k$, nonzero terms have $i\ne j$ and $j\ne k$. For $i\ne k$ the products factor in expectation; for $i=k$ the variance correction is precisely the diagonal in (1).

For the last two terms we give bounds on a quadratic form of any fixed $v$. Since $(QGv)_j$ does not involve $g_j$, independence yields
$$
 \mathbb E\|GQGv\|^2
 \le m_2\mathbb E\|QGv\|^2\le m_2^2\|Q\|^2\|v\|^2 .
$$
The quartic term in $G$ is the form $(GQGv)^*Q(GQGv)$ and so costs at most $m_2^2\|Q\|^3\|v\|^2$. For the last term, set $Y=QGQGv$, so it is $Y^*K^{-1}Y\le\sum_j w_j|Y_j|^2$. Separate
$$
 Y_j=A_j+g_j\beta_j v_j,\qquad
 \beta_j=\sum_{i\ne j}|Q_{ji}|^2g_i,
$$
where $A_j$ is the sum of terms with both internal diagonal indices different from $j$, hence independent of $w_j$. By Cauchy–Schwarz with nonnegative weights $|Q_{ji}|^2$, $\mathbb E\beta_j^2\le m_2\|Q\|^4$, and $\beta_j$ is independent of $g_j,w_j$. Moreover
$$
 \mathbb E\sum_j|A_j|^2
 \le 2\mathbb E\|Y\|^2+
       2\sum_j|v_j|^2\mathbb E[g_j^2\beta_j^2]
 \le 4m_2^2\|Q\|^4\|v\|^2.
$$
The first term used $\|Y\|\le\|Q\|\|GQGv\|$. Finally $\mathbb E w_j g_j^2\le m_2/p_0$, so $|A_j+g_j\beta_j v_j|^2\le2|A_j|^2+2|g_j\beta_j v_j|^2$ bounds the last term by $m_2^2(8m_w+2/p_0)\|Q\|^4\|v\|^2$. The self-adjoint operator norm is the supremum of the absolute forms on unit vectors, proving (1).

## 3. From the finite estimate to the log expansion

Put $s=\lambda p$ for $p\in[p_0,p_1]$. The scalar Stieltjes integral has the elementary expansion
$$
 \int_0^\infty\frac{f(t)}{t+s}\,dt
 =c_0\log(1/s)+b_f-c_1 s\log(1/s)+O_f(s).
$$
To see it, split off $c_0\mathbf1_{(0,1)}$. In the remaining integral, subtract its value at $s=0$; the difference is
$-s\int (f(t)-c_0\mathbf1_{(0,1)}(t))/(t(t+s))\,dt$.
On a fixed small interval, the $c_1 t$ part gives the displayed log and the $O(t^2)$ part contributes $O(s)$. Outside that interval the integral after factoring $s$ is bounded. This also proves finiteness of $b_f$. For the exponential law the constant $-\gamma$ follows from the classical exponential-integral series [DLMF 6.6.2](https://dlmf.nist.gov/6.6.E2). Similarly,
$$
 \mathbb E g_i^2
 =\lambda^2\!\int_0^\infty\frac{f(t)}{(t+\lambda P_{ii})^2}\,dt
 =\frac{c_0\lambda}{P_{ii}}+O_{b_0,b_1,f}(\lambda^2 L).
$$
Here the constant-density integral on a small interval is $c_0/(\lambda P_{ii})+O(1)$ before multiplying by $\lambda^2$, the linear error integrates to $O(L)$, and the remaining tail is bounded. In particular $m_2=O(\lambda)$, $m_w=O(\lambda L)$. The scalar estimates are uniform for all the diagonal entries.

Thus $M_G=\lambda(c_0 L I-H)-c_1\lambda^2 L D+O(\lambda^2)$ in operator norm. In (1), $M_G Q M_G Q M_G=O(\lambda^3 L^3)=O(\lambda^2)$, and
$$
 M_G Q M_G=\lambda^2[c_0^2 L^2 Q-c_0 L(HQ+QH)]+O(\lambda^2).
$$
For the variance term, $m_{2,i}-m_i^2=c_0\lambda/P_{ii}+O(\lambda^2 L^2)$, and $(Q M_G Q)_{ii}=c_0\lambda L (Q^2)_{ii}+O(\lambda)$; the product is $c_0^2\lambda^2 L J_{ii}+O(\lambda^2)$ uniformly, using $\|Q\|\le 2p_1$. The error in (1) is $O(\lambda^2)$. This proves the claimed expansion. In finite stationary AR(1) with $N\ge2$, $u$ is supported on coordinate 1, $P_{11}=1/(1-a)$, $(Q^2)_{11}=a/(1-a)^2$, where $a=|\rho|^2$. The $L^2$ term is zero and the $L$ coefficient at order $\lambda^2$ is $a(1+a)/(1-a)$, agreeing with the relevant part of prior #325. This expansion does not replace its detailed order-$\lambda^2$ constant or third-order AR(1) analysis.

## 4. Infinite Toeplitz limit without interchanging uncontrolled limits

Let $B$ now be the half-line Toeplitz operator of a stationary covariance with spectral density $h$ satisfying $b_0\le h\le b_1$ essentially everywhere. Its compressions $B_n$ have the same bounds by the Fourier representation. The lag vector $r$ is in $\ell^2$ by Parseval since $h\in L^\infty$. The covariance assumption for the finite blocks follows from the same Fourier representation.

At each fixed $\lambda>0$, on a coupled infinite pilot sequence the realized risks decrease with $n$ and lie in $[0,1]$: each conditional mean-square error is an infimum over linear predictors using the available observations, and enlarging that space preserves its old members. The same monotonicity follows directly by minimizing the positive semidefinite block quadratic form. Thus the expectation limits exist. Put $\Pi_n$ for the projection on the first $n$ coordinates. The operators $\Pi_n B\Pi_n+b_0(I-\Pi_n)$ converge strongly to $B$, are uniformly coercive, and so do their inverses to $P$, by applying the resolvent difference to each fixed vector. Consequently $u_n\to u$ in norm and $1-r_n^* P_n r_n\to1-r^*Pr$. Extend diagonal sequences by the corresponding entries of the padded $P_n$. Their entries converge and are bounded; the same holds for their logs and inverses. Thus their diagonal operators converge strongly (first test a finite vector, then approximate), as do $Q_n$ and $Q_n^2$. The diagonal of $Q_n^2$ also converges strongly by entrywise convergence and boundedness. Every coefficient therefore converges, while the remainder bound of Section 1 is uniform. Only now take $\lambda\downarrow0$. No expansion of the unbounded random diagonal operator in infinite dimension is needed.

### Explicit nonzero term: the MA(1) kernel

Use $B=I+a(S+S^*)$ on the half-line, $r=ae_1$, $0<a<1/2$, where $S$ is the forward shift. This is the unit-diagonal covariance with symbol $1+2a\cos\theta$. Let $q\in(0,1)$ satisfy $a=q/(1+q^2)$, put $\Delta=(1-q^2)/(1+q^2)$, and conjugate by the diagonal signs with first entry +1 to get $B'=I-a(S+S^*)$. Its inverse entries are
$$
 P'_{ij}=(q^{|i-j|}-q^{i+j})/\Delta,\qquad i,j\ge1.
$$
For each fixed $j$, the displayed column is in $\ell^2$, vanishes at index zero, and the second-order recurrence for $B'$ has unit inhomogeneity at $i=j$. The jump equals one since $1-2aq=\Delta$. Coercivity establishes uniqueness of that column. Hence $u'_i=q^i$, the noiseless risk is $1-aq=1/(1+q^2)$, and $\|u\|^2=q^2/(1-q^2)$. Write $s=q^2$. Summing the strictly positive off-diagonal part,
$$
 u^*Qu=\frac{2}{\Delta}\sum_{i\ge1}\sum_{j>i}(1-s^i)s^j
 =\frac{2s}{\Delta(1-s)}\left(\frac{s}{1-s}-\frac{s^2}{1-s^2}\right)
 =\frac{2q^4}{(1-q^2)^3}.
$$
In particular Gaussian pilot powers give a strictly negative squared-log coefficient $-2q^4/(1-q^2)^3$ at order $\lambda^2$. It is not the different third-order squared log of AR(1). At $q=1/2$ this coefficient is exactly $-8/27$, the noiseless risk is $4/5$, and the leading $\lambda L$ coefficient is $1/3$.

## 5. Verification boundary

The finite-to-infinite result, integrals, operator bounds in all dimensions, and asymptotic expansions are proved on paper, not in Lean. The strict Lean file validates algebraic instances of the resolvent, variance correction, and Green-kernel identities. The separate exact rational replay checks full matrices, repeated-index terms, the non-asymptotic operator remainder in selected forms on product-distribution fixtures (including zero pilots), and MA(1) coefficients. The computation is corroboration only, not a numerical fit or proof of a limit. No official checker was claimed for this different theorem.
