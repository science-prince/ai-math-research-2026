# Prime plus prime-square representation counts: a joint local-factor law, signed correlations and sharp tails

**Original queue #89, OEIS A081053/A109136, personal paper stage.** The exact official theorem asserts *eventual all* admissible nonsquares, whereas this proves a distribution theorem for a **restricted** representation count on short windows. It does not settle the original conjecture, does not give uniform per-integer estimates, and does not imply that the thirteen known nonsquare exceptions are all the exceptions. The original asymptotic for distinct sequence values, the almost-all existence theorem and the previous 10^10 finite census are all prior, not counted here. The full probability and analytic proofs below are paper proofs. The Lean core and exact replay check only specified algebra and finite instances.

## 1. Statement and normalization

Let X tend to infinity, Y=X^(3/5), and X^(9/20) <= H <= X^(11/20). Put I1=[X-Y,X), I2=[sqrt(Y)/2,sqrt(Y)]. Let R(n) count ordered roles p+q^2=n, p and q prime, p in I1, q in I2. The deterministic normalization is
\[
r(n)=\sum_{\substack{m_1+m_2^2=n\\m_i\in I_i\cap\mathbf Z}}
       \frac1{\log m_1\log m_2}.
\]
We use Z(n)=R(n)/r(n). In the indicated window r(n) is uniformly comparable to sqrt(Y)/(log X)^2, since the middle interval [3sqrt(Y)/4,7sqrt(Y)/8] of integer m2 is allowed for every n, and the whole I2 bounds the total. Hence 0 <= Z(n) <= C(log X)^2 for every n there.

Fix either a=0 or a=2 modulo 6 and any finite list of fixed offsets h_j in 6Z. Select n uniformly from (X,X+H] in class a, restricting to n for which all n+h_j also belong to the window. This removes O(1) points in the fixed-offset setting. As X grows, the vector (Z(n+h_j)) converges **jointly in law and in every joint nonnegative-integer moment** to
\[
 S(h_j)=3\prod_{\ell\ge5,\ \ell\ {\rm prime}}\sigma_\ell(U_\ell+h_j),
\]
where the U_ell are independent uniform residues modulo ell, and the *same U_ell* is used for every offset. Every marginal S has a strictly positive C-infinity density on (0,infinity), mean 3, and for complex s its entire Mellin transform is
\[
 {\bf E}S^s=3^s\prod_{\ell\ge5}\left(
 \frac{\ell+1}{2\ell}\left(\frac{\ell}{\ell-1}\right)^s+
 \frac{\ell-1}{2\ell}\left(\frac{\ell(\ell-3)}{(\ell-1)^2}\right)^s\right).
\]
Here and below, real positive bases are raised to complex powers using the real logarithm. The diagonal second moment is 9 times the product of 1+(\ell+1)/(\ell-1)^3. For nonzero fixed h in 6Z,
\[
 {\bf E}[S(0)S(h)]=9\prod_{\ell\ge5}(1+C_\ell(h)),\qquad
 C_\ell(h)=
 \begin{cases}
  (\ell+1)/(\ell-1)^3,&\ell\mid h,\\
 -(\ell+1+\ell\chi_\ell(h)+\ell\chi_\ell(-h))/(\ell-1)^4,&\ell\nmid h,
 \end{cases}
\]
where chi is the quadratic character, zero at zero. In particular the limiting covariance of the actual normalized counts at lag 6 is **negative**, and that at lag 30 is **positive**.

There is a precise double-exponential tail on each end of the limit law. Set
\[
 K=\prod_{\ell\ge5}\frac{\ell^2(\ell-3)}{(\ell-1)^3},\qquad
 c_+=e^\gamma,\quad c_-=\frac{e^\gamma}{9K},\qquad
 C_1=\int_0^1\frac{\tanh v}{v}\,dv+
     \int_1^\infty\frac{\tanh v-1}{v}\,dv.
\]
Here gamma is Euler's constant and K is absolutely convergent and positive. For each fixed choice of sign, as tau tends to infinity,
\[
 {\bf P}\{S^{\pm1}>c_\pm\tau\}
   =\exp\!\left[-(1+o(1))\,\frac{e^{\tau-C_1}}{\tau}\right].
\]
This is a limiting-law statement (X tends to infinity first), not a joint large-deviation theorem for thresholds depending on X. Negative moments refer to S, not actual R(n), which may vanish.

## 2. The local factor and the two lag signs

For a prime ell and a residue b, let rho_ell(b) be the number of *nonzero* roots of x^2=b. The normalized local factor is
\[
 \sigma_\ell(b)=\frac{\ell}{(\ell-1)^2}\big(\ell-1-\rho_\ell(b)\big),\qquad
 f_\ell(b)=\sigma_\ell(b)-1=\frac{\ell-1-\ell\rho_\ell(b)}{(\ell-1)^2}.
\]
Indeed the unit squared variable leaves exactly ell-1-rho choices whose additive variable is a unit, and scaling by ell divides by the expected count (\ell-1)^2/ell. Thus there are admissible unit pairs at every ell>=5 (rho<=2); at 2 one needs n even, and at 3 one needs n not congruent to 1, giving the exact admissible classes 0,2 mod 6 and factors 2,3/2 there. This is a *local* observation, not an existence theorem; individual primes equal to a modulus can account for special representations outside these classes. A square target is separate: difference of squares forces the additive prime to have the exceptional factorization in the stock statement.

At odd ell, rho(b)=1+chi(b)-1_{b=0}; this counts two roots only at nonzero quadratic residues. For uniform b, f_ell is centered exactly and takes values 1/(ell-1) and -(ell+1)/(ell-1)^2 with probabilities (ell+1)/(2ell) and (ell-1)/(2ell). Its variance is (\ell+1)/(\ell-1)^3. For h nonzero modulo ell,
\[
 \sum_b\chi(b)\chi(b+h)=-1.
\]
To see this, count y^2=b(b+h), which has ell plus the sum many points. On multiplying by four and completing the square, (2b+h-2y)(2b+h+2y)=h^2. The linear changes are invertible over the odd prime field and there are ell-1 points, one for each nonzero first factor. With W(b)=1_{b=0}-chi(b), one has E W=1/ell and
\[
 \ell\,{\bf E}[W(b)W(b+h)]=-1-\chi(h)-\chi(-h) \quad(\ell\nmid h).
\]
Expand f=(-1+ell W)/(ell-1)^2; this gives the exact C_ell in the statement, not an independence assumption for the two offsets.

For h=6 at ell=5 the factor 1+C is 15/16, while for h=30 it is 35/32. No other ell>=5 divides these h. Among ell>=7, the positive off-diagonal increment is at most 1/(\ell-1)^3, and the negative decrement at most (3ell+1)/(\ell-1)^4. With m ranging over *all* integers >=6,
\[
 \sum m^{-3}\le 1/216+1/72=1/54,\qquad
 \sum (3m+4)/m^4\le 7/108
\]
by integral comparison. For lag 6, upper-bound the remaining product by e^(1/54)<=54/53, giving product <1. For lag 30, lower-bound it by 1-7/108 using the finite inequality product(1-u)>=1-sum u for u in [0,1], and then pass to the limit. Thus the product is at least (35/32)(101/108)>1. This uses no numerical uncertainty or assumption about a prime in any specific range.

## 3. Passing from actual counts to the joint local-factor limit

We use [Kumchev–Liu, Theorem 1 and Section 4](https://arxiv.org/pdf/0801.0130), equations (4)–(9), (53)–(55) and Proposition 2. The choices theta1=3/5 and theta2=log H / log Y between 3/4 and 11/12 lie strictly within the needed margins, including the upper restriction H<=Y^(1-epsilon) in Proposition 2 (e.g. choose epsilon=1/40). Write L=log X, take delta=1/2 and fix an arbitrary A>0. For P=L^B with B sufficiently large in terms of A, the cited theorem gives Z(n)=S_2(n,P)(1+O(L^-1/2)) except O_A(H L^-A) admissible n. We use no asymptotic for unrestricted p,q or for all individual n. Both original roles may coincide.

Their exact modulus cutoff is a **sum over q<=P**, not an Euler product over primes up to P. For a squarefree q its summand equals prod_{ell|q} f_ell(n); other q give zero. In fact Chinese remaindering in the sums over units gives multiplicativity (the rescaled exponential unit parameter is a permutation); at a prime, summing over a nonzero Fourier parameter gives ell-1 when the squared residue matches and -1 otherwise. Multiplication by mu(ell)=-1 gives exactly f_ell above. Thus in either admissible class,
\[
 S_2(n,P)=
 \sum_{\substack{d\le P\\(d,6)=1\\d\ {\rm squarefree}}}
 b_P(d)f_d(n),\qquad
 f_d=\prod_{\ell\mid d}f_\ell,\quad
 0\le b_P(d)=\sum_{\substack{k\mid6\\kd\le P}}\prod_{\ell\mid k} f_\ell(n)\le3.
\]
For 6d<=P the coefficient is exactly 3. In this formula the f_2 and f_3 are constant across the two admissible classes. In particular |S_2| is uniformly O(log P), by the absolute product upper bound over primes <=P: each 1+||f_ell||_infty=1+1/ell+O(ell^-2). This elementary control is important on the exceptional set, since B is allowed to grow with A.

Let m_z=prod_{5<=ell<=z} ell. Given 6 m_z<=P, T_z(n)=3 prod_{5<=ell<=z} sigma_ell(n) subtracts *all and only* terms with d supported there. For a fixed integer k>=1, expand the even power of S_2-T_z into at most P^(2k) terms. On a complete period a prime occurring at just one of the 2k positions gives zero by centering, even when a fixed shift has been made in the argument. Bounding the absolute remaining complete averages by multiplying over primes gives
\[
 \frac1{N_a}\sum_{n\equiv a\ (6)} |S_2(n+h,P)-T_z(n+h)|^{2k}
 \ll_k \sum_{\ell>z}\ell^{-2}+P^{4k}/H,                  \tag{1}
\]
where the sum is over the common window and N_a is its sample size. Here are the two details of the bound. The surviving prime multiplicity is at least two and there are at most binom(2k,j) patterns of multiplicity j, of size at most (C/ell)^j. The unrestricted product of 1+sum_{j>=2} binom(2k,j)(C/ell)^j converges. At least one prime >z occurs, so summing which prime is witness costs O_k(sum_{ell>z}ell^-2); dropping the size constraints only enlarges the majorant. For each finite-window replacement, the period in the progression variable is lcm(d1,...,d_(2k))<=P^(2k) since all d are prime to 6; the summand is bounded by a constant depending only on k. The error from the incomplete block is O_k(P^(2k)/H) per term. This proves (1) uniformly, not just along a full-period interval. The same argument allowing d=1 and omitting the big-prime requirement bounds all the complete even moments of S_2 (and hence all finite-window moments in scope).

For each k, take A>6k in the circle-method input. On the good set the L^(2k) error between Z and S_2 is O(L^-1/2) times the bounded norm of S_2. On the bad set its 2k-th moment contribution is O(L^(4k-A)), by the two trivial bounds above. Thus it tends to zero uniformly for each k, also for each fixed shift (the shifted good set loses only O_A(H L^-A) points). Complete arithmetic progressions equidistribute modulo a fixed m_z, so the finite joint vector of T_z has exactly the CRT limit with independent U_ell and shared offsets. The error of the incomplete progression is O(m_z/H) in law.

The random products converge almost surely: log sigma_ell has expectation O(ell^-2) and variance O(ell^-2) by the centered f and Taylor expansion, and the ell components are independent. For instance the square-summable independent centered log series converges by the usual maximal inequality; its deterministic mean series converges absolutely. For each fixed moment order the product laws converge in that L^u as well. One way is uniform control of all moments of both signs by product of 1+O_u(ell^-2), followed by almost-sure convergence and uniform integrability at a strictly higher exponent. Dominated convergence for bounded Lipschitz tests, (1), and triangle inequalities now transfer the joint law. For moments, use an even 2k exceeding twice the total polynomial degree; use telescoping products and Hölder with the bounded high moments to let the L^(2k) errors tend to zero. Thus even a log-sparse exceptional set cannot spoil any fixed positive moment. The same bounds show the result still holds after removing square n+h_j: their count is O_j(1+H/sqrt(X)), and multiplying by any fixed power of L^2 is negligible relative to H. Uniformity asserted here is in H in the written band, for **fixed** offsets and fixed moments. No growing-offset uniformity is claimed.

The marginal Mellin product is entire by locally uniform convergence of factors 1+O_K(ell^-2) on each compact set of s, and by uniform integrability of the corresponding random products. At s=1 every local mean is 1, giving mean 3. At order two the exact local covariance formula above gives the stated mixed moment by independence across primes and uniform integrability. This is why the lag signs apply to the *actual restricted representation counts* in a limiting moment, not just a postulated model. Fixed-order CRT alone would not suffice to justify that claim.

## 4. Positive smooth marginal density

Let D=log S. Each two-point component has jump size
\[
 d_\ell=\log\frac{\ell-1}{\ell-3}=\frac{2}{\ell}+O(\ell^{-2})
\]
and probabilities in [2/5,3/5]. The squared absolute characteristic function of such a component at t equals 1-4w(1-w)sin^2(td_\ell/2). For |t| large and ell in [|t|,2|t|], the sine is uniformly bounded away from zero, since |t|d_\ell/2 stays in a fixed interior subinterval of (0,pi). The prime number theorem gives at least c|t|/log|t| such primes, hence the characteristic function is bounded by exp(-c'|t|/log|t|). All its polynomial multiples are integrable, which gives an infinitely differentiable density by Fourier inversion and differentiation under the integral.

To prove strict positivity at every real value, split the successive primes >=5 into their odd- and even-indexed subsequences. Each contains half the primes in any interval up to an error at most one, and both have divergent sum of reciprocals (adjacent primes can also be grouped and compared using the prime number theorem). The same Fourier estimate applies to either independent log subseries, so either has a continuous nonnegative density of total mass one and is positive on some nonempty open interval. Each subseries has full real support: both positive and negative allowed deterministic increments have divergent sums in magnitude and their largest step tends to zero. Starting at any finite partial sum, choose the next increment toward a given real target. Eventually the partial sum crosses the target in each direction (otherwise a divergent sum would force a crossing), and subsequent errors are bounded by the largest subsequent jump. Hence a sufficiently long cylinder of positive probability fixes a partial sum as close to the target as desired. The independent random tail converges to 0 in L^2 and can stay in the remaining tolerance with positive probability. Therefore every open interval has positive probability. The convolution of the first density with the second full-support law is then strictly positive at every real point: for any x, choose a nonempty interval of shifts v with x-v in a region where the first density is bounded below. Adding log 3 and exponentiating proves the stated marginal result.

## 5. Sharp large-deviation scale of both tails

For a sign e in {+1,-1}, put D_e=e log S, M_e(t)=log E exp(tD_e). In each local distribution of log sigma^e the higher value is a_ell^e=1/ell+O(ell^-2), the drop from higher to lower is the same d_ell as above, and the winning probability w_ell^e=1/2+O(1/ell). All signs use uniform absolute constants for ell>=5. An extremal finite product satisfies
\[
 e\log3+\sum_{5\le\ell\le t}a_\ell^e
  =\log c_e+\log\log t+o(1/\log t).
\]
This follows from Mertens with the classical prime number theorem error (the needed logarithmic saving follows by partial summation), removing ell=2,3. For the inverse use sigma_+sigma_-=1-(3ell-1)/(ell-1)^3, whose product is K and whose omitted log tail is O(1/(t log t)). This explains the factor 9 in c_-.

Subtract t times this extremal sum from M_e(t). The local summand at ell has, for ell/t=u bounded away from zero and infinity, uniform limit
\[
 L_0(u)+1_{u>1}/u,\qquad L_0(u)=\log[(1+e^{-2/u})/2],
\]
on either side of u=1. Indeed at ell<=t it is log[w+(1-w)e^{-t d}], while at ell>t the extra term is t a_ell. The prime number theorem for any fixed interval [u_0 t,u_1 t] implies Riemann sum convergence with normalization (log t)/t. The summands near the origin are uniformly bounded, giving O(epsilon) for ell<=epsilon t after scaling; those beyond A_0 t are O(t^2/ell^2) by centering E log sigma^e=O(ell^-2), giving O(1/A_0). The integral of the profile is C_1-1: substitute v=1/u and apply integration by parts to log cosh v on (0,1) and log cosh v-v on (1,infinity). The boundary terms combine to -1. Thus
\[
 M_e(t)=t\left(\log c_e+\log\log t+\frac{C_1-1+o(1)}{\log t}\right).
\]

For the derivative, differentiate the original local log expectation, not the moving cutoff. Its local value is
\[
 a_\ell^e-d_\ell\,\frac{(1-w_\ell^e)e^{-t d_\ell}}
 {w_\ell^e+(1-w_\ell^e)e^{-t d_\ell}}.
\]
Subtract the same *unmultiplied* extremal sum from M'_e(t). On ell/t=u in a fixed compact interval on either side of 1, t times the resulting summand tends to
\[
 \frac{\tanh(1/u)-1+1_{u>1}}{u}.
\]
The profile integrates to C_1 by v=1/u. To justify the tails with normalization log t, for ell>A_0 t the derivative is O(t/ell^2) (subtract the mean and bound the tilt with t/ell small). For ell<=epsilon t its difference from the extremum is O(ell^-1 exp(-c t/ell)). For ell<=sqrt(t) the exponential beats even the integer harmonic sum; for sqrt(t)<ell<=epsilon t, use dyadic shells of t/ell with pi(x)=O(x/log x), obtaining a scaled bound O(sum_{j>=0} exp(-c 2^j/epsilon)). These bounds vanish as the compact range expands. The differentiation of the infinite product is justified on compact t-ranges by O_T(ell^-2) for the local log derivative and second derivative; there is no term from differentiating the auxiliary cutoff. Consequently
\[
 M_e'(t)=\log c_e+\log\log t+\frac{C_1+o(1)}{\log t}.
\]
Finally M_e''(t) is the sum of local variances under tilt; each is at most C ell^-2 exp(-c t/ell) because d_ell is O(1/ell), d_ell>=c/ell, and both weights are bounded from zero. Primes >t contribute O(1/(t log t)), primes <=sqrt(t) exponentially less, and dyadic shells between them yield the same bound, by summing O(2^j exp(-c 2^j)/(t log t)). Hence M_e''(t)=O(1/(t log t)) with strictly positive variance for finite t.

Let x=log(c_e tau) and eta=tau^-2. There is a unique sufficiently large t with M'_e(t)=x+eta by strict increase and divergence. The derivative expansion first implies log t~tau, then log t=tau-C_1+o(1). For example multiply the identity log(tau/log t)= (C_1+o(1))/log t-eta by log t; since log t~tau, the difference tau-log t tends to C_1. Under the probability tilt exp(tD_e-M_e(t)), the mean is x+eta and the variance is O(1/(t log t))=o(eta^2). Thus this tilt places probability 1-o(1) in x<D_e<x+2eta by Chebyshev. Markov under the original law gives the upper bound exp(M_e(t)-tx), and reversing the tilt on that interval gives the lower bound (1-o(1))exp(M_e(t)-t(x+2eta)). Both logarithms are -(1+o(1))t/log t by the two expansions and eta=o(1/log t). Substitute the value of t to obtain the displayed exact leading tail. This is analogous to the random Euler product analysis of Granville–Soundararajan, but with the two extremal constants of the prime-square factors. The result is not a claim of novelty for that method.

## 6. Verification scope and remaining problem

The auxiliary Lean file proves the cleared integer local identities and shift formulas as algebra, parity and mod-three exclusions, centered product-grid cancellation, and checks exact finite cyclic examples and the final rational lag bounds via cross multiplication. The independent Python replay counts unit pairs, quadratic roots and the hyperbola bijection, computes Ramanujan sums by inclusion-exclusion independently of their prime factor product, checks CRT moments, and matches exact small actual prime-pair counts. It does not verify any error estimate about large primes, probability limit, or the official eventual-all statement. Since the limit S has support all of (0,infinity), any fixed small positive ratio threshold occurs with positive limiting proportion, but this does not produce a single new nonrepresentation. No stock proof file, reduction or official PR is claimed.
