# Odd double divisor sums: a support obstruction and a limiting abundance law

**Original queue #11, MSE 3779447 / MO 370047.** Let \(\sigma\) denote the ordinary divisor sum of a positive integer and \(I(n)=\sigma(n)/n\). Put \(y=\sigma(x^2)\). We address the equation \(\sigma(y)=2x\sigma(x)\) for odd \(x\), but **do not settle whether there is an odd solution**. The tests and Lean kernel cover only the finite and algebraic assertions explicitly listed in VERIFICATION.md.

## 1. Results

1. If \(x\) is an odd solution, \(y\) has at least **three distinct prime divisors**. If \(y\) has exactly three, then \(3\mid y\). If its support is \(\{3,5,q\}\), then \(q\equiv1\pmod {30}\); for every \(p^e\parallel x\), \(2e+1\) is prime and equals \(\operatorname{ord}_q(p)\). In particular \(q\nmid x\).
2. For each fixed \(\epsilon>0\), the number of odd solutions up to \(X\) is \(O_\epsilon(X/(\log X)^{1-\epsilon})\). This is a direct bound for the necessary deficiency condition, not a consequence asserted from density zero.
3. There is a more precise abundance law on the odd integers. Define the *powerful part* \(B(x)=\prod_{p^e\parallel x,\ e\ge2}p^e\) and let
   \[
   A(b)=\prod_{q\equiv2\ (3)} I\big(q^{v_q(\sigma(b^2))}\big),\qquad
   M=\lim_{Z\to\infty}\frac{\prod_{q\le Z,\ q\equiv1\ (3)}(1-1/q)^{-1}}{\sqrt{\log Z}}>0 .
   \]
   Products subscripted \(p,q\) in this note are over primes. For odd \(x\) uniform up to \(X\),
   \[
   \log I(\sigma(x^2))-\log A(B(x))-\log(3M/2)
     -\tfrac12\log\log\log\log X
       \longrightarrow 0
       \quad\text{in }L^1.                                      \tag{1}
   \]
   The four iterated logarithms in (1) are the logarithm of the square-root **three**-log growth scale. In particular, the ratio \(I(\sigma(x^2))/(A(B(x))\sqrt{\log\log\log X})\) tends to \(3M/2\) in probability. The formula for the class-\(2\) factor \(A(B(x))\) is exact even before taking limits.

Put independent geometric variables \(V_p\) on the odd primes, with \(\Pr(V_p=e)=(1-1/p)p^{-e}\) for \(e\ge0\). Write \(B_\infty=\prod_{V_p\ge2}p^{V_p}\), almost surely finite. The limiting law of \(I(y)/\sqrt{\log\log\log X}\) is \((3M/2)A(B_\infty)\), a **nonconstant discrete** law. It has mass at least \(8/\pi^2\) at \(3M/2\), and mass at least \(2/(3\pi^2)\) at \((3M/2)(133/121)\). There may be additional contributions to either atom. If the normalized numerator of the original equation is wanted instead, \(\sigma(y)/(x\sigma(x)\sqrt{\log\log\log X})\) converges in distribution to
\[
 (3M/2)\,A(B_\infty)\prod_{V_p\ge1}
 \left(1+\frac{p^{V_p}-1}{p^{V_p}(p^{V_p+1}-1)}\right).           \tag{2}
\]
Here the two random factors in general share the same valuations and are not replaced by independent samples.

## 2. Local algebra and the complete low-support obstruction

For \(p^e\parallel x\), \(e\ge1\), put \(t=p^e\). The local factor of \(T(x)=\sigma(x^2)/(x\sigma(x))\) equals
\[
 T_{p,e}=\frac{p t^2-1}{t(pt-1)}
        =1+\frac{t-1}{t(pt-1)}
        \le 1+\frac1{p(p+1)}
        =\frac{1-p^{-3}}{1-p^{-2}} .
\]
The inequality follows on clearing the positive denominators: the slack is
\((t-p)(pt-p-1)\ge0\). Equality at \(e=1\) also proves the sharpness of the finite-support cap and gives the known Euler product bound of Jagy/Wong. For odd \(x\) the sharp global supremum is
\[
 T_{\rm odd}=\prod_{p\text{ odd}}\frac{1-p^{-3}}{1-p^{-2}}
   =\frac67\,\frac{\zeta(2)}{\zeta(3)} ,
\]
approached along odd squarefree primorials. For the following comparisons we only need the rational bounds
\[
 T(x)<65/54,\qquad 3\nmid x\ \Longrightarrow\ T(x)<10/9.
\]
For the first, replace all factors except \(p=3\) by \((1-p^{-2})^{-1}\), and allow every odd prime. The ratio of the exact cap at 3 to the Euler factor there is \(26/27\), and the odd Euler product is \(\pi^2/8<10/8\). For the second omit 3 from the latter Euler product, giving \(\pi^2/9<10/9\).

Each \(\sigma(p^{2e})\) is odd for odd \(p\), so \(y\) is odd. The case \(x=1\) fails, and for \(x>1\), \(T(x)>1\). Hence at a solution \(y>1\) and \(108/65<I(y)=2/T(x)<2\). The strict geometric caps \(I(q^f)<q/(q-1)\) eliminate one prime and any two primes except \(\{3,5\}\) or \(\{3,7\}\): without 3 the two largest caps are \(5/4,7/6\); with 3 and second prime at least 11 the product is at most \(33/20\). They also eliminate three primes without 3, since \((5/4)(7/6)(11/10)=77/48<108/65\).

To eliminate \(\{3,5\}\), the following more general local fact helps. If \(q\) is an odd prime with \(q-1\) a power of two and \(k\) is odd, then for \(S_k(p)=1+p+\cdots+p^{k-1}\), a prime \(q\mid S_k(p)\) requires \(p\equiv1\bmod q\). Indeed \(p=0\bmod q\) gives \(S_k=1\bmod q\), while \(p\not\equiv0,1\) would have nontrivial odd order dividing \(k\) and also dividing \(q-1\). If \(p\equiv1\bmod q\), then \(v_q(S_k(p))=v_q(k)\) by the usual odd-prime lifting identity. One direct proof is to write \(p=1+u\) with \(q\mid u\): for \(q\nmid s\), \((1+u)^s-1\) has valuation \(v_q(u)\) by the binomial expansion; for \(s=q\), \(qu\) is the unique least-valuation term so the valuation increases by one. Apply these statements to \(k=q^a s\). Since \(S_k(p)>k\) for \(p\ge2,k\ge2\), it cannot have all prime factors of the indicated power-of-two type: their valuations would imply \(S_k(p)\mid k\). Thus \(y\) cannot be supported on 3 and 5.

If \(y\) is supported on 3 and 7, \(3\nmid x\): otherwise, for \(3^e\parallel x\), \(S_{2e+1}(3)\) is \(1\bmod3\), and cannot be divisible by 7 because 3 has order 6 modulo 7 and \(2e+1\) is odd. This divisor greater than one cannot have the proposed support. The cap without input 3 gives \(I(y)>9/5\), but support on 3 and 7 gives \(I(y)<7/4\), contradiction.

For the last assertion, whenever an odd prime \(r\mid k\), \(S_r(p)\mid S_k(p)\). Its \(r\)-valuation is at most 1 (if \(p\equiv1\bmod r\), apply the lifting identity; if not, \(S_r(p)\not\equiv0\bmod r\) by Fermat's theorem and the \(p=0\bmod r\) case). Since \(S_r(p)>r\), some other prime divisor has \(p\)-order exactly \(r\). If \(y\) is supported on \(\{3,5,q\}\), only \(q\) can have that odd order. It follows that for each input \(p^e\parallel x\), \(k=2e+1\) cannot contain two different prime divisors. If \(r^2\mid k\), repeat with \(S_r(p^r)\mid S_{r^2}(p)\mid S_k(p)\), giving \(p^r\)-order \(r\) modulo \(q\), contradictory to \(p\)-order \(r\). Therefore \(k=r\) is prime and \(r\mid q-1\). If \(3\mid y\) then some input \(k\) is divisible by 3 by the power-of-two-type argument, and similarly 5. Thus \(30\mid q-1\). These exact restrictions do not rule out this last support configuration.

## 3. An elementary quantitative count of possibly deficient outputs

Let \(Q\) be any fixed finite set of primes \(q\equiv1\bmod3\), and let \(S\subseteq Q\) consist of those not dividing a proposed \(y\) with \(I(y)<2\). Since \(I(y)\ge\prod_{q\in Q\setminus S}(1+1/q)\),
\[
 \prod_{q\in S}(1+1/q)>\frac12\prod_{q\in Q}(1+1/q).               \tag{3}
\]
For \(p\parallel x\), \(p^2+p+1\mid y\). At each \(q\in S\), it follows that \(p\) avoids the two nontrivial cube roots modulo \(q\). CRT implies that the fraction of allowed reduced classes modulo \(\prod_{q\in S}q\) is
\[
 \beta_S=\prod_{q\in S}\Big(1-\frac{2}{q-1}\Big)
   \le \prod_{q\in S}(1+1/q)^{-2}
   <\left(\frac2{\prod_{q\in Q}(1+1/q)}\right)^2                  \tag{4}
\]
for the relevant \(S\), provided the last product over \(Q\) exceeds 2. The pointwise comparison is the polynomial identity \((q-1)q^2-(q-3)(q+1)^2=5q+3\). The reciprocal prime sum in the class \(1\bmod3\) diverges (Mertens in progressions), so one fixed \(Q=Q(\epsilon)\) makes (4) less than \(\epsilon\) for every attainable \(S\). This choice is made before \(X\to\infty\).

For each fixed \(S\), let \(f\) be multiplicative with \(f(p)=0\) on the excluded reduced classes, \(f(p)=1\) on the remaining primes (including the finitely many dividing the modulus, as a harmless relaxation) and \(f(p^e)=1\) for \(e\ge2\). Then \(f(x)=1\) for every odd \(x\) with the specified missing set. Exactly decomposing each \(\log n\) by its prime powers gives the upper bound
\[
 \sum_{n\le X} f(n)\log n
 \le\sum_{m\le X} f(m)\sum_{p^e\le X/m} e\log p
 \ll X\sum_{m\le X}\frac{f(m)}m.
\]
The prime-power inner bound follows from Chebyshev's \(\sum_{p\le U}\log p\ll U\); the \(e\ge2\) contributions are \(O(\sqrt U\,\log^3(2U))\), hence \(O(U)\) with a larger absolute constant. The factorization \(n=mp^e\) uses the exact \(p\)-part, then drops the coprimality only for an upper bound. The Euler bound on the last sum is
\[
 \sum_{m\le X} f(m)/m
 \le \prod_{p\le X}(1+f(p)/p+O(p^{-2}))
 \ll_S (\log X)^{\beta_S}
\]
by Mertens in the finitely many reduced residue classes. Splitting \(n\le\sqrt X\), and using \(\log n\ge\tfrac12\log X\) on its complement, yields \(O_S(X/(\log X)^{1-\beta_S})\). Summing over finitely many \(S\) satisfying (3) proves the asserted bound. All constants may depend on \(\epsilon\); no tuning \(Q\) as a function of \(X\) is used.

## 4. The many-primes lower estimate

Write \(x\) uniform on the odd positive integers up to \(X\), and put \(L=\log\log X\), \(Y=L/\log L\) (all statements below take \(X\) large). Decompose exactly:
\[
 y=\sigma(B(x)^2)\prod_{p\parallel x}(p^2+p+1).
\]
An odd prime \(q\mid p^2+p+1\) is either 3 (and \(p\equiv1\bmod3\)) or \(1\bmod3\), by factoring \(p^3-1\). In the latter case there are two reduced residue classes modulo \(q\) with \(p^2+p+1=0\bmod q\), since the nonzero residues form a cyclic group. This proves the exact class-2 factor assertion.

For a prime \(q\equiv1\bmod3\) with \(q\le Y\) or for \(q=3\), count
\[
 Z_q=\sum_{\substack{\exp(L^2)\le p\le X^{1/8}\\p^2+p+1\equiv0\ (q)}}1_{\{p\parallel x\}} .
\]
Thus \(v_q(y)\ge Z_q\) and uniformly \(m_q=\mathbb E Z_q\gg L/q\). To see this, for odd \(p\) the exact-one probability is \(p^{-1}-p^{-2}+O(1/X)\), by counting odd multiples in each floor. The Siegel--Walfisz PNT in progressions applies uniformly for all \(u\ge\exp(L^2)\) and \(q\le Y+3\) (in particular, \(q\le\log u\)). Its \(\pi(u;q,a)\) form follows, for example, by removing higher prime powers and partial summation from the Mangoldt version with error \(O(u\exp(-c\sqrt{\log u}))\). Integrated from \(\exp(L^2)\) to \(X^{1/8}\), the main reciprocal sum for each root class is \((L-O(\log L))/(q-1)\); the error is \(O((L+1)e^{-c' L})\), and the \(p^{-2}\) and floor corrections are \(o(1)\). These are negligible uniformly against \(L/q\). For two distinct primes, the probability that both are exact-one is the product of their limiting individual probabilities plus \(O(1/X)\), by four floor counts for intersections of divisibility conditions. Hence \(\operatorname{Var} Z_q\le m_q+O(X^{-3/4})\); the pair-floor error uses at most \(X^{1/4}\) pairs. No independence between different \(q\)'s is assumed.

For each \(q\), the log shortage from the saturated \(q\)-factor is
\[
 -\log(1-q^{-v_q(y)-1}).
\]
On the event \(Z_q<m_q/2\) this is at most \(2/q\); the probability is \(O(1/m_q)\) by Chebyshev. Otherwise it is at most \((2/q)q^{-m_q/2}\). Thus, summed over \(q\le Y\) in class 1 and over 3, the expected log shortage is \(O(Y/L)+o(1)=o(1)\): the first term sums \(O(1/L)\) over each prime, and the second is dominated by \(\sum_{j\ge3}2j^{-1-c\log L}\). In particular the \(q=3\) factor tends to \(3/2\) with \(L^1\) logarithmic loss.

## 5. The reciprocal-prime upper tail

For \(q>L\), the log \(q\)-factor is at most \(2/q\). Contributions from \(\sigma(B(x)^2)\) have total expected log weight \(O(1/L)\): for all \(p^j\le X\), the odd sample probability of divisibility by \(p^j\) is \(O(p^{-j})\). Therefore
\[
 \mathbb E\log B(x)\ll\sum_{p\ge3} \log p\left(2/p^2+\sum_{j\ge3}p^{-j}\right)=O(1);
\]
also \(\log\sigma(B(x)^2)\le4\log B(x)\). The sum \(1/q\) past \(L\) from this factor is at most \(L^{-1}\log(\sigma(B(x)^2))/\log 2\). Sharing a prime between the two source factors is harmless for an upper bound. Primes \(q>(\log X)^2\) dividing the full \(y\) can be discarded with pointwise log weight \(O(1/\log X)\), since \(\log y\le4\log X\).

For the remaining primes \(L<q\le(\log X)^2\) arising from the exact-one part, use
\[
 \mathbb E \sum_{q} \frac{1_{\{\exists p\parallel x:\ q\mid p^2+p+1\}}}{q}
 \ll \sum_{L<q\le(\log X)^2}\frac1q
   \sum_{\substack{p\le X\\p^2+p+1\equiv0\ (q)}}\frac1p.            \tag{5}
\]
The expectation uses \(\Pr(p\parallel x)\ll1/p\) and a union bound, not independence. For a root class, the minimal positive representative \(a\) satisfies \(a^2+a+1\ge q\), so \(a\gg\sqrt q\); the sum of \(1/p\) over that class for \(p\le q^2\) is \(O(q^{-1/2}+(\log q)/q)\) even when counting all integers. Beyond \(q^2\), Brun--Titchmarsh and partial summation bound it by \(O(L/q)\), since \(\log(u/q)\ge(\log u)/2\) for \(u\ge q^2\). The sum in (5) is
\[
 O\!\left(L^{-1/2}+\frac{\log L}{L}+L\sum_{q>L}q^{-2}\right)=o(1),
\]
where \(\sum_{q>L}q^{-2}\ll (L\log L)^{-1}\) by the ordinary Chebyshev prime-count upper bound and partial summation. This completes the needed \(L^1\) upper control.

## 6. Normalization and the exact law

Let \(P(Z)=\prod_{q\le Z,\ q\equiv1\ (3)}(1-1/q)^{-1}\). The log class-1 contribution lies between \(\log P(Y)\) minus the nonnegative small-prime shortage from §4, and \(\log P(L)\) plus the nonnegative tail from §5. These two deterministic comparison terms, minus \(\log M+\tfrac12\log\log L\), each tend to zero by the fixed-modulus Mertens theorem: \(\log Y=\log L-\log\log L\sim\log L\). Since \(\sqrt{\log L}=\sqrt{\log\log\log X}\), taking also the 3-factor and the exact class-2 part proves (1). This uses a log \(L^1\) claim; it does not automatically assert an \(L^1\) limit for the abundance ratio itself.

For any fixed finite set of odd primes, its exact valuation vector in the odd sample tends to the independent geometric law by CRT and floor counts. The probability of any \(p>P\) entering \(B(x)\) is at most \(C\sum_{p>P}p^{-2}\), uniformly in \(X\), and the same holds in the model. Thus finite-valuation restrictions plus the tail bound give convergence in distribution of \(B(x)\), in fact in total variation: on finitely many primes truncate each exponent before applying CRT, and the dropped mass tends uniformly to zero. The model has only finitely many \(V_p\ge2\) almost surely by Borel--Cantelli. The product \(T(x)\) has a deterministic uniformly summable log tail \(O(\sum_{p>P}p^{-2})\) by §2, both in the sample and in the model; hence the pair \((B(x),T(x))\) converges jointly with the same valuation vector. Convergence in probability in (1) and this joint convergence give (2) and the stated law for \(I(y)\).

For the two atoms, \(B_\infty=1\) with probability \(\prod_{p\ge3}(1-p^{-2})=8/\pi^2\). The probability of \(B_\infty=9\) is this quantity times \(((1-1/3)3^{-2})/(1-3^{-2})=1/12\), giving \(2/(3\pi^2)\). Since \(\sigma(81)=121=11^2\), \(A(9)=133/121\ne1=A(1)\). Thus the limit is nonconstant rather than just a missing deterministic leading constant.

**Scope.** The original existence problem, even on the remaining small-support cases, is not resolved. Earlier finite searches and the previous simple double-abundancy lower bound are credited, not re-counted. The estimates use classical prime distribution results, and no cryptographic hardness or integer factoring algorithm is studied. The novelty claim is only the distinct scope of this packet relative to inspected work, not literature-wide priority.
