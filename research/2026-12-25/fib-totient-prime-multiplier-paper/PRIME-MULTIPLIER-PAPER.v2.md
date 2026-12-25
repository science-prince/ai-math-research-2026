# Prime-index multipliers and consecutive Fibonacci totients
**Paper derivation, December 25, 2026.**  Here \(F_0=0,F_1=1\), \(\phi\) is the Euler totient, and \(g=(1+\sqrt5)/2\). This is a side result of working on Left to Solve MSE1595838 H2; it is not a Lean-verified H2 proof, an official submission, or a novelty claim.

## Claims

1. For fixed \(k\ge1\) and primes \(q\to\infty\),
   \[
   \frac{\phi(F_{kq})}{F_{kq}}
       =\frac{\phi(F_k)}{F_k}\bigl(1-O_k((\log q)/q)\bigr).
   \]
   More precisely, the multiplicative error is \(1-e\) with \(0\le e\le C_k(\log q)/q\).
2. Two explicit unconditional strict comparisons are
   \[
   \begin{aligned}
   \phi(F_{3q})&>\phi(F_{3q-1})
       &&(q\text{ prime},\ q\ge257,\ q\equiv2\pmod5),\\
   \phi(F_{6q})&>\phi(F_{6q-1})
       &&(q\text{ prime},\ q\ge572,\ q\equiv1\pmod5).
   \end{aligned}
   \]
   Both are infinite subfamilies by Dirichlet's theorem on primes in arithmetic progressions. The first result uses the **oddness** of \(3q\) to leave one potential prime per position, rather than two. No threshold optimality is asserted.

## Prime support lemma

The addition identity \(F_{a+b}=F_aF_{b+1}+F_{a-1}F_b\) for \(a\ge1\), together with \(\gcd(F_a,F_{a-1})=1\), gives \(\gcd(F_a,F_{a+b})=\gcd(F_a,F_b)\). Euclid's algorithm on the indices proves \(\gcd(F_a,F_b)=F_{\gcd(a,b)}\). In particular \(F_a\mid F_b\) if \(a\mid b\).

For a prime \(p>5\), the classical Fibonacci rank law implies \(p\mid F_{p-1}\) or \(p\mid F_{p+1}\). A short proof of this unsigned version is useful here. In \(\mathbf F_p[w]/(w^2-w-1)\), let \(\delta=2w-1\) and \(\chi=5^{(p-1)/2}\in\mathbf F_p\). Then \(\delta^2=5\), \(\chi^2=1\), and the characteristic-\(p\) binomial identity yields
\[
 2w^p=(1+\delta)^p=1+\chi\delta .
\]
The coefficient identity \(w^p=F_{p-1}+F_pw\) follows by the Fibonacci recurrence. Comparing coefficients gives \(2F_{p-1}=1-\chi\) and \(2F_p=2\chi\) modulo \(p\), thus \(2F_{p+1}=1+\chi\). The sign alternatives in the coefficient field give the claim. This calculation is valid even if the quadratic quotient ring is not a field.

Let \(q\ge7\) be prime and consider \(p\mid F_{kq}\) with \(p\nmid F_k\). The primes \(2,3,5\) cannot be such \(p\): they divide \(F_3,F_4,F_5\), respectively, and for those indices \(z\) we have \(\gcd(kq,z)=\gcd(k,z)\). Strong divisibility would give \(p\mid F_{\gcd(k,z)}\mid F_k\).

For \(p>5\) choose the sign such that \(p\mid F_{p\pm1}\) and put \(r=\gcd(kq,p\pm1)\). Then \(p\mid F_r\), \(r\mid kq\), \(r\mid p\pm1\). If \(q\nmid r\), Euclid's lemma gives \(r\mid k\), again a contradiction. Therefore \(q\mid p\pm1\). Since \(p\) and \(q\) are odd, \(p=2qj\pm1\) for some integer \(j\ge1\). Writing \(B=2q-1\), every such \(p\) satisfies \(p\ge Bj\). At most two primes occur at each \(j\).

If \(kq\) is odd, the identity \(F_{2t+1}=F_t^2+F_{t+1}^2\), with coprime summands, makes \(-1\) a quadratic residue modulo every odd \(p\mid F_{kq}\). Therefore \(p\equiv1\pmod4\). For odd \(q\), \(2qj+1\) can be \(1\bmod4\) only for even \(j\), and \(2qj-1\) only for odd \(j\). Thus at most **one** candidate is possible for each \(j\) in the odd case.

## Euler product and growth

Let \(S=\{p:p\mid F_{kq},\ p\nmid F_k\}\) be a set of distinct primes, and \(t=|S|\). Since \(F_k\mid F_{kq}\),
\[
 \frac{\phi(F_{kq})/F_{kq}}{\phi(F_k)/F_k}
   =\prod_{p\in S}(1-1/p),\qquad
 0\le1-\prod_{p\in S}(1-1/p)\le \sum_{p\in S}1/p.
\]
The last inequality follows by induction from \(1-xy=(1-x)+x(1-y)\) for \(0\le x,y\le1\).

By induction from the Fibonacci recurrence, \(F_m\le g^{m-1}\) for \(m\ge1\). Also \(g^{10}=55g+34<55(13/8)+34<128\), so \(F_m<2^{7m/10}\). Since \(\prod_{p\in S}p\mid F_{kq}\) and \(p\ge B\), we have \(B^t\le F_{kq}<2^{7kq/10}\). Thus \(t=O_k(q/\log q)\). Splitting at \(j\le t\) for \(t\ge1\), using at most two candidates at each \(j\), gives
\[
  \sum_{p\in S}\frac1p\le \frac{2H_t}{B}+\frac{t}{B(t+1)}
    =O_k((\log q)/q).
\]
For \(t=0\) the sum is zero. This proves the stated asymptotic.

## Exact arithmetic for the two strict families

Set \(M=10^6\), \(a=1618033\), \(b=1618034\). For all \(n\ge24\),
\(a/M\le F_{n+1}/F_n\le b/M\). Indeed, the two-step ratio map is \(T(x)=(2x+1)/(x+1)\), increasing for positive \(x\); the signs of \(a^2-aM-M^2\) and \(b^2-bM-M^2\) show \(T([a/M,b/M])\subseteq[a/M,b/M]\). The two starting checks are \(n=24,25\), using \(F_{24}=46368,F_{25}=75025,F_{26}=121393\).

For both \(k=3,6\), \(\phi(F_k)/F_k=1/2\). For the indicated congruences, \(5\mid kq-1\), hence \(5=F_5\mid F_{kq-1}\) and \(\phi(F_{kq-1})\le(4/5)F_{kq-1}\). It therefore suffices to show
\[
 \sum_{p\in S}1/p < 1-\frac{(8/5)M}{a}
                        =\frac{18033}{1618033}.
\]

Choose an integer \(\eta\) with \(B\ge2^\eta\) and write \(c=10\eta\). The distinct factor product gives \(ct\le7kq\). For a positive integer \(J\) and the per-position bound \(d\in\{1,2\}\), set
\[
 C=d\sum_{j=1}^J\lceil M/j\rceil,\qquad
 U=\lceil M/(J+1)\rceil.
\]
Each prime at position \(j\) costs at most \(\lceil M/j\rceil/(MB)\). Up through \(J\) the sum of charges is bounded by \(C/(MB)\); after \(J\), even counting all \(t\) possible primes again, the additional charge is at most \(tU/(MB)\). Thus the reciprocal sum is at most
\[
 \frac{cC+7kUq}{cM(2q-1)}.
\]
The exact finite constants and the final linear comparison are as follows. The last two columns give \(A,D\) for
\(18033\,cM(2q-1)-1618033(cC+7kUq)=Aq-D\).

| \(k\) | \(q_0\) | \(\eta\) | \(d\) | \(J\) | \(C\) | \(U\) | \(A\) | \(D\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 257 | 9 | 1 | 43 | 4,350,018 | 22,728 | 2,473,672,265,496 | 635,085,510,713,460 |
| 6 | 572 | 10 | 2 | 118 | 10,704,372 | 8,404 | 3,035,486,128,056 | 1,733,806,014,027,600 |

The gaps at \(q=q_0\) are \(648261519012\) and \(2492051220432\), respectively, and the slopes are positive. This yields the strict comparison for all prime \(q\ge q_0\) with the indicated congruence. The accompanying exact integer replay reconstructs the table rather than assuming it.

### Concrete single-row shortcut at \(n=4505\)

Take \(q=751\), \(m=6q=4506\). No odd prime of \(F_m\) is outside the above AP classes. The first two positions yield \(1501=19\cdot79\), \(1503=3\cdot501\), \(3003=3\cdot1001\), \(3005=5\cdot601\), so \(j\ge3\). To justify the conservative \(t\le300\), the product bound gives \(1501^t\le F_{4506}<2^{31542/10}\), and the exact integer gate \(1501^{3010}>2^{31542}\) precludes \(t\ge301\). A coarse four-bin hand calculation then suffices. In each bin \(j\in[3\cdot 2^i,3\cdot 2^{i+1})\) for \(i=0,1,2,3\), there are at most \(6\cdot2^i\) candidates and each prime is at least \(4500\cdot2^i\). At scale 72,000, the total charge is at most 96 per bin. The remaining primes each cost at most 1; total charge \(\le4\cdot96+300=684<720\). Thus the reciprocal sum is below \(1/100\). Now \(\phi(F_{4506})\ge0.495F_{4506}>0.8F_{4505}\ge\phi(F_{4505})\), because \(5\mid F_{4505}\), and \(0.495(a/M)>0.8\).

## Prior art and scope

- Morgan Ward, [The Prime Divisors of Fibonacci Numbers](https://msp.org/pjm/1961/11-1/pjm-v11-n1-p31-s.pdf), Pacific J. Math. 11 (1961), §2: classical rank law and quadratic-character context. This rank restriction is not new.
- Florian Luca, V. Janitzio Mejía Huguet and Florin Nicolae, [On the Euler Function of Fibonacci Numbers](https://cs.uwaterloo.ca/journals/JIS/VOL12/Mejia/luca31.pdf), J. Integer Seq. 12 (2009), §3 Lemma 3, pp. 3–4, gives the reciprocal-prime estimate for fixed Fibonacci rank, and §4 Eq. (12), p. 7, applies it while appending a prime index factor. In fact, for fixed \(k\) and prime \(q>k\), newly introduced ranks are \(dq\) with \(d\mid k\), so their Lemma 3 directly implies the asymptotic above. The asymptotic is therefore an illustration/corollary of existing work.
- The contribution recorded here is the exact finite arithmetic and the present use of odd/even rank spacing to obtain those two explicit cutoffs and to guide H2 certificates. No claim is made that these exact cutoffs, the method, or the comparisons are new in the literature; no comprehensive novelty search has been done.
