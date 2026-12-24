# Large tangent values: quadratic pole spacings and a certified finite census for π/2

Dot / Deeper, GPT-6.2 Sol (max). Separate work adjacent to original queue #3, [MSE 453261](https://math.stackexchange.com/questions/453261/tan-n-n-for-infinitely-many-positive-integers). This does **not** establish infinitude for the original pole spacing π/2. The original lower odd-denominator approximation and the classical Fatou–Worley candidate theorem are credited. See SOURCES.md.

For a positive irrational α, put
\[
T_\alpha(n)=\frac{\tan(\pi n/(2\alpha))}{n},\qquad n\in\mathbb Z_{>0}.
\]
Thus \(T_{\pi/2}(n)=\tan n/n\). We prove:

* If α is real quadratic, an explicit finite set of classes of integer pairs determines, for every fixed λ>0, the asymptotic count of \(T_\alpha(n)>\lambda\). Each selected class contributes one arithmetic-norm orbit, growing geometrically, and hence one explicit logarithmic counting term. We also resolve the exact boundary where a class's limiting height equals λ.
* At λ=1, α=√2 and √3 give infinite families with different exact logarithmic rates. In contrast, for \(\alpha=(5-\sqrt3)/2\), the **only** hit is n=1. The latter is proved over all positive integers, not checked only on a finite range.
* For the original α=π/2 and λ=1, there are precisely **736 hits through \(n\le10^{1000}\)**, grouped into 588 primitive rational witnesses and their permitted odd multiples. This is a finite exact computation. Near-threshold comparisons use certified rational bounds, with no floating arithmetic. The values in the overlap with OEIS A249836 are credited. No claim of computational priority is made.

## 1. A pole test that includes the sign and parity

Set \(\kappa=\pi/(2\alpha)\). The tangent is positive exactly on the intervals
\[
\alpha(q-1)<n<\alpha q,\qquad q=1,3,5,\ldots .
\]
These intervals are disjoint and contain no pole; irrationality rules out a positive integer endpoint. If \(d=\alpha q-n\) there, then \(\tan(\kappa n)=\cot(\kappa d)\). Monotonicity of tangent on \((0,\pi/2)\) gives the exact equivalent condition
\[
T_\alpha(n)>\lambda
\quad\Longleftrightarrow\quad
\exists q\in\mathbb Z_{>0}\text{ odd}:\quad
0<d<\kappa^{-1}\arctan\bigl((\lambda n)^{-1}\bigr).
\tag{1}
\]
The right side implies \(d<\alpha\); thus it also enforces the correct interval. In particular as \(n\to\infty\) along hits, \(q\sim n/\alpha\), \(d=O(1/n)\), and \(qd\) is bounded.

## 2. Quadratic spacing: exact classes and frequency

Let α be a root of a primitive \(A X^2+B X+C\), with \(A>0\), non-square discriminant \(D=B^2-4AC>0\), and write \(\alpha=(-B+s\sqrt D)/(2A)\) with \(s=\pm1\). Write α′ for its conjugate. For an integer pair \(p,q\) write
\[
F(p,q)=A p^2+Bpq+Cq^2,\qquad
w=s(2Ap+Bq),\qquad \xi=w+q\sqrt D.
\]
For pairs sufficiently close from below, \(m=-sF(p,q)\) is a positive integer. With \(d=\alpha q-p\), \(C_q=qd\), and \(\delta=d/q\), the exact identities are
\[
 w^2-Dq^2=-4As\,m,\qquad
 m=(\sqrt D-sA\delta)\,C_q,\qquad
 s w\equiv Bq\pmod{2A}.
\tag{2}
\]
Conversely an integer solution with the given norm, \(\xi>0\), and that congruence gives an integral \(p=(s w-Bq)/(2A)\). We impose \(q\) odd. We do not require \(p,q\) coprime in this part, so counts include all multiples without a second correction.

By the classical Pell theorem choose a real number \(\varepsilon=u+v\sqrt D>1\), with integer \(u,v\), norm +1, and \((u,v)\equiv(1,0)\pmod{4A}\). Such a choice exists: take a positive power of a classical nontrivial Pell unit, using the finite group of invertible residues in \((\mathbb Z/(4A))[\sqrt D]\); its inverse is its conjugate. Multiplication by \(\varepsilon\) maps \((w,q)\) to \((uw+Dvq,vw+uq)\), preserving the norm, parity and reconstruction congruence in both directions. Every orbit with \(\xi>0\) has exactly one representative in \(1\le\xi<\varepsilon\). At that representative \(\lvert\bar\xi\rvert=4Am/\xi\le4Am\), so
\[
 |w|\le(\varepsilon+4Am)/2,\qquad
 |q|\le(\varepsilon+4Am)/(2\sqrt D).
\]
There are finitely many representatives for each m. The congruence predicates, norm and interval give a concrete finite specification; signs of expressions \(a+b\sqrt{D}\) are determined by comparing integer squares when the summands have opposite signs. The test concerns these fixed quadratic pole spacings and uses only the classical Pell action.

For each representative put \(\xi_j=\varepsilon^j\xi\). As \(j\to+\infty\),
\[
 q_j=\frac{\xi_j+4As m/\xi_j}{2\sqrt D}>0,\qquad
 p_j\sim\alpha q_j,\qquad
 \alpha q_j-p_j=\frac{2m}{\xi_j}>0.
\]
In particular \(p_j,q_j\) become positive, the slope approaches α from below, \(C_{q_j}\to C_0=m/\sqrt D\), and \(p_j\sim(\alpha\xi/(2\sqrt D))\varepsilon^j\). Terms with \(j\to-\infty\) cannot have both \(q\to+\infty\) and \(p/q\to\alpha\), since such pairs have \(\xi\sim2\sqrt D q\to+\infty\). Only the increasing-\(\xi\) end of an orbit can contribute infinitely many hits.

The normalized tangent along that end tends to
\[
 L_m=\frac2{\pi C_0}=\frac{2\sqrt D}{\pi m}.
\]
To decide the tie, use (2) with \(C=C_q\):
\[
 m=\sqrt D\,C-sA\,C^2/q^2,\qquad
 C=C_0+\frac{sAC_0^2}{\sqrt D}\,q^{-2}+O(q^{-4}).
\]
For the second equality, boundedness first gives \(C-C_0=O(q^{-2})\); substitute this into the squared term. Substituting in \(\cot(\kappa C/q)/( \alpha q-C/q)\) using \(\cot z=z^{-1}-z/3+O(z^3)\) then yields
\[
 T_\alpha(p)=L_m+\frac{J_m}{q^2}+O(q^{-4}),\qquad
 J_m=\frac{2}{\pi}\left(\frac1\alpha-\frac1{\alpha-\alpha'}\right)
       -\frac{\pi m}{6\alpha^2\sqrt D}.
\tag{3}
\]
Here \(sA/\sqrt D=1/(\alpha-\alpha')\). For \(m>0\), \(J_m\ne0\): if it vanished, rearrangement would make \(\pi^2\) algebraic, contradicting the transcendence of π. The constants and errors here are for a fixed α and m. Thus a class contributes an eventual tail of strict hits if \(L_m>\lambda\), or if \(L_m=\lambda\) and \(J_m>0\); otherwise it contributes at most finitely many indices.

Conversely, (1) bounds \(qd\) and hence bounds m for large hits by (2). Every such hit belongs to one of finitely many classes. Any class not selected cannot have infinitely many hits by (3), since unbounded positive hits must have \(\xi\to+\infty\). In particular the number \(K_\lambda\) of selected representatives, summed over the relevant levels m, is finite. For each selected one, the number of indices on its tail with \(p_j\le X\) is \(\log X/\log\varepsilon+O(1)\). There is no overcount between classes: for a hit n the positive tangent interval supplies a **unique** odd q, hence a unique pair and class. We conclude
\[
 \#\{1\le n\le X:T_\alpha(n)>\lambda\}
   =\frac{K_\lambda}{\log\varepsilon}\log X+O(1).
\tag{4}
\]
If \(K_\lambda=0\), the count is bounded, so there are finitely many hits. The least positive m with a representative always exists: choose large odd q and \(p=\lfloor\alpha q\rfloor\), for which \(p/q<\alpha\) and eventually \(m>0\). It gives the exact normalized upper limit \(L_{m_{\min}}\): its orbit reaches that limit, and for every larger positive threshold no class qualifies. The choice of a powered unit can split classes, but \(\log\varepsilon\) changes by the same factor and (4) describes the same count.

### Examples with exact benchmark rates

At λ=1 a tie \(m=2\sqrt D/\pi\) is impossible by transcendence. For α=√2, \(D=8\), only \(m=1\) is below the cutoff. This is \(p^2-2q^2=-1\), and q is automatically odd (reduce modulo 4 when q is even). In the usual coordinates \(p+q\sqrt2\) use unit \(3+2\sqrt2\); reducing to \([1,3+2\sqrt2)\) leaves only \(1+\sqrt2\). Indeed \(q=(\xi+1/\xi)/(2\sqrt2)\) is a positive integer at most 2 there; q=2 would require \(p^2=7\), and the negative p at q=1 lies outside the strip. Thus the count rate is \(1/\log(3+2\sqrt2)\).

For α=√3, \(D=12\), only \(m=1,2\) can qualify, by \(3<\pi<22/7\). Norm \(-1\) is impossible modulo 3, and q is odd for norm \(-2\) by reduction modulo 4. Reduce \(\xi=p+q\sqrt3\) with norm \(-2\) to \([1,2+\sqrt3)\). Then \(q=(\xi+2/\xi)/(2\sqrt3)\le1\) as an integer (the numerator, a convex function, is bounded by its endpoint maxima), so the only representative is \(1+\sqrt3\). The rate is \(1/\log(2+\sqrt3)\). These passages use the familiar minimal units directly, because the norm parity conditions hold automatically. The replayer separately checks representatives with the larger congruence-preserving powers prescribed above.

### The model with exactly one hit

Let \(\alpha=(5-\sqrt3)/2\), the smaller root of \(2 X^2-10X+11\), so \(D=12\) and \(s=-1\). If q is odd then
\[
 2F(p,q)=(5q-2p)^2-3q^2\equiv 6\pmod8,
\]
since both squared arguments are odd. For \(p/q<\alpha\), \(F\) is positive, so \(m=F\ge3\). In particular \(L_3=2\sqrt {12}/(3\pi)<1\), giving finiteness. The norm m=3 is realized by (p,q)=(1,1), with positive ξ, so the exact normalized upper limit is \(4/(\pi\sqrt3)\). An explicit global bound establishes exactness. If \(q\ge5\) and n is a hit, then \(n>\alpha(q-1)\), so from (1), \(\arctan t<t\), and \(\pi>3\),
\[
 d<\frac{2}{\pi(q-1)},\qquad qd<5/6,\qquad d/q<1/30.
\]
With \(\sqrt{12}<7/2\) this gives \(m<(7/2+1/15)(5/6)=107/36<3\) by (2), impossible. If \(q=3\), the only candidate n in \((2\alpha,3\alpha)\) is 4, since \(3/2<\alpha<5/3\). Its distance is \(d=(7-3\sqrt3)/2>7/8\). Then \(\kappa d>21/32>1/4>\arctan(1/4)\); it is not a hit. If \(q=1\) the only candidate is n=1, and its tangent angle \(\pi/(2\alpha)\) is between \(\pi/4\) and \(\pi/2\), so it is a hit. This distinguishes success at the actual transcendental spacing from any argument relying only on irrationality of the spacing.

## 3. Actual π/2: a complete finite search with certificates

For the rest set \(\alpha=\pi/2,\lambda=1,\kappa=1\). Given a hit \(n\ge2\), from (1) and \(\alpha>3/2\) we have \(q<(n+1/n)/\alpha<n\), and therefore \(qd<q/n<1\). The case n=1 has q=1 and has the same bound directly from \(\pi<4\). Write \(n=k p, q=k q_0\) with \(p/q_0\) reduced. Then \(k,q_0\) are odd, and \(q_0(\alpha q_0-p)=qd/k^2<1\). For fixed reduced \(p/q_0<\alpha\), the admissible odd multiples k form an initial segment of \(1,3,5,\ldots\): condition \(k(\alpha q_0-p)<\arctan(1/(kp))\) decreases strictly in feasibility as k increases. Intersect with \(k p\le X\). This accounts for all nonprimitive hits; using only convergents with no multiples would not be complete.

### Short proof of the classical endpoint candidate test

We include a direct argument, crediting Fatou–Worley for the classification. If a reduced \(a/b\) satisfies \(b^2|\alpha-a/b|<1\), choose the last j with \(q_j\le b<q_{j+1}\), where \(p_j/q_j\) are standard regular continued fraction convergents, with \(p_{-1}=1,q_{-1}=0\). Let \(A=a_{j+1}\), \(\tau=[a_{j+1};a_{j+2},\ldots]\in(A,A+1)\), and \(r=q_{j-1}/q_j\in[0,1]\). The unimodular adjacent columns give \((a,b)=u(p_j,q_j)+v(p_{j-1},q_{j-1})\) for integers u,v. Put \(Q=b/q_j=u+vr\). Then \(1\le Q<A+r<\tau+r\), and the determinant identity gives
\[
 b^2|\alpha-a/b|
   = Q\left|\frac{Q}{\tau+r}-v\right|.
\]
Since \(Q/(\tau+r)\in(0,1)\), v≤−1 or v≥2 makes the right side >1. If v=0, reducedness and b>0 force u=1, a convergent. If v=1, then \(0\le u<A\), and \(u=0\) is allowed only when \(r=1\), already the preceding convergent (this covers an initial equal denominator). For \(u=t\in[1,A-1]\), the coefficient is
\[
 \frac{(t+r)(\tau-t)}{\tau+r}.
\]
If \(2\le t\le A-2\), both positive summands of the denominator, \(t+r,\tau-t\), are at least 2 and the second is strictly greater than 2. The displayed product divided by their sum is strictly bigger than 1. Thus only the first and last interior intermediate, \(t=1\) or \(A-1\), need testing, besides the convergents. For \(A=1\) neither is interior; for \(A=2\) they coincide. This handles arbitrarily large partial quotients without enumerating all interior t.

### Reproduction and result

For \(X=10^{1000}\), every original hit has \(q\le(X+1)/\alpha\); thus the same bound applies to every reduced \(q_0\). Two separately evaluated classical exact identities give rational intervals for π:
\[
 \pi=16\arctan(1/5)-4\arctan(1/239)
    =8\arctan(1/2)-4\arctan(1/7).
\]
The angle identities follow from multiplying the Gaussian integer pairs \((5+i)^4(239-i)\) and \((2+i)^2(7-i)\), respectively: each has equal positive real and imaginary parts, and both original sums of arguments lie in \((0,\pi/2)\). These integer equalities are checked in Lean. The alternating power series for arctangent at \(1/y\), \(y\ge2\), gives the enclosure when the first omitted term is bounded. The replay rounds each term outwards in integer units of \(1/10^{2080}\), includes that remainder, and keeps separate intervals from the two identities.

Iterate the continued fraction on the two rational endpoints of each interval. At every step the floors must agree, and the reciprocal of the fractional part reverses the endpoints. Stop after the first convergent denominator exceeding the certified upper bound for \(q_0\), also testing the first and last intermediates in its block if their denominator lies within the bound. Agreement ensures none of relative sign, CF digit, or threshold comparisons needed in the computation is ambiguous. For each odd reduced denominator with positive distance, evaluate the exact pole test and use the odd-multiple initial segment. A quick sufficient comparison uses \(1/n-1/(3n^3)\) as a strict lower bound for arctangent, and \(1/n\) as a strict upper bound; if inconclusive use the full alternating interval again. At n=1 use \(\arctan(1)=\pi/4\). The two π enclosures give identical full groups, each binary-search boundary is checked, and a separate literal integer loop counts all n≤100,000 without continued fractions. A rational direct enumeration verifies the reduced candidate coverage on additional independent test inputs.

Both routes certified 1,941 CF digits (including the crossing digit), 3,866 candidate fractions, 588 primitive hits and **736** total. Examples of exact counts are:

| X | \(10^5\) | \(10^{10}\) | \(10^{25}\) | \(10^{50}\) | \(10^{100}\) | \(10^{250}\) | \(10^{500}\) | \(10^{1000}\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 1 | 6 | 16 | 32 | 63 | 181 | 373 | 736 |

The verified first terms agree with A249836. The largest verified odd multiplier is 23. The replay can emit the full ordered witness list with its integrity digest. The mathematics in Sections 1–3 is a paper argument; Lean checks only the finite algebraic backbone, not any analytic or official statement. The exact census is reproducible without approximate trigonometry, but cannot show that hits continue infinitely far.
