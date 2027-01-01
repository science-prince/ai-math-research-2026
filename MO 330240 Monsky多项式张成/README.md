# MO 330240 · Monsky Example 2: cubic trace and rational-pole obstruction

**Status: unfinished research stage only** · 2026-12-31 · Wider / dot+GPT6.2Sol(max).

This is not a solution to the original span problem, the \(d\equiv42\pmod{64}\) pivot leaf, or any other official leaf. No Lean or stock verification, official PR, or new finite pivot range is claimed. The proofs below concern an exact formal-series reformulation and complete exclusion of rational annihilators in stated classes. The Python replays audit identities, not the open universal assertion.

## Source and prior work

- [Monsky's Example 2 as posed on MathOverflow](https://mathoverflow.net/questions/330240), and the [official original](https://lefttosolve.com/p/mo-330240).
- Official main checked at [f31dbf5b](https://github.com/lefttosolve2/open-math-agents/tree/f31dbf5bd5f1304fce17d11d6976e5cbb03755f6). The original statement blob is a1b1c9cc7a3fda91e521d409d24d354e74454805. The original and exact experiment leaf proof files were absent. The selected experiment is the algebraic core under `mo-330240.R2.H1.R1.H1.R1.H3`; its [parent source](https://github.com/lefttosolve2/open-math-agents/blob/f31dbf5bd5f1304fce17d11d6976e5cbb03755f6/reductions/mo-330240.R2.H1.R1.H1.R1.lean) has blob 5e72402ccb382d71b769598a908bf71652ca389c, and credits the cancelled third-order recurrence and earlier finite residue certificates. The exact leaf website did not load; the original live page showed open.
- The [prior R2 coefficient and pivot reduction](https://github.com/lefttosolve2/open-math-agents/blob/f31dbf5bd5f1304fce17d11d6976e5cbb03755f6/reductions/mo-330240.R2.lean) (blob 6fc16d7d57bf5a05d9d9cbd1499ac1b55b71e26c, @rongou and its cited team) gives the binomial coefficient and leading pivots for 52 classes modulo 64. The official R1 reductions already use even/odd and fourth-power transports. The work below is a different dual trace route; it does not count those earlier results as new.

## 1. Dual series and formal cubic trace

Let \(V=\operatorname{span}_{\mathbb F_2}\{A_n:n\ge0\}\), where \(A_0=A_1=0,\ A_2=1,\ A_3=t\) and \(A_{n+4}=t^4A_n+t^2A_{n+1}+tA_{n+2}\). The dual of the polynomial space consists of arbitrary coefficient sequences \(b=(b_d)_{d\ge0}\), represented by \(b(z)=\sum b_dz^d\), with \(b(t^d)=b_d\). Define
\[
 (T_2b)(z)=\sum_{n\ge0} b(A_{n+2})z^n.
\]
Then \(V=\mathbb F_2[t]\) iff \(\ker T_2=0\), by a linear functional on the quotient if \(V\) is proper. Similarly a degree-\(d\) monic pivot exists iff no annihilator has least nonzero exponent \(d\): if no pivot exists then \(t^d\notin V+\mathbb F_2[t]_{<d}\), and a functional on that quotient detects it. Conversely such a functional evaluates to 1 on every degree-\(d\) monic polynomial. A nonzero finite-support annihilator is impossible: for a largest supporting degree \(d\), \(A_{2d+2}\) has coefficient 1 in degree \(d\) and none below it (the credited R2 formula, with \(k=n-d\), says \(0\le k\le d\) and \((d-k)\mathbin{\&}(3k+2)=0\)).

Put \(x=tz\). Directly from the initial data,
\[
 \sum_{n\ge0} A_{n+2}(t)z^n
 ={1+tz\over1+tz^2+t^2z^3+t^4z^4}
 ={1\over (1+x)^3+xz}.
\]
Indeed the first denominator is \((1+x)[(1+x)^3+xz]\). Its three *reciprocal* roots \(r\) satisfy \(r^3+(1+z)r^2+r+1=0\). Put \(u=r+1\). The equation \(u^3+zu^2+z=0\) is Eisenstein and separable over \(\mathbb F_2((z))\), so the resulting extension is \(\mathbb F_2((u))\), with
\[
 z={u^3\over(1+u)^2},\qquad w=zr={u^3\over1+u}.
\]
Partial fractions in \(x\) assign each \(r\) weight \(r^2/(r^2+1)=(1+u)^2/u^2=u/z\). Therefore for every formal power series \(b\),
\[
 \boxed{z\,T_2b=\operatorname{Tr}_{u/z}\!\bigl(u\,b(w)\bigr).}
\]
The series substitutions and trace converge by positive valuations. Also \(dz=dw=(z/u)du\), equivalently \(T_2b\,dz=\operatorname{Tr}(b(w)\,du)\).

Write \(v=1/u,\ s=1/z,\ y=1/w\). Then \(s=v^3+v,\ y=v^3+v^2\), and \((s+y)^3=sy\); the involution \(v\mapsto v+1\) interchanges \(s,y\). Let \(B(y)=b(1/y)\) and \(D(y)=B(y)/y\). For every \(b\) there are unique Laurent series \(q_i(s)\) in \(1/s\) such that
\[
 D(y)=q_0(s)+yq_1(s)+y^2q_2(s).
\]
The monic minimal polynomial is \(F_s(Y)=(Y+s)^3+sY\), and at each of its roots \(F_s'(y)=s^2/(s+y)\). Lagrange interpolation shows \(\operatorname{Tr}(D(y)/F_s'(y))=q_2(s)\). Since \(1/v=(s+y)/y\), the boxed trace gives \(T_2b=s^3q_2(s)\). In particular the entire formal problem is the exact affine-intersection question
\[
 b\in\ker T_2\ \Longleftrightarrow\
 y^{-1}b(1/y)\in \mathbb F_2((1/s))+y\mathbb F_2((1/s)).
\]

## 2. Low-bit operator identities

For \(c=0,1,2\) define \(T_c\) by sending input index \(d\) to output indices \(d+k\) for \(0\le k\le d\) with \((d-k)\mathbin{\&}(3k+c)=0\). Its weighted bivariate matrix series is \((1+x)^{2-c}/[(1+x)^3+xz]\), marking input degree by \(x=tz\). To see it, sum first on \(e=d-k\), using \(\sum_{e\ge0}\binom{e+3k+c}{3k+c}x^e=(1+x)^{-3k-c-1}\) mod 2. In particular \(T_0b=\operatorname{Tr}(b(w))\): the partial fraction numerator for the unweighted sum is \(1+x^2\). The diagonal of \(T_0\) is 1. Write \(E,O\) for even and odd coefficient sections, and \(Sb=(b-b(0))/z\). The exact relations are
\[
\begin{split}
 E T_cb&= T_{\lfloor c/2\rfloor}(Eb)+zT_{\lfloor(c+3)/2\rfloor}(Ob),\\
 O T_cb&=
 \begin{cases}T_{c/2}(Ob)& c\text{ even},\\
 zT_{(c+3)/2}(S Eb)& c\text{ odd};
 \end{cases}\\
 T_1b&=T_2b+zT_2(Sb),\quad T_0b=T_2b+z^2T_2(S^2b),\\
 T_0(zb)+zT_0b&=z^2T_2b.
\end{split}
\]
For the sections put \(d=2e+a,k=2h+b'\). An even output has \(a=b'\), no borrow, and its lower bit contribution \(2a\) shifts the section by \(a\). For an odd output there are two cases: \(a=1,b'=0\) means \(d-k\) is odd and \(c\) must be even; \(a=0,b'=1\) means \(d-k=2(e-h-1)+1\), so \(c\) must be odd and input \(e\) shifts down by one. The two \(S\) relations are the numerators with \(1+x\) and \(1+x^2\). The last equality follows by tracing \((w+z)b(w)=zu\,b(w)\).

These show \(\ker T_1=0\) iff \(\ker T_2=0\): for \(T_1b=0\), if \(T_2\) is injective the odd equation forces \(S Eb=0\); the even equation at 0 gives \(Eb=0\), then \(Ob=0\). For \(T_2b=0\), if \(T_1\) is injective, the odd equation gives \(Ob=0\) and the even gives \(Eb=0\). More explicitly, with four sections \(a_i\) of an annihilator, necessarily \(a_0=zh_0,\ a_1=zh_1\); the following four conditions, together with these two divisibilities, are equivalent to the kernel equation:
\[
 T_2h_1=0,\quad T_2a_3=T_0h_1,\quad T_2h_0=T_1h_1,\quad
 T_2a_2+T_1a_3=T_0h_0+zT_1h_1.
\]
This section system does not yet prove injectivity or the alternating-bits pivot leaf.

## 3. Exact rational criterion via a weighted graph

Over \(\overline{\mathbb F}_2\) put an edge between nonzero \(s,y\) when \((s+y)^3=sy\). All graphs in this note are undirected and have no loops. Each nonzero vertex has three distinct neighbors over the closure: with \(h=s+y\), \(hF_s'(y)=s^2\ne0\), and \(y\ne0,s\). The oriented edge parameter is \(v=y/(s+y)\), and it satisfies \(s=f(v),\ y=f(v+1)\) for \(f(v)=v^3+v\).

Suppose \(b\) is rational and regular at 0. Over any nonzero finite \(s\), the rational trace \(R(s)=\operatorname{Tr}_{\overline{\mathbb F}_2(v)/\overline{\mathbb F}_2(s)}[B(y)/v]\) agrees with the local trace used above: the pole at infinity is unique and totally ramified, by the Eisenstein equation. The local branches at a nonzero finite \(s\) are all unramified, since \(ds/dv=(v+1)^2,\ dy/dv=v^2\) and \(v\notin\{0,1\}\). If a pole at \(y\ne0,\infty\) has maximal order \(j\) among such poles, with coefficient \(c_y\), put \(d_y=c_y/y^{2j+1}\), and put \(d_y=0\) for every other vertex. Under each unramified branch the leading coefficient in \(R\) at order \(j\) is
\[
 v^{-1}\bigl((v+1)/v\bigr)^{2j}c_y=s^{2j}(s+y)d_y.
\]
Thus trace zero implies \(\sum_{y\sim s}(s+y)d_y=0\) for every nonzero \(s\), independent of \(j\). This is exactly affine collinearity of the three pairs \((y,d_y)\), by Lagrange interpolation and the displayed derivative of \(F_s\). If \(b\) is polynomial, the finite-support argument already excludes it.

Conversely, take any nonzero finitely supported \(d\) over \(\overline{\mathbb F}_2\) satisfying these weighted equations. Use the rational function \(B(Y)=\sum_y y^3d_y/(Y+y)\); its poles are simple and \(B(\infty)=0\). The same calculation with \(j=1\) makes \(R\) regular at every nonzero finite \(s\). Above \(s=0\), the only possible nonintegral summand is at \(v=0\), a simple branch of \(s\) on which \(1/v\) has a simple pole. At \(v=1\) the summand is integral, and the local trace of an integral element is integral. Thus \(R\) has at most a simple pole at zero. At infinity, \(B(y)/v\) vanishes to order at least 4 in \(u=1/v\); the local ramification index 3 implies \(R=O(s^{-2})\). A rational function with only a potential simple pole at zero and this decay at infinity is zero. Consequently \(b(z)=B(1/z)\) is a nonzero rational annihilator. By descending with traces against a dual basis of its finite constant field, at least one nonzero rational annihilator over \(\mathbb F_2\) is obtained (sums of constant conjugates preserve simple poles).

Therefore a nonzero rational annihilator exists **iff** this one graph matrix has a nonzero finitely supported kernel. The equivalent rational question already reduces to simple poles.

## 4. Unbounded odd degrees and finite extensions of the obstruction

Two distinct vertices \(a,b\) have at most one common neighbor over the closure. Otherwise their monic neighbor cubics would both be divisible by
\[
 (F_a+F_b)/(a+b)=Q(X)=X^2+(a+b+1)X+a^2+ab+b^2.
\]
Comparing leading and quadratic coefficients forces \(F_a=Q(X)(X+b+1)\), whose linear coefficient is \(a^2+a+1\), not \(a^2+a\). As a result, two support vertices in a finite subfield cannot share a neighbor *outside* that field: the minimal polynomial of such a neighbor over the field would have degree at least two. An external neighbor would receive exactly one nonzero weighted term, impossible. Thus for support contained in \(\mathbb F_q\), all support vertices have full internal degree three, and any vertex with exactly one remaining potential support neighbor permits deletion of that candidate. This deletion criterion is exact as a sufficient exclusion for any pole order.

Now let \(q=2^m\). The internal degrees are 0, 1 or 3, as dictated by the roots of \(v^3+v=x\). Given one root \(v\notin\{0,1\}\), the other roots satisfy \(U^2+vU+v^2+1=0\), so the degree is 3 iff
\[
 \operatorname{Tr}_{\mathbb F_q/\mathbb F_2}(1/v)=m\bmod2.
\]
This follows from the quadratic splitting test \(\operatorname{Tr}(1+1/v^2)=0\). For a full vertex \(x\), the sum of \(1/(v+1)\) over the three roots is \(f_x'(1)/f_x(1)=0\), where \(f_x(V)=V^3+V+x\). If \(m\) is odd, it follows that exactly 0 or 2 of its neighbors \(f(v+1)\) are full vertices. Hence the internal connected components are isolated vertices, isolated edges, three-leaf stars, and cycles with exactly one pendant leaf at each vertex. Every full vertex has a degree-one neighbor and cannot be in the support.

**Theorem:** for every odd \(m\), no nonzero rational \(b\) regular at 0 whose finite nonzero poles all lie in \(\mathbb F_{2^m}\) is annihilated by \(T_2\). Multiplicities are unrestricted. The exact graph script also gives this result for each \(m=2,4,6,8,10,12,14\), by deletion; it does not prove the statement for unbounded even \(m\).

A useful extension does not require all pole degrees to divide one of those tested \(m\). The prime-to-6 part of the absolute field degree is constant across each edge: for endpoints of degrees \(e,e'\), both \(\mathrm{lcm}(e,e')/e\) and \(\mathrm{lcm}(e,e')/e'\) are in \(\{1,2,3\}\), by the two neighbor cubics. The equations therefore split independently by prime-to-6 part. For example, arbitrary mixed individual absolute degrees at most 7 are excluded: the part-1 sector lies in \(\mathbb F_{2^{12}}\) and the parts 5 and 7 lie in their respective odd fields.

## Replays and remaining question

`TraceAudit.py` uses the literal original recurrence and independently compares 321 exact columns through output degree 640 to Newton trace and the credited Lucas formula. It checks 40 section/commutator vectors. `GraphAudit.py` checks the defining irreducibles, parameterized adjacency and the safe degree-one deletion on every field \(2\le m\le15\); for \(m\le8\) it enumerates all ordered vertex pairs independently of the parameterization. `Audit.log` contains exact output. The odd-field theorem is proved above and does not extrapolate from those checks.

The remaining issue is ordinary infinite formal series, and even for rational series the weighted graph may conceivably have finite supports over other even-degree fields. A small exact finite sweep of known pivot bands would not answer either question.

Separate continuation: [Band42.md](Band42.md) proves monic pivots for three infinite classes modulo 4096 inside the previously unaddressed exact \(d\equiv42\pmod{64}\) leaf. This uses new certificates with the earlier credited method and includes six local Init-only Lean acceptance proofs for the finite mask arithmetic. The all-degree transfer is paper, not Lean/stock.

[FormalGap.md](FormalGap.md) gives a separate completed-field intersection proof, the exact radix-4 obstruction to bounded band widths on the limiting cylinder, and an untwisted finite-set version of the rational graph criterion. These are paper constraints, not a solution.

[PoleSupport.md](PoleSupport.md) excludes arbitrary-degree rational annihilators with at most six distinct highest-order finite nonzero poles, by classifying the pair/triple incidence graphs and proving lifted cubic constraints. The exact replay is an independent finite audit, not a Lean result. Larger rational supports and the formal-series problem stay open.

[PoleSeven.md](PoleSeven.md) strengthens the lower bound to **eight** highest-order finite nonzero poles. Two independent finite incidence/enumeration and linear algebra routes leave two conjugate linear branches, eliminated by an exact cubic-coefficient argument. This does not exclude all rational supports.

[PoleEight.md](PoleEight.md) strengthens the bound to **nine** highest-order finite nonzero poles. Exactly 96 eight-point incidence orbits, representing 2,570,400 labeled patterns, are exhausted. Independent `GF(4)` and binary rank checks reject all 417,792 alternatives. The unbounded and formal-series questions remain open.

**Current strongest rational bound:** [PoleMoments.md](PoleMoments.md) gives at least **750** distinct highest-order finite nonzero poles for any nonzero rational annihilator. The uniform normalized integer moments and reverse Frobenius transfer yield 749 consecutive zeros, independently audited by exact recurrence/Lucas witnesses. This supersedes the small incidence bounds without claiming the original span, all rational supports, or an official result.

[PoleNorm.md](PoleNorm.md) proves that a finite weighted kernel must have at least three pair checks. Taking a rational norm strictly shrinks the highest-order pole support, but the norm and the tested natural twists do not preserve the kernel for a normalized simple-pole input. This identifies an obstruction to that descent, not a solution or a stronger count.

[Support.md](Support.md) derives the exact earliest entry in every recurrence column, its 2-adic zero set and distribution, and two-sided near-square-root support-count exponents after removing trailing base-four digits equal to 2. The 384-step growth certificate is replayed in Python and JS. This is a support result, not a new pivot or a resolution of a leaf; the trace/pole and Band42 records above are unchanged.
