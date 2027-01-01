# Strong Sidon sets in mixed exponent-nine groups

**Green 31 abelian variant / V14. Constructive paper result for an infinite family within the high-rank remainder, not a proof for arbitrary finite abelian groups.**

## The result

For integers \(r,\ell\ge1\), put \(q=3^r\) and
\[
G_{r,\ell}=(\mathbb Z/9\mathbb Z)^r
          \times(\mathbb Z/3\mathbb Z)^{2r(\ell-1)} .
\]
There is a **strong** Sidon set (even the double sums are distinct) of size
\[
\frac{q-1}2\,q^{\ell-1}+q^{k},\qquad
k=\begin{cases}
2\ell/3,&3\mid\ell,\\
\lfloor\ell/2\rfloor,&3\nmid\ell.
\end{cases}
\]
Here \(\sqrt{|G_{r,\ell}|}=q^\ell\). In particular the constant is at least \(1/3\), uniformly in the two parameters. For \(\ell=1,2,3\) the density relative to the square root is exactly \((q+1)/(2q)\). These bounds refer to constructed sets, not claimed maxima.

## 1. A polynomial group model, without constructing a ring

Let \(F=\mathbb F_{q^\ell}\), \(K=\mathbb F_q\subset F\), and let \(P:F\to K\) be a \(K\)-linear projection, the identity on \(K\). View its values as lying in \(F\); put \(\pi=1-P\). On \(F\times F\) set
\[
(x,z)\oplus(y,w)=(x+y,\ z+w+P(xy(x+y))).
\]
Associativity follows from the integral polynomial identity
\[
xy(x+y)+(x+y)t(x+y+t)=yt(y+t)+x(y+t)(x+y+t).
\]
The operation is commutative, the identity is \((0,0)\), and inverse is \(({-x},{-z})\). In characteristic three,
\[
3(x,z)=(0,-P(x^3)),\qquad 9(x,z)=0.
\]
Cubing is a bijection of \(F\), so the image of multiplication by three is precisely \(\{0\}\times K\), of order \(3^r\). The fundamental theorem of finite abelian groups now gives group type \(G_{r,\ell}\).

This is constructive in ordinary cyclic coordinates. Take an \(\mathbb F_3\)-basis of \(K\) in the first coordinate, giving \(r\) generators of order nine whose triples span the vertical \(K\). Extend the first-coordinate basis by a basis of \(\ker(P\circ(x\mapsto x^3))\), giving \(r(\ell-1)\) order-three generators. Finally add a vertical basis of \(\ker P\). With these generators, any relation first has all order-nine coefficients divisible by three and the other first-coordinate coefficients zero, by its first coordinate. The two independent vertical bases then force the remaining coefficients zero modulo their orders.

## 2. Recover the unordered pair from two complementary projections

Choose \(T\subset K^\times\) containing one representative from each pair \(\{a,-a\}\). Let \(V\subset\ker P\) be a \(K\)-linear subspace with
\[
  vw\notin K\qquad(v,w\in V\setminus\{0\}).
\]
Use the domain \(A=P^{-1}(T)\cup V\) and the points \((x,\pi(x^2))\) for \(x\in A\).

Suppose two such pair sums agree. Write their common first coordinate \(u=a+b=c+d\), products \(v=ab\), \(v'=cd\), and \(\delta=v-v'\). Since \(a^2+b^2=u^2-2v\), the second-coordinate equality splits into
\[
  \pi(\delta)=0,\qquad P(u\delta)=0.
\]
The first says \(\delta\in K\). If \(P(u)\ne0\), then \(P(u\delta)=P(u)\delta\) forces \(\delta=0\). If \(P(u)=0\), all four elements lie in \(V\): a zero sum of two markers from \(T\cup\{0\}\) can only use two zero markers. In this case
\[
\delta=(a-c)(b-c)\in K
\]
and the defining property of \(V\) forces \(\delta=0\) as well. The common sum and product recover the unordered pair as the roots of \(X^2-uX+v\). This also handles doubled elements. The cardinality is \(\frac{q-1}2q^{\ell-1}+|V|\).

It remains to find \(V\), after which choose any \(K\)-linear projection with kernel containing \(V\). Both constructions below give \(V\cap K=0\), making that choice possible.

## 3. Two explicit zero-fibre subspaces

**All degrees: \(k=\lfloor\ell/2\rfloor\).** The degree-one case uses \(V=0\). For \(\ell\ge2\), take a generator \(\alpha\) of \(F/K\) whose monic minimal polynomial has a nonzero coefficient of \(X\). Such a generator exists: take the inverse of an element of nonzero trace generating \(F/K\). The latter exists because the union of proper subfields has cardinality at most \(\sum_{j=1}^{\lfloor\ell/2\rfloor}q^j<(q-1)q^{\ell-1}\), the number of nonzero-trace elements. The coefficient condition follows by expressing the linear coefficient as, up to sign, the norm of \(\alpha\) times the trace of \(\alpha^{-1}\).

Set \(V=\operatorname{span}_K\{\alpha,\ldots,\alpha^k\}\). If two nonzero elements multiply into \(K\), there are two nonzero degree-at-most-\(k\) polynomials \(f,g\) with zero constant terms and a \(c\in K\) for which \(f(\alpha)g(\alpha)=c\). The polynomial \(fg-c\) has degree at most \(\ell\) and zero \(X\)-coefficient. Divisibility by the minimal polynomial of \(\alpha\) therefore forces it to be the zero polynomial, impossible because \(fg\) is a nonconstant polynomial divisible by \(X^2\).

**Degrees divisible by three: \(k=2\ell/3\).** Set \(K'=\mathbb F_{q^{\ell/3}}\), \(Q=|K'|\). Choose \(b\in K'\) with absolute trace to \(\mathbb F_3\) nonzero and \(b^2+1\) a nonsquare. Such \(b\) exists: the quadratic character sum \(\sum_b\chi(b^2+1)=-1\) follows by counting the \(Q-1\) solutions of \((t-b)(t+b)=1\). There are at least \((Q-1)/2>Q/3\) nonsquare values when \(Q>3\), while only \(Q/3\) elements are trace-zero. For \(Q=3\), take \(b=1\). Since the image of \(x\mapsto x^3-x\) equals the absolute-trace kernel, \(X^3-X-b\) is irreducible over \(K'\). Take a root \(\alpha\in F\) and put \(V=K'\alpha+K'\alpha^2\).

To check the product property, multiply \(\alpha(u+v\alpha)\) and \(\alpha(u'+v'\alpha)\), with both factors nonzero. Write \(A=uu'\), \(B=uv'+vu'\), \(C=vv'\). The expansion in the \(1,\alpha,\alpha^2\) basis is
\[
 bB+(B+bC)\alpha+(A+C)\alpha^2 .
\]
If it belongs to \(K'\), then \(A+C=B+bC=0\). The case \(C=0\) also gives \(A=B=0\), impossible over the polynomial ring. Otherwise \((u+vX)(u'+v'X)\) is \(C(X^2-bX-1)\), contradicting nonsquareness of discriminant \(b^2+1\). This proves the stronger statement that the product is not even in \(K'\).

## 4. Scope relative to Green 31 and related families

For \(\ell=2,r\ge9\), the group has \(2r\) cyclic factors of order 3 and \(r\) of order 9. The ratio appearing in the official low-rank digit reduction is \((81/20)^r>2500\). The index of its largest elementary abelian subgroup is \(3^r>10000\) and \(|G|>80^6\). Thus this infinite family genuinely lies outside the already handled cases of [Green31 abelian R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green31.green_31.variants.abelian.R2.lean) and its [bounded-index elementary subgroup reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green31.green_31.variants.abelian.R2.H2.R1.lean). One can also locate the family in the prime-power open leaf of the independent [field-geometric-progression reduction R2.H2.R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green31.green_31.variants.abelian.R2.H2.R2.lean). For \(\ell=2\) and \(r\ge13\), an eligible field embedding would have order \(3^j\) with \(j\ge2r-4\) in order to attain \(9^r/100\) points. If the associated quotient of a subgroup has \(a\) order-nine factors and \(b\) order-three factors, then \(a\le r\) (apply multiplication by three) and \(2a+b\le4r-j\) (the embedded field is in the kernel). Its mixed-radix capacity is therefore
\[
5^a2^b\le 2^{4r-j}(5/4)^a\le 16\cdot5^r<9^r/100 .
\]
The last inequality holds from \(r=13\) on. The elementary field-square alternative fails by the same elementary subgroup index bound as above. Thus there are genuinely uncovered instances of both independent official reductions, not just instances with a different construction. The converse is not claimed; the whole high-rank leaf remains open.

The inclusion of a subgroup, or an arbitrary one-representative lift from a quotient, preserves the Sidon property. Thus any containing group with this subgroup index, or any group with this quotient kernel size, at most 1111 inherits Green's 0.01 square-root bound (and more when using the exact constant). In particular all \((\mathbb Z/9)^r\times(\mathbb Z/3)^s\) with \(1\le r\le4\) and arbitrary \(s\) satisfy the bound: take the largest multiple of \(2r\) not exceeding \(s\) and use a subgroup of that elementary rank. For \(r\le3\) the leftover at most five factors cost at most \(3^{5/2}\); for \(r=4\) the leftover at most seven cost at most \(3^{7/2}\), versus the available constant \(40/81\).

For comparison, the classical characteristic-two Teichmüller construction gives strong Sidon sets of size \(2^r\) in \((\mathbb Z/4)^r\). In elementary coordinates use the law \((x,z)+(y,w)=(x+y,z+w+xy)\) on \(\mathbb F_{2^r}^2\). Doubling has image the full second factor, so the group has type \((\mathbb Z/4)^r\). The set \(\{(x,0)\}\) directly recovers the sum and product of any pair. This classical construction is included only as a distinct already-known case, not an originality claim.

## 5. Prior work and verification boundary

- [Ben Green's Problem 31](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) and the [official formal abelian statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/GreensOpenProblems/%C2%AB31%C2%BB/). Our strong property implies the weaker Babai–Sós property used in the official variant.
- A. Forey, J. Fresán and E. Kowalski, [*Sidon Sets in Algebraic Geometry*](https://javier.fresan.perso.math.cnrs.fr/sidon.pdf), §3 recovers the classical length-two Witt-vector example in characteristic two; §4 treats different high-density families. We use elementary polynomial carry/projection and the explicit cubic zero-fibre here. No exhaustive publication priority claim is made.
- At the preflight main revision 4eeb2d77dc13fc6400846622a1abad8187f86b97 the exact R2.H2 proof path was absent, and an accepted R2.H2.R1 reduction already excluded its bounded-index elementary cases. No official proof or stock-checker claim is made. Both supplied test programs are finite cross-checks of explicit instances, not a substitute for the proof.

Live official recheck at 59908baf2b3fa9efb208abb6c3be8bcb6e307cb2: both exact proof paths R2.H2 and R2.H2.R2.H1 remained absent; no exact open PR was found in the title/body search.

