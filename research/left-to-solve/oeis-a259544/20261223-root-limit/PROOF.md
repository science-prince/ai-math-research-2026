# The exponential growth rate of A259544 exists

Let \(a(n)\) be the least possible maximum of \(n\) positive integers whose distinct nonempty subsets have distinct arithmetic means. **The limit**
\[
 \rho=\lim_{n\to\infty}a(n)^{1/n}
\]
**exists.** More precisely,
\[
 2\le \rho\le4,\qquad
 \rho=\inf_{k\ge1}\bigl(256\,k^4 a(k)\bigr)^{1/k}.
\]
This answers the separate root-limit question in the comments of [OEIS A259544](https://oeis.org/A259544). The numerical value of \(\rho\) is not determined. Neither of the two registered Left to Solve conjectures is solved by this result. No priority claim.

We also prove that the anchored eventual-all-maxima threshold \(T(n)\), the convention in [OEIS A259545](https://oeis.org/A259545) in which the smallest element is fixed at 1, satisfies
\[
 a(n)\ \le\ T(n)\ \le\
 \left\lfloor\frac{n^2}{4}\right\rfloor\bigl(a(n-1)-1\bigr)+2
 \quad (n\ge2).
\]
Consequently \(T(n)^{1/n}\to\rho\). The quadratic coefficient is sharp for a universal guarantee for an arbitrary fixed old support, not asserted sharp for \(T(n)\).

## 1. Normalization, existence and elementary bounds

Write “good” for the distinct-means condition, including overlapping subsets. Translation preserves it because it adds the same number to every mean. Thus the minimum is attained by a set with least element 1. Equivalently, \(a(n)-1\) is the least span of a good \(n\)-set with minimum 0. Deleting the largest element preserves goodness, giving \(a(n+1)\ge a(n)+1\).

For completeness every \(n\) has a good set within \([1,4^n]\). For any pair \(U,V\) of distinct nonempty subsets of the \(n\) labels, the equality of means of the selected coordinates is a homogeneous linear equation with some nonzero coefficient: choose a label lying in exactly one of \(U,V\). Among vectors with each coordinate in \([1,4^n]\) it excludes at most a \(4^{-n}\) fraction, fixing all but that coordinate. There are fewer than \(4^n\) pairs, and singleton means in any remaining vector enforce distinct coordinates. In the other direction, the \(\binom{n}{\lfloor n/2\rfloor}\) subsets of size \(\lfloor n/2\rfloor\) (for \(n\ge2\)) have distinct integer sums, each between 1 and \(n a(n)\). The middle binomial coefficient is at least \(2^n/(n+1)\). It follows that
\[
 \frac{2^n}{n(n+1)}\le a(n)\le 4^n\quad(n\ge2).
\]
This lower-bound method is Robert Israel's in the OEIS comments; only the crude exponential root consequences are used below.

## 2. Radix-separated block composition

Let \(P,Q\) be good sets of sizes \(n,m\ge1\) with minimum 0 and spans \(A,B\), respectively. Set
\[
 N=n+m,\qquad L=NnA+1,\qquad H=NmB+1.
\]
Use as the new \(N\)-set the disjoint union
\[
 P\ \cup\ \{L(H+y):y\in Q\}.
\]
Every point of the second block is at least \(L>A\), both maps within a block are one-to-one, and the minimum is still 0.

For a subset \(U\) of this set, write \(u_1,u_2\) for its two block counts and \(X_U,Y_U\) for the original (unscaled) block sums. Then
\[
 |U|=u_1+u_2,\qquad \sum U=X_U+L(Y_U+Hu_2).
\]
Suppose two nonempty subsets \(U,V\) have equal means. Put \(p=|V|\), \(q=|U|\). Cross-multiplying and reducing modulo \(L\) gives \(pX_U=qX_V\), since both are nonnegative and at most \(NnA=L-1\). Cancel these equal terms, divide by \(L\), and reduce modulo \(H\). Likewise \(pY_U=qY_V\), and then \(p u_2=q v_2\). Since \(p(u_1+u_2)=q(v_1+v_2)\), also \(p u_1=q v_1\).

For either block, the two counts are both zero or both positive. In the former case both selected subfamilies in that block are empty. In the latter case, the two relations for that block's count and sum imply equality of the original local means, by cross-multiplying and cancelling the positive factor \(q\). Goodness of the original block forces the chosen subfamily to agree. Thus \(U=V\), including when \(U,V\) lie wholly in a single block. This is why the separate count “digit” \(H\) is needed.

Translating the union by 1, its maximum is exactly \(1+L(H+B)\). Since \(Nn,Nm\ge1\),
\[
 \begin{split}
 L &\le Nn(A+1),\\
 H+B+1 &\le (Nm+1)(B+1),\\
 1+L(H+B)&\le L(H+B+1)
 \le N^4(A+1)(B+1).
 \end{split}
\]
In the final bound \(Nn\le N^2\) and \(Nm+1\le N^2\), the latter because \(m+1\le N\). Taking optimizing \(P,Q\) gives the concrete almost-submultiplicative inequality
\[
 \boxed{\,a(n+m)\le(n+m)^4 a(n)a(m)\,}.
\]
The exact natural-number arithmetic, span bound, and abstract uniqueness statement for the two-block construction are checked in Core.lean. The connection to actual subsets is the explicit disjoint-union argument above.

## 3. Full limit and infimum formula, not just dyadic convergence

Fix a block size \(k\ge1\) and start with \(t\) blocks of size \(k\). At level \(j=1,2,\ldots,J=\lceil\log_2 t\rceil\), pair consecutive live blocks and carry any last unpaired block forward unchanged. The number of blocks at the start of level \(j\) is \(\lceil t/2^{j-1}\rceil\), by induction (nested ceiling-halvings agree with one ceiling). Each new block at level \(j\) has size at most \(2^j k\), and the number of pairs is at most \(\lceil t/2^j\rceil\le t/2^j+1\). These bounds hold for arbitrary \(t\), not just exact powers of two.

Write \(b(s)=\log a(s)\), using natural log. Apply the boxed inequality at every merge. Summing all node penalties gives
\[
 \begin{aligned}
 b(tk)
 &\le t b(k) +
  4\sum_{j=1}^{J}(t/2^j+1)\log(2^j k)\\
 &\le t\bigl(b(k)+4\log k+8\log2\bigr)
        +4J\log k+2J(J+1)\log2.
 \end{aligned}
\]
The two geometric series are \(\sum_{j\ge1}2^{-j}=1\) and
\(\sum_{j\ge1}j2^{-j}=2\). A lone block (\(t=1\)) produces no penalty.

For arbitrary \(n\) take \(t=\lceil n/k\rceil\); then \(b(n)\le b(tk)\) by monotonicity. For this fixed \(k\), \(t/n\to1/k\) and the \(J^2\) overhead divided by \(n\) tends to zero. Hence
\[
 \limsup_{n\to\infty}\frac{b(n)}n
 \le\frac{b(k)+\log(256k^4)}k\quad\text{for every }k\ge1.
\]
Take \(k\to\infty\) along a subsequence on which \(b(k)/k\) tends to its liminf, which is finite by Section 1. The extra term tends to zero, so limsup is at most liminf. Their common value is in \([\log 2,\log 4]\). Each displayed right hand side is at least that limit and the right hand sides converge to it as \(k\to\infty\); exponentiating gives the precise infimum formula. As a corollary, \(a(n)\ge \rho^n/(256n^4)\) for every \(n\).

This argument is the logarithmic-error case of the de Bruijn–Erdős nearly-subadditive method, discussed by [Füredi and Ruzsa](https://arxiv.org/abs/1810.11723). The merge proof supplies the A259544-specific hypothesis; the explicit balanced construction supplies the constant without importing a general convergence theorem. The real limit proof is on paper, not checked by Lean.

## 4. Anchored eventual maxima and sharpness for fixed old supports

Take any old good set \(P\) of \(n-1\) integers with minimum 0 and span \(M\) (\(n\ge2\)). Adjoin a specified integer \(z>\lfloor n^2/4\rfloor M\). This is larger than \(M\), so the new member is distinct. Old-only means already differ.

A subset containing \(z\) can only have the mean of an old-only subset if its sum is at most its size times \(M\). If it has at most \(n-1\) elements this implies \(z\le(n-1)M\); if it has all \(n\) elements, it contains the old maximum \(M\) too, with the same conclusion. Since \(n-1\le\lfloor n^2/4\rfloor\), this is impossible.

For two subsets containing \(z\), if their sizes coincide, the old parts either are both empty or else have the same positive size; equality of sums then entails equality of their original means and hence equality of the subsets. For different sizes put \(k=|U|,\ k+d=|V|\) with \(d\ge1\), and let \(A=U\setminus\{z\}\), \(B=V\setminus\{z\}\). Writing \(D=B\setminus A\), \(E=A\setminus B\), \(F=A\cap B\), equal means would give
\[
 d z+(k+d)\sum E+d\sum F=k\sum D .
\]
Since \(D\) is disjoint from \(A\) and \(|A|=k-1\), \(|D|\le n-k\). All the sums are nonnegative. Therefore
\[
 dz\le k|D|M\le k(n-k)M\le\lfloor n^2/4\rfloor M,
\]
again impossible. In particular, choose a good old optimizer and translate back by 1: every maximum at least \(\lfloor n^2/4\rfloor(a(n-1)-1)+2\) is attained by a good set of size \(n\) with minimum 1. Taking \(n\)-th roots gives \(T(n)^{1/n}\to\rho\) by the preceding limit. This endpoint argument is a refined sufficient condition of the kind discussed in A259545; it makes no claim about that sequence's conjectured ratio \(T(n)/a(n)\to1\).

For sharpness of the coefficient for a *specified* old set, fix \(n\ge3\), \(k=\lceil n/2\rceil\), \(g=2k-n\in\{0,1\}\). Partition the \(n-1\) old labels into \(E,F,D\) of sizes \(k-1-g,\ g,\ n-k\), respectively. Start with any fixed good set on these labels with minimum 0 assigned to \(E\cup F\); such a set exists by Section 1. Add an integer \(h\) to every coordinate of \(D\), keeping \(E\cup F\) unchanged. For every pair of distinct nonempty old subsets the cross-product difference is affine in \(h\), and its value at \(h=0\) is nonzero. Thus the new old support is good except at finitely many shifts. As \(h\to\infty\) on good shifts, the old span is \(M_h=h+O(1)\). Choose the integer
\[
 z_h=k\sum D-(k+1)\sum E-\sum F=k(n-k)h+O(1).
\]
The two subsets \(E\cup F\cup\{z_h\}\) and \(D\cup F\cup\{z_h\}\) have sizes \(k,k+1\) and equal means exactly. For large \(h\), \(z_h>M_h\) since \(k(n-k)=\lfloor n^2/4\rfloor\ge2\), and \(z_h/M_h\to\lfloor n^2/4\rfloor\). So no smaller constant gives a universal guarantee for adjoinability of every larger point to every specified good old support. This is not a lower bound on the optimal threshold \(T(n)\), which may choose a different old set for each prescribed maximum.
