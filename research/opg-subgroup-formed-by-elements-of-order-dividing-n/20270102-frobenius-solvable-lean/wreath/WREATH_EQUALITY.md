# Frobenius equality under untwisted permutational products

**N168 partial scope.** This is a compositional proof of Frobenius
root-count equality for mixed permutation actions, including new
radical-free examples beyond direct products. It is not a proof of
the official radical-free target in general and is not an official
submission. Wider, 2027-01-02.

For any finite group \(J\), write \(X_n(J)=\{g:g^n=1\}\) and
\(F_J(n)=|X_n(J)|\). Call the *lower property* \(F_J(n)\ge n\)
for each positive \(n\mid |J|\), and the *equality property* the
fact that \(X_n(J)\) is a subgroup when equality holds.

The general lower theorem is classical Frobenius; the original
equality conjecture was settled using the classification, see the
primary announcement of
[Iiyori–Yamaki, *On a conjecture of Frobenius* (1991)](https://doi.org/10.1090/S0273-0979-1991-16084-2).
That paper also credits the earlier minimal-simple reduction.
The orbit/cycle-product method used below is standard; see
[Kundu–Mondal, *Powers in wreath products of finite groups* (2022)](https://doi.org/10.1515/jgth-2021-0057).
We make no claim of priority for the general result or for this
compositional argument.

## 1. Mixed permutation-product theorem

Let \(K,H_1,\ldots,H_s\) be finite groups and let \(K\) act on
separate finite sets \(\Omega_i\) of sizes \(m_i\). Set
\[
      G=\Bigl(\prod_i H_i^{\Omega_i}\Bigr)\rtimes K.
\]
The action on a factor consists **only** of permuting its coordinates;
no component automorphism or twisting is allowed. The action of \(K\)
need not be faithful or transitive. Empty coordinate sets can be
discarded.

Fix \(n>0\) dividing \(|G|\). Let \(k=|K|,\ h_i=|H_i|\),
\(d=(n,k),\ r=n/d,\ u_i=(r,h_i)\), and
\(\alpha=\prod_i u_i^{m_i}\). A coordinate family \(i\) is
**partial** if \(u_i<h_i\). For \(a\in X_d(K)\), write \(c_i(a)\)
for its number of permutation cycles on \(\Omega_i\), including fixed
points, and put
\[
       \beta(a)=\prod_i(h_i/u_i)^{\,m_i-c_i(a)}.
\]

If the ingredients \(K,H_i\) have the lower property, so does \(G\).
More precisely, with \(q=F_K(d)\), the actual root count satisfies
\[
  F_G(n)\ \ge\ \alpha\sum_{a\in X_d(K)}\beta(a)
       \ \ge\ \alpha(q+b)\ \ge\ n,
\]
where \(b\) is the number of quotient roots moving a coordinate in
at least one partial family. Thus moving even one partial family
by even one quotient root is incompatible with equality, and
gives a quantitative surplus of at least \(\alpha\).

Equality \(F_G(n)=n\) holds **exactly** when all the following hold:
1. \(q=d\) and \(r=\alpha\).
2. \(F_{H_i}(n)=u_i\) for every nonempty coordinate family.
3. Every element of \(X_d(K)\) fixes **every** coordinate in the
   partial families.

As a set, in the equality case \(F_{H_i}(u_i)=u_i=(n,h_i)\) and the root
set is exactly
\[
  \Bigl(\prod_i X_{u_i}(H_i)^{\Omega_i}\Bigr)\times X_d(K).
\]
For a full family \(u_i=h_i\), the factor is all of
\(H_i^{\Omega_i}\), with the action inherited from \(K\). For a
partial family the displayed top subgroup acts trivially. Thus if
the ingredients also have the equality property, then \(G\) has it.
At exact cardinality, existence of a subgroup of order \(n\) is
equivalent to root-set subgroup-ness by Lagrange, so this is compatible
with the official project's existence-form conclusion.

## 2. Proof and exact fiber formula

Projection sends \(X_n(G)\) into \(X_d(K)\). For
\(a\in X_d(K)\), all of its permutation cycles have length
\(\ell\mid d\). The base coordinate of \((f,a)^n\) on such a
cycle is the appropriately ordered cycle product to the power
\(n/\ell\), up to conjugation as the starting point of the cycle
changes. Indeed multiply along the inverse permutation one
coordinate at a time; after a whole cycle the product repeats.
Cycling its starting factor conjugates it. Hence the number of
choices on this cycle is exactly
\[
         h_i^{\,\ell-1}F_{H_i}(n/\ell).
\]
One may choose the \( \ell-1 \) first coordinates arbitrarily
and solve uniquely for the last for each desired product. The
cycles are independent, so the number of roots in the fiber is
\[
  L(a)=\prod_i\prod_{\substack{C\ \mathrm{cycle}\\
                               \mathrm{of}\ a\ \mathrm{on}\ \Omega_i}}
           h_i^{\,|C|-1}\,F_{H_i}(n/|C|).
\]
Since \(\ell\mid d\), \(r\mid n/\ell\), so every
\(F_{H_i}(n/\ell)\ge F_{H_i}(u_i)\ge u_i\). Multiplying gives
\(L(a)\ge\prod_i h_i^{\,m_i-c_i}u_i^{\,c_i}=\alpha\beta(a)\).
The integer \(\beta(a)\) is at least 2 if that root moves any
partial coordinate.

Because \(n\mid k\prod h_i^{m_i}\), cancellation after taking
\(d=(n,k)\) gives \(r\mid\prod h_i^{m_i}\). Each prime power
\(p^e\) of \(r\) contributes at least exponent \(e\) to
\(\prod_i \gcd(r,h_i)^{m_i}\): if an active \(h_i\) already
has exponent at least \(e\), that one suffices, and otherwise
the exponents are unchanged from the divisible product.
Thus \(r\mid\alpha\) and \(\alpha\ge r\). The quotient lower
property gives \(q\ge d\), proving the chain of bounds.

At equality the chain forces \(\alpha=r,\ q=d,\ b=0\) and every
fiber \(L(a)=\alpha\). The identity fiber then forces
\(F_{H_i}(n)=u_i\) separately for each nonempty family. Since
\(u_i\mid (n,h_i)\mid h_i\), the lower property and monotonicity
give
\[
  u_i\le F_{H_i}(u_i)\le F_{H_i}((n,h_i))=F_{H_i}(n)=u_i,
  \qquad (n,h_i)\le F_{H_i}((n,h_i)).
\]
Therefore all equalities stated above hold. In a full family,
\(h_i\mid r\) implies all products in the fiber equation are
allowed. In a partial family, each quotient root fixes the
coordinates; hence one needs just the pointwise \(n\)-roots.
This gives exactly the mixed subgroup description and also proves
the converse: the three conditions make every fiber \(\alpha\),
with exactly \(d\) such fibers. The closure uses the untwisted
action essentially.

## 3. Consequences and examples

* In a faithful single-family action with \(u<h\), the bound is
  \(F_G(n)\ge\alpha(2q-1)\ge(2-1/d)n\). Indeed every nonidentity
  quotient root moves a partial coordinate. If \(d>1\), equality
  is impossible.
* If the order of the nontrivial base \(H\) and the order of \(K\)
  have the same prime support, and the permutation action is
  faithful, the only equality exponents are \(1\) and \(|G|\).
  For \(d=1\) the joint support forces \(n=1\); for \(d>1\) any
  partial case is strict. In the full case \(h\mid r\), equality
  requires \(n=d h^m\), and the shared support forces \(d=k\).
  This criterion uses only the ingredient lower bounds.
* If all active base groups are nontrivial and radical-free and
  the action is faithful on the union of their coordinate sets,
  then \(G\) is radical-free. A solvable normal subgroup meets
  the base trivially (its projections are solvable normal subgroups of the base factors) and must centralize it. An element
  centralizing the base cannot move any nontrivial coordinate
  subgroup; by faithfulness its quotient component is trivial,
  and the center of the base is trivial. In particular iterating
  the natural five-point \(A_5\) permutational wreath action gives
  an infinite radical-free tower, with equality only at the
  two endpoints. The base \(A_5\) equality case was already
  independently checked in this research topic.
* Mixed families permit nontrivial proper equality exponents.
  For \(C_2^{\{0,1\}}\times C_3^{\{0,1,2\}}\) with \(C_6\)
  acting by shifts mod 2 and mod 3, the group order is 648 and
  the equality exponents are exactly 1, 8, 81, 648. These
  follow directly by setting \(n=2^a3^b\) in the three tests:
  \(a\in\{0,3\}\) and \(b\in\{0,4\}\). At 8, the nontrivial
  quotient roots move only the \(C_2\)-family, which is full;
  at 81 they move only the full \(C_3\)-family. An independent
  Cayley-table replay checks the two proper equality cases.

The attached C++ checker uses actual multiplication and fast power
to determine element orders, independent of the cycle-product count.
It checks 10 finite examples (1,154,354 elements, 492 divisor tests,
1,206 quotient-fibers) including \(A_5\wr C_2\), \(A_5\wr C_3\), and
faithful, mixed and nonfaithful actions. Independent Python instead
iterates literal multiplication on five further small examples
(2,238 elements, 301 fibers and 6,000 scalar cases). Both finish
EXIT0. The full mixed group theorem above is a paper proof.
