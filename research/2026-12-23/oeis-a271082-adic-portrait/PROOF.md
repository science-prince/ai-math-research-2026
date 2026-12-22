# A271082: simultaneous 2-adic Newton portraits and 3-adic escaping-root residues

Original queue #71; a personal research stage, not an answer to the registered universal termination question. We consider only positive odd trajectories with a genuine finite first arrival at 1. The exact factorization for that class and the complex-root theorems are prior work; see SOURCES.md. No claim of priority over uninspected work is made.

## Theorems

Write a stopped trajectory as \(x_0,\ldots,x_k=1\), where \(k\geq1\), the \(x_i>1\) for \(i<k\) are odd, and \(3x_i+1=2^{e_{i+1}}x_{i+1}\) with \(e_{i+1}\geq1\). Let \(S_i=e_1+\cdots+e_i\), \(S_0=0\). Let \(P\) be the source polynomial, \(Q=P/(z-3)\), \(d=k-1\). Valuations are normalized by \(v_p(p)=1\), and roots of \(Q\) are counted over the relevant algebraic closure, with multiplicity. In the descending-coefficient convention \(a_i=[z^{d-i}]Q\), use the lower hull of \((i,v_p(a_i))\); its slopes are the root valuations, not their negatives.

1. **Exact 2-adic possibilities.** The multiset of \(d\) valuations of the roots of \(Q\) can be any finite multiset of rationals \(\lambda\geq1\), subject only to the denominator of each distinct \(\lambda\), in lowest terms, dividing its multiplicity. Equivalently, every strictly increasing sequence of rational slopes with integer matching vertex heights and these multiplicities occurs. On a side of slope \(a/b\) in lowest terms and length \(bm\), its descending-index residual polynomial over \(\mathbb F_2\) is of degree \(m\), monic and constant term one. For slope \(1\) it is forced to be \(1+T+\cdots+T^m\). For slopes \(>1\) every such monic constant-one polynomial occurs. All sides and their residual polynomials can be prescribed at once.
2. **Exact 3-adic possibilities, independently.** For any prescribed positive exponent prefix of length \(d\), the starting value can be prescribed modulo \(3^M\) for any \(M\geq0\), by varying only the last exponent. In particular, every \(t=v_3(x_0)\geq0\) occurs for the same prefix. For \(d\geq1\), if \(t=0\) every root of \(Q\) is a 3-adic unit; if \(t>0\) there is exactly one root of valuation \(-t\), with the other \(d-1\) roots of valuation zero. Further, fixing \(t>0\), the exceptional root \(z=3^{-t}w\) belongs to \(\mathbb Q_3\), and \(w\) can be prescribed in **any** unit class modulo \(3^M\), for every \(M\geq1\). This is a statement about the field of 3-adic numbers, not a claim that the root is an ordinary rational number in \(\mathbb Q\).
3. **For \(P\).** Append the factor root \(3\), of valuation \(0\) at 2 and \(1\) at 3. The empty \(Q\)-portrait is permitted: \(k=1\) gives a constant \(Q\), no escaping root, and still allows any \(x_0\) residue modulo \(3^M\). The degenerate source row \(x_0=1\) is simply \(z-3\) and requires no nonempty trail.

## Exact quotient and the coefficient bridge (credited)

The source polynomial satisfies
\[
  P(z)=x_0z^k+\sum_{i=0}^{k-2}2^{S_i}z^{k-1-i}
                  +2^{S_{k-1}}-2^{S_k}.
\]
Since \(2^{S_{i+1}}x_{i+1}=3\cdot2^{S_i}x_i+2^{S_i}\),
\[
  Q(z)=\sum_{i=0}^{d}a_i z^{d-i},\qquad a_i=2^{S_i}x_i.
\]
Indeed the interior coefficients telescope and \(-3a_d=2^{S_d}-2^{S_k}\) because \(x_k=1\). Thus \(v_2(a_i)=S_i\). At 3, \(a_i\equiv 2^{S_{i-1}}\bmod3\) for \(i\geq1\) by the displayed adjacent recurrence; only \(a_0=x_0\) can be 3-divisible. We use these identities, not new claims about complex roots.

## Realizing any positive prefix and arbitrary initial residue at 3

Fix \(e_1,\ldots,e_{k-1}\geq1\) freely and let \(e=e_k\). Solving the exponent recurrences backwards from \(x_k=1\) gives the required first value
\[
  3^k x_0 = 2^{S_{k-1}+e} - C,\qquad
  C=\sum_{j=0}^{k-1}3^{k-1-j}2^{S_j}.
\]
For any desired residue \(r\bmod 3^M\), the necessary and sufficient condition that this expression is an integer \(x_0\equiv r\pmod {3^M}\) is
\[
  2^e \equiv 2^{-S_{k-1}}(C+3^k r)\pmod {3^{k+M}}.
\]
Here the right side is \(1\bmod3\). To see that the congruence has an even solution, \(\langle4\rangle\) is the whole subgroup \(1\bmod3\) at every power \(3^N\): it has order \(3^{N-1}\). Indeed \(4-1=3\) and, if \(h=1+3^a c\) for \(a\geq1\) and \(3\nmid c\), binomial expansion gives \(v_3(h^3-1)=a+1\). This verifies the order by induction, using the \(3^{N-1}\) units congruent to 1. Thus the permissible \(e\) form one even congruence class modulo \(2\cdot3^{k+M-1}\); take arbitrarily large positive \(e\) in this class.

For a suffix starting at \(i\), its backward value is
\[
  x_i=\frac{2^{S_{k-1}+e-S_i}
    -\sum_{j=i}^{k-1}3^{k-1-j}2^{S_j-S_i}}{3^{k-i}}
       \qquad(0\leq i<k).
\]
Reduction of the initial congruence modulo \(3^{k-i}\) kills the terms \(j<i\); cancellation of the unit \(2^{S_i}\) proves integrality. Alternatively, the integer backward numerators obey \(N_i=2^{e_{i+1}}N_{i+1}-3^{k-i-1}\); knowing \(3^{k-i}\mid N_i\) gives \(3^{k-i-1}\mid N_{i+1}\) by cancellation. These suffix values satisfy the exact backward recurrence by subtraction (or directly from the formula), and tend to \(+\infty\) as \(e\) runs to infinity in its class. For all large class members they are therefore \(>1\) until the designated last vertex 1. All are odd, because the suffix numerator and divisor are odd; hence the successive exponents are exactly the 2-valuations of \(3x_i+1\). This constructs arbitrarily many genuine first arrivals for any fixed prefix and initial 3-adic residue, without any universal Collatz hypothesis.

## 2-adic slope and residual classification

For any positive prefix, the integer heights \(S_i\) rise by at least one each step. Every lower-hull segment has slope at least one, and the denominator of its reduced rational slope divides its horizontal span. The Newton polygon theorem gives the stated necessary root-valuation conditions. On a side of length \(bm\) and slope \(a/b\), draw the line from a contact vertex \((i_0,H)\). For \(j=0,\ldots,m\), at \(i=i_0+bj\) define the residual coefficient by reduction of
\[
  a_i/2^{H+aj}
\]
modulo 2. It is 1 precisely when the height equals the line, 0 when it lies above; endpoints equal 1. Other integer indices have non-integral line height and cannot touch. This convention may reverse the polynomial compared to one that indexes the monomials in ascending degree; the allowable sets are invariant under reversal. For slope 1, all the increments on a side must equal 1 since their mean and lower bound are both 1, so all coefficients are 1.

Conversely prescribe any sequence of allowed slopes and side lengths, and all their admissible binary polynomials. Start at \((0,0)\) and join the prescribed vertices, of integral height, by the lines of those slopes. On a side of slope \(\lambda=a/b\) with initial height \(H\), take at offset \(j\) the integer height \(H+\lceil\lambda j\rceil\). At an **interior integral contact location** \(j=bi\) where the specified bit is zero, raise that height by one. Baseline heights differ by at least one because \(\lambda\geq1\). A raised height can only threaten its outgoing increment, but at an integral contact with \(\lambda>1\) that increment was \(\lceil\lambda\rceil\geq2\); the next height may only increase. No raises are needed for slope 1. Thus the resulting heights have positive integer increments. The piecewise linear function is convex, all points lie on or above it, and each vertex is a retained contact. Its polygon is exactly the lower hull: any convex minorant constrained by the plotted points lies below the chord of two consecutive retained vertices. The requested residual bits are exactly the contacts. Apply the prefix construction above to these increments; the final exponent does not enter \(S_0,\ldots,S_d\). This proves simultaneous realization and the absence of any further restrictions.

For example, \(605\to227\to341\to1\), exponents \((3,1,10)\), has \(Q=605z^2+1816z+5456\). Its heights \((0,3,4)\) give one slope-2 side, two roots of 2-valuation 2, and residual polynomial \(1+T^2\) rather than \(1+T+T^2\). The stopped trail \(19417\to14563\to21845\to1\), exponents \((2,1,16)\), has heights \((0,2,3)\) and a single slope \(3/2\) of length two.

## 3-adic escape, rationality over \(\mathbb Q_3\), and every unit residue

The 3-adic heights of \(Q\) are \((t,0,\ldots,0)\), by the coefficient bridge. This yields precisely the valuations stated above by the same Newton polygon convention. For \(d\geq1\) and \(t>0\), write \(x_0=3^t u\) with \(u\) a unit. Define the prefix constants \(D_0=0\), \(D_i=3D_{i-1}+2^{S_{i-1}}\). Thus \(a_i=3^i x_0+D_i\) and \(D_1=1\). Under \(z=3^{-t}w\), put \(F_u(w)=3^{t(d-1)}Q(3^{-t}w)\). It has integral coefficients and
\[
\begin{aligned}
 F_u(w)&=u A(w)+B(w),\\
 A(w)&=\sum_{i=0}^{d}3^{(t+1)i}w^{d-i},\\
 B(w)&=\sum_{i=1}^{d}3^{t(i-1)}D_i w^{d-i}.
\end{aligned}
\]
In particular \(A(w)\equiv w^d\) and \(B(w)\equiv w^{d-1}\bmod3\). Modulo 3 the nonzero root of \(F_u\) is uniquely \(-u^{-1}\), simple since \(F_u\equiv w^{d-1}(uw+1)\). The simple-root version of Hensel's lemma lifts it to \(w\in\mathbb Z_3^\times\). Since the Newton polygon has only one valuation-\(-t\) root, this is the scaled escaping root, in \(\mathbb Q_3\).

Now choose an arbitrary unit residue \(w_0\bmod3^M\). Both \(A(w_0)\) and \(B(w_0)\) are units. Choose the unit class \(u_0=-B(w_0)A(w_0)^{-1}\pmod{3^M}\) and use the prefix theorem with \(x_0\equiv3^t u_0\pmod{3^{t+M}}\). This fixes \(v_3(x_0)=t\), maintains the exact prefix, and ensures \(F_u(w_0)\equiv0\pmod{3^M}\). At every such \(w_0\), \(F_u'(w_0)\) is a unit, as above, so the unique actual escaping root satisfies \(3^t z\equiv w_0\bmod3^M\). In particular the residue is not limited to leading digits; it is independent of all prescribed 2-adic sides and residual coefficients because only the terminal exponent was changed. The initial unit class and the escaping unit class are related, not two independent knobs: for a fixed prefix and given \(t,M\), the last formula is the inverse of the unique Hensel-lift unit-class map.

## Scope and audit separation

The actual research result is the joint freedom of two local Newton portraits, including 2-adic residual polynomials and arbitrary finite digits of the 3-adic exceptional root. This determines valuations and the specified residual data, not exact splitting fields, full irreducibility patterns, ordinary rationality, or individual complex root changes. This stops no previously unknown nonterminating input, and never uses termination of arbitrary odd starts. Lean audits algebraic identities, cancellation and the integer ceiling/lift mechanism. The Newton polygon and Hensel arguments and composition of these lemmas into the universal stopped-family conclusions are written proofs, not end-to-end Lean declarations. Numerical replay is exact finite corroboration only.
