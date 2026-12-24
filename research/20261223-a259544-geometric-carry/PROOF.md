# Every fixed integer-base geometric progression has repeated subset means

Separate stage for original queue #8, OEIS A259544. This is not a solution or refutation of either registered conjecture about the optimum over all supports. We study just the candidate support
\[
S_{b,N}=\{1,b,\ldots,b^{N-1}\}\quad(b\ge2\text{ an integer}).
\]
Translations and multiplication by a fixed positive integer preserve collisions.

**Results.** For every fixed \(b\ge2\), a repeated mean occurs in a prefix with
\[
N < 36\,b^{\,8b^2+4}.
\]
The proof is constructive and uses one carry in a specially chosen product of two base-\(b\) words. The bound is deliberately coarse. Separately, the exact first prefix lengths for bases \(2,3,4\) are \(7,18,171\), with \(4,6,1\) unordered equal-mean pairs at those lengths. The binary first collision is already recorded in the OEIS. The paper argument is for all integer bases; the finite minima and counts are independently checked by exact programs.

## 1. Two balanced ratios make a collision

A base-\(b\) word in this paper has digits 0 or 1. For an exponent set \(E\), write \(E(b)=\sum_{i\in E}b^i\) and \(\nu(E(b))=|E|\), the number of ones in its unique base-\(b\) expansion. Suppose two word pairs \((X_0,Y_0),(X_1,Y_1)\) have the same value ratio
\[
Y_0/X_0=Y_1/X_1=P/Q>1
\]
for positive integers \(P,Q\), not necessarily reduced. Define the integer drift of a pair to be
\[
D(X,Y)=Q\,\nu(Y)-P\,\nu(X).
\]
Shifted copies of such pairs can be concatenated in disjoint exponent blocks, preserving both the shared ratio and additivity of \(\nu\). If \(D_0<0<D_1\), concatenate \(D_1\) copies of pair 0 and \(-D_0\) copies of pair 1. More explicitly, take identically aligned blocks on the two sides, pad the shorter word within each block by leading zeros, and multiply each block by \(b\) raised to the sum of the preceding block lengths. Digits from distinct blocks never meet, so there is no carry and each side represents an actual subset of a single prefix. Both sides are nonempty, and their total drift is zero. Thus \(\nu(Y)/\nu(X)=P/Q=Y/X\), giving equal means. They are distinct since their values have different magnitudes.

## 2. A construction for every base

To avoid using the same symbol for numeric values and exponents, write \(F,H,G\) for exponent sets, and \(P=G(b),Q=F(b)\) later. Choose an odd prime \(p\) with \(b\le p<2b\), by Bertrand's postulate for \(b\ge3\), and use \(p=3\) for \(b=2\). Use the scaled Erdős–Turán Golomb ruler
\[
 f_i=2\bigl(2pi+(i^2\bmod p)\bigr),\qquad 0\le i<b,\qquad
 F=\{f_0,\ldots,f_{b-1}\},\quad T=f_{b-1}.
\]
Its gaps are at least \(2(p+1)>b+1\), and \(T<8b^2\). Its positive ordered differences determine their ordered pair of indices. Indeed equality of differences implies \(i-j=k-l\) after dividing by 2: the discrepancy of the residual differences is of absolute value less than \(2p\), so it cannot cancel a nonzero multiple of \(2p\). Reducing modulo \(p\) now gives \((i-j)(i+j-k-l)\equiv0\bmod p\), making the two index sums congruent. Since \(p\) is odd, the index differences and sums determine \(j,l\bmod p\), and all indices are in \([0,p-1]\). The ordered negative differences are distinct too.

Put
\[
 H=\{T-f:f\in F\},\qquad
 G=\{T\}\cup\{T-j:3\le j\le b+1\}.
\]
All exponents are nonnegative since \(T>b+1\). \(G\) has \(b\) elements, and every nonzero \(G\)-difference has absolute value at most \(b+1\). Thus no nonzero \(G\)-difference equals an \(F\)-difference. The exponent sums \(g+h\) for \((g,h)\in G\times H\) are all distinct: an equality with unequal pairs would equate a nonzero \(G\)-difference to an \(F\)-difference. Therefore \(G(b)H(b)\) has exactly \(b^2\) ones, with no carries.

By contrast, the sums for \(F\times H\) are \(T+f_i-f_j\). The \(b\) diagonal sums all hit \(T\), and all others are distinct and different from \(T\). The position \(T+1\) is empty, since every \(F\)-difference is even. Therefore the coefficient \(b\) at \(T\) causes exactly one carry: all \(b\) copies at \(T\) become one copy at \(T+1\), with no other coefficient changed. The product \(F(b)H(b)\) is a word of \(b^2-b+1\) ones. All exponents in the two products are at most \(2T\), including the new position \(T+1\).

Since \(F\) and \(G\) share their top exponent, and every other \(G\)-exponent exceeds every other \(F\)-exponent, their ratio satisfies
\[
1<\frac{P}{Q}=\frac{G(b)}{F(b)}
< 1+\sum_{j=3}^{\infty} b^{-j}
=1+\frac1{b^2(b-1)}
<\frac{b^2}{b^2-b+1}.
\]
For the last inequality, \(b^2(b-1)^2-(b^2-b+1)>0\): it is \(1\) when \(b=2\), and for \(b\ge3\) it is at least \(3b^2+b-1\). Use the two pairs
\[
 (X_0,Y_0)=(F(b),G(b)),\qquad
 (X_1,Y_1)=(F(b)H(b),G(b)H(b)).
\]
The first has counts \(b,b\) and drift \(D_0=b(Q-P)<0\); the second has counts \(b^2-b+1,b^2\) and drift \(D_1=Qb^2-P(b^2-b+1)>0\). Both have the ratio \(P/Q\). By the concatenation principle they yield a collision in a prefix of length
\[
N=D_1(T+1)-D_0(2T+1).
\]
As \(P,Q<2b^T\), \(D_1<2b^{T+2}\), and \(-D_0<2b^{T+1}\). Consequently \(N<2b^T(T+1)(b^2+2b)\le4b^T(T+1)b^2<36b^{8b^2+4}\). A bigger prefix retains the same two subsets.

The construction allows overlap, as does the original distinct-means definition; it does not require the constructed pair to be disjoint. It does not bound the optimum \(a(n)\) from either side: failure of one structured candidate is not failure of every candidate with a similar maximum.

## 3. Exact carry automaton for a given ratio

Fix a reduced ratio \(p/q>1\), using local variables \(p,q\) unrelated to the prime in Section 2. Let \(x_i,y_i\in\{0,1\}\) be digits of \(X,Y\), in increasing exponent order. Put \(c_0=0\). After the first \(i\) digits the state satisfies
\[
 b^i c_i=\sum_{j=0}^{i-1}b^j(p x_j-q y_j).
\]
The recurrence
\[
 c_{i+1}=(c_i+p x_i-q y_i)/b
\]
can be followed only when the right-hand side is integral. For a true equality \(pX=qY\), every prefix difference is divisible by \(b^i\), because its remaining suffix is a multiple of \(b^i\) and the total is zero. Thus the recurrence exists throughout, and \(c_N=0\). Conversely the recurrence telescopes to the invariant, so an integral path back to 0 proves \(pX=qY\). If the endpoints are 0, any nonzero label requires both words to be nonempty, since \(p,q,b>0\).

By induction on the recurrence all reachable carries satisfy
\[
-\lfloor q/(b-1)\rfloor\le c_i\le\lfloor p/(b-1)\rfloor.
\]
Indeed the real interval is preserved by the four maps, using \(-q\le p x_i-q y_i\le p\); intersect with the integers. Equip each digit edge with drift \(q y_i-p x_i\). A collision with the designated ratio is **exactly** a nontrivial closed walk at 0 of drift zero. Equal-size subsets cannot collide, since their distinct base-\(b\) digit words would have equal values.

There is even a finite decision criterion without fixing \(N\). Delete states not reachable from 0 or not returning to 0. If this subgraph has a positive and a negative directed cycle (weight is total drift), concatenate suitable access, sufficiently many iterations, and return paths. These give opposite-sign root walks, which can be combined by Section 1. In the remaining case all cycles have one weak sign; negate weights if needed so there are no negative cycles. Let \(d(v)\) be the minimum weight of a path from 0 to \(v\), finite because deleting a closed subwalk never increases the weight. The transformed edge weight \(w(u,v)+d(u)-d(v)\) is nonnegative and preserves the total weight of any closed walk. There is a nontrivial zero walk at 0 if and only if the strong component of 0 in the subgraph of transformed zero-weight edges contains an edge with at least one nonzero digit. An edge of that type can be visited and returned from at zero transformed weight; conversely any nontrivial zero walk uses such an edge. This separates true zero-drift cycles from the vacuous all-zero walk.

## 4. Exact short-prefix certificates

In a collision with smallest-to-largest value ratio \(p/q\), sizes are \(dq,dp\) for a positive integer \(d\). Our first finite method enumerates every reduced \(1\le q<p\le N\) and starts at (carry, used size on each side) \(=(0,0,0)\). A three-coordinate state fully specifies every continuation, and if reached at two lengths the shorter path is no worse for any maximum horizon. The breadth-first queue therefore keeps only the first occurrence of each state. Given \(u,v\) used counts and \(R\) remaining digits, the smallest allowable \(d\) is \(\max(1,\lceil u/q\rceil,\lceil v/p\rceil)\). If this requires more than \(R\) added digits in either word or more than \(N\) total in either word, all larger multiples fail too. These are the only count prunes. The only ratio prune is that, after leading zero digit pairs in the low-to-high scan, a first nonzero transition from 0 needs at least one of \(p,q,p-q\) divisible by \(b\). Hence the search is complete for finding the first collision length within \(N\).

A separately implemented reverse recurrence counts witnesses, using every pair of actual sizes \(1\le k<l\le N\) and coefficients \(l,k\), without reducing them or using any forward states. On unwinding one digit, the required carry is \(b c_{i+1}-l x_i+k y_i\). Check the closed carry interval and the number of still-needed ones. Additionally, among \(i\) prefix positions, a fixed-size \(a\) binary subset sum lies between the first \(a\) and last \(a\) powers. The resulting lower and upper bounds on \(b^i c_i\) are necessary, so pruning cannot lose any solution. Multiplicities of choices are added exactly. Each of the two algorithms constructs its own initial state and recurrence. For bases 2 and 3, independent literal enumeration also computes every distinct reduced rational mean and all equality pairs.

| Base | Last collision-free length | First collision length | Unordered pairs there | Sizes and counts |
| --- | ---: | ---: | ---: | --- |
| 2 | 6 | 7 | 4 | \((3,4):2,\ (3,5):1,\ (4,5):1\) |
| 3 | 17 | 18 | 6 | \((7,10):2,\ (8,11):4\) |
| 4 | 170 | 171 | 1 | \((145,157):1\) |

For example, in base 3 the masks 142865 and 234695 give sums \(130990447\) and \(187129210\), with sizes 7 and 10 and shared mean \(18712921\). The mask uses bit \(i\) for selection of \(b^i\), independent of the numeric base. The unique quaternary pair at first collision has masks
\[
1532210477895433920586497725068289734638363530493431,\qquad
2221111312874968657752266812421598843482262711827725 .
\]
Both the ternary and quaternary explicit witnesses are independently verified in Lean, besides the credited binary pair. The exact *minimality* and *counts* rely on the proven search description and replay, not a general Lean-certified enumeration. No priority claim is made for these refinements.

## Scope of verification

Core.lean proves the integral path characterization in both directions, composition and repetition, cancellation yielding equality of means, and the explicitly computed subset witnesses. The universal ruler/reflection argument and finite graph decision criterion are written proofs. The Python verification checks all finite minima/counts with two distinct scans, literal enumeration for the two smaller bases, and the universal construction's exact polynomial products, signs and extent for 47 bases. No result is the registered A259544 optimum or official proof.
