# Critical stars, the exact eventual period, and bounded-discrepancy frequencies

**Problem and scope.** Original queue #37, [MO-138287](https://mathoverflow.net/questions/138287/maximize-weighted-vertex-sequence-subject-to-neighbour-inclusion). This is pure graph combinatorics for the original finite undirected graph and arbitrary real weights. It extends the team's [prior optimizer #303](https://github.com/science-prince/ai-math-research-2026/pull/303); that result proved a gcd **period**, not that the gcd is always the least period. All assertions below are **paper theorems**, with a formally checked algebraic and modular core and independent exact finite checks. No priority or official Lean solution is claimed. The separate registered Boolean statement and competing exact proofs are in SOURCES.md.

Let \(G=(V,E)\) be finite simple undirected with at least one edge, \(n=|V|\), \(D=1+\Delta(G)\). Vertex \(v\) has real weight \(w_v\). The admissible words are those where any two consecutive occurrences of \(v\) have at least one neighbor of \(v\) strictly between them. Then any two nonconsecutive occurrences also have such a witness. Fix an arbitrary feasible prefix. Its blocked set \(B\) consists of labels already seen without a neighbor after their last occurrence. It is independent (compare the last occurrences of adjacent labels). Set \(r_v=1[v\notin B]\). Appending \(v\notin B\) updates \(B\) to \((B\setminus N(v))\cup\{v\}\), which remains independent.

A rainbow star is one center and a nonempty subset of its distinct neighbors; edges between the leaves are allowed. Its support is the set of its labels, and its mean is the mean of their weights. Let \(\lambda\) be the greatest such mean. There is at least one star. Let \(M_B(k)\) be maximum continuation weight for length \(k\ge0\); it exists, since an edge can be alternated starting with a ready endpoint. We will show a sharp formula for the least eventual period of \(M_B(k)-k\lambda\), classify the continuous frequency polytope exactly, and realize every feasible profile with bounded discrepancy.

## 1. Recap of the prior exact star normal form

For a legal continuation with multiplicities \(c_v\), distinct witness gaps imply
\[
 c_v\le r_v+\sum_{u\in N(v)}c_u .
\tag{1}
\]
To see the converse normal form, make \(c_v\) tokens at each label \(v\). For each edge \(uv\), put a matching of size \(\min(c_u,c_v)\) between its token sets. The endpoints at each label can be selected independently in consecutive ranges on a cyclic ordering of its tokens, advancing the offset by the range size. This covers exactly \(\min(c_v,\sum_{u\sim v}\min(c_v,c_u))=\min(c_v,\sum_{u\sim v}c_u)\) tokens. The equality follows by the two cases that some term in the sum is at least \(c_v\), or none is. At most one token at any ready label remains isolated, and no token at a blocked label does. Delete edges whose endpoints both have degree at least two until none remains. This preserves isolated tokens. Every nonisolated component is a star (the property that no adjacent endpoints have degree at least two implies there cannot be two nonleaves in a connected component). Its labels are distinct because each edge matching is one-to-one and the graph has no loops.

Conversely, distinct ready singletons can be emitted first. When emitting a star, if its center is ready, emit the center then the leaves. Otherwise there is a ready leaf by independence, so emit that leaf, then the released center, then the other leaves. This works from the end of any legal prefix. Thus any multiset of star blocks plus distinct initially ready singletons is obtainable, irrespective of star overlaps. These are the prior results of #303, recalled to make the new consequences self-contained.

## 2. An exact local deficit identity

Put \(x_v=w_v-\lambda\), \(P=\{v:x_v>0\}\), \(Z=\{v:x_v=0\}\). The shifted weight of any star is nonpositive. In particular, the edge stars show that \(P\) is independent and has no edges to \(Z\). For \(v\notin P\) define
\[
 d_v=-x_v-\sum_{u\in N(v)\cap P} x_u.
\]
If the positive-neighbor set is nonempty, the star using all its members gives \(d_v\ge0\). If it is empty, nonnegativity is just \(x_v\le0\). Thus \(d_v=0\) for every \(v\in Z\). A negative vertex is *tight* if \(d_v=0\); each tight negative has a positive neighbor.

Let \(S_B=\sum_{p\in P}r_p x_p\). Then for any vector of multiplicities, by changing the order of summation using adjacency symmetry,
\[
 S_B-\sum_v x_v c_v
 =\sum_{p\in P}x_p\left(r_p+\sum_{v\in N(p)}c_v-c_p\right)
   +\sum_{v\notin P}d_v c_v .
\tag{2}
\]
One line proof: the positive \(x_p c_p\) terms are subtracted on the first sum, and each added \(x_p c_v\) term cancels the same term in \(d_v c_v\). By (1), both sums in (2) are nonnegative for any legal continuation. Equality can hold only and exactly if all positive-label inequalities (1) are equalities and no negative vertex of positive debt appears. This applies to a word's counts, irrespective of how any particular star decomposition was chosen. Since each count and gap miss is a nonnegative integer, if \(\delta\) is the smallest strictly positive \(x_p\) or \(d_v\) among these finitely many coefficients, then an excess deficit at most \(h\) implies
\[
 \sum_{p\in P}\left(r_p+\sum_{v\sim p}c_v-c_p\right)
 +\sum_{v\notin P:\ d_v>0}c_v\ \le\ h/\delta .
\]
If there are no positive coefficients, (2) is identically zero and both counted sums are empty. We claim no edit-distance bound for realizing an optimal word.

## 3. The entire set of top-envelope lengths

Let \(K\) be the nonempty set of sizes of stars of shifted weight zero, and write \(g=\gcd K\). It can be computed directly from the following interval union:
- For each tight negative center \(v\), include the interval of integers from \(1+|N(v)\cap P|\) to \(1+|N(v)\cap P|+|N(v)\cap Z|\).
- If \(G[Z]\) has an edge, include \(2,\ldots,1+\Delta(G[Z])\).

In fact a zero-weight star with negative center must select **all** its positive neighbors and optional zero neighbors, with no negative neighbor; their total balances the center if and only if it is tight. A star centered at a zero vertex has only zero leaves, because no positive neighbors exist. A star centered at positive \(p\) has only negative leaves, and each one must have absolute shifted weight at least \(x_p\) by the edge-star inequality. It can be zero only as an edge, and then its other endpoint is already a tight negative with only \(p\) as a positive neighbor. This proves the classification. Once \(\lambda\) is known, the positive/zero neighbor totals and a difference-array union of these intervals evaluate \(K\) and its gcd in \(O(|V|+|E|+D)\) arithmetic/comparison operations.

Let \(a=|P\setminus B|\), \(z=|Z\setminus B|\) and \(\langle K\rangle\) denote the additive semigroup of nonnegative sums of elements of \(K\), including 0. The normalized optimum satisfies
\[
 \begin{split}
 M_B(k)-k\lambda&\le S_B,\\
 M_B(k)-k\lambda=S_B
 &\quad\Longleftrightarrow\quad k\in a+\{0,\ldots,z\}+\langle K\rangle .
 \end{split}
\tag{3}
\]
For necessity apply the prior normal form to an attaining word: the singleton part contributes at most \(S_B\), and every star contributes at most zero. Equality forces all \(a\) ready positive singletons, no negative singletons, and only zero-weight stars. Up to \(z\) ready zero singletons can be chosen. Conversely every such choice is obtainable by the explicit emission rule and attains \(S_B\). In particular the top envelope is not merely a bound: the word of the ready positive labels attains it at \(k=a\), allowing the empty word if \(a=0\).

There is an exact finite test, including the last transient failure. Let \(m=\min K\). For \(r\bmod m\), set \(h_r\) to the minimum attainable sum from \(K\) with residue \(r\), or infinity. These are shortest path lengths with arc weight \(j\) and step \(j\bmod m\) for \(j\in K\); \(h_0=0\). The reachable residues are precisely the multiples of \(g\) modulo \(m\): a submonoid of a finite group is already a subgroup. There are \(m/g\) such residues. A minimum path can be simple (all weights are positive), giving \(h_r\le(m/g-1)D\) for finite \(h_r\). Furthermore \(k'\in\langle K\rangle\) iff \(k'\ge h_{k'\bmod m}\), since one can pad by copies of \(m\). For each residue \(r\bmod m\) put
\[
 A_r=\min_{0\le t\le z}\bigl(a+t+h_{(r-a-t)\bmod m}\bigr).
\]
Then the right side of (3) holds iff \(k\ge A_{k\bmod m}\). Its exact first index from which the eventual membership pattern holds at every length is
\[
 N_{\rm top}=\max\bigl(0,\ 1+\max_{r:A_r<\infty}(A_r-m)\bigr).
\]
Indeed in each eventually permitted residue the last failure, if nonnegative, is \(A_r-m\), and the other residues never occur. This is an onset for the *upper-envelope pattern*, not necessarily the onset for the full correction sequence.

## 4. Least eventual period: exactly 1 or exactly \(g\)

For completeness, the earlier \(g\)-period argument is as follows. For each available star size \(j\) let \(\ell_j\ge0\) be the least loss, namely the negative of the greatest shifted star weight at that size. Choose \(s\in K\). On residues mod \(s\), arcs of step \(j\) and loss \(\ell_j\) define least losses \(L_r\) from 0. Each minimum with finite value has a simple representative of length sum at most \((s-1)D\) by deleting repeated-residue subpaths. Given the exact number \(t\) of ready singletons, an optimal selection uses the \(t\) heaviest; if \(k\ge|V\setminus B|+(s-1)D\), the minimum-loss representative at residue \(k-t\bmod s\) can be padded by zero-loss \(s\)-stars to length \(k-t\). Thus at these lengths the normalized optimum is the maximum, over all choices of \(t\), of this singleton shifted score minus \(L_{k-t\bmod s}\), ignoring infinite losses. Every zero-loss step \(j\in K\) preserves \(L_r\) under shift by \(j\): one zero-loss step gives a weak inequality in one direction, its finite-order inverse gives the reverse. The \(L_r\) are constant on each class mod \(g\). This proves the earlier upper bound \(g\) for the eventual period.

Equation (3) determines the *least* period:
\[
 \boxed{\quad
 \operatorname{per}_{\rm eventual}(M_B(k)-k\lambda)
   =
   \begin{cases}
       1,& z\ge g-1,\\
       g,& 0\le z<g-1 .
   \end{cases}
 \quad}
\tag{4}
\]
If \(z\ge g-1\), (3) and the residue argument show that every sufficiently large length attains the same upper envelope \(S_B\). If \(z<g-1\), the residue classes attaining the top are exactly the nonempty proper consecutive arc \(a,a+1,\ldots,a+z\bmod g\). This arc cannot have a nonzero translation period. More explicitly, after translating \(a\) to zero, for \(1\le q<g\) take \(r=0\) if \(q>z\) and \(r=\min(z,g-1-q)\) otherwise. Then \(r\le z\) yet \(z<(r+q)\bmod g\). Any period of the eventual correction sequence must stabilize the set where it equals \(S_B\), hence be a multiple of \(g\); the earlier \(g\) bound supplies the converse. This proves (4) including equal-weight and \(g=1\) cases, without a uniqueness assumption on the best star.

A concrete example shows a genuine dependence on the prefix. Use a three-leaf star, center weight \(0\), leaf weights \(3,5,7\), and two isolated vertices of weight \(4\). Then \(\lambda=4\), \(K=\{3\}\), \(g=3\), \(a=2\). With neither isolated vertex blocked, \(z=2\) and the correction is exactly constant for all \(k\ge2\). Appending just one of the isolated labels as a prefix blocks it forever and makes \(z=1\), so the least eventual period becomes 3 with the same \(\lambda\) and \(K\).

## 5. The frequency polytope and genuine vertex classification

Let \(\mathcal{F}\) be the set of nonnegative real vectors \(f\) with \(\sum_v f_v=1\) and \(f_v\le\sum_{u\sim v} f_u\) for all \(v\). By (1), every limit of empirical frequencies of growing continuations lies in \(\mathcal F\). On the other hand,
\[
 \mathcal F = \operatorname{conv}\left\{\frac{\mathbf 1_S}{|S|}:
          S \text{ the support of a rainbow star}\right\}.
\tag{5}
\]
Each displayed vector satisfies the inequalities because each support vertex has at least one other support neighbor. For rational \(f\in\mathcal F\), multiply by an integer to obtain counts \(c_v\) with \(c_v\le\sum_{u\sim v}c_u\). The token construction in §1 then has **no** isolated token, so normalization gives exactly a convex combination of the star vectors. Rational points are dense in \(\mathcal F\): the set is a compact rational polytope and its vertices are rational, by solving a full-rank active system at each vertex. Rational weights in its finite vertex combinations approximate all real weights. The right side of (5) is closed as the convex hull of a finite set. This proves (5) for all real \(f\).

The vertices in (5) are **exactly** the normalized indicators of *induced* stars with at least one edge, not all rainbow stars:
- For an induced star with center \(v\), any convex splitting of its uniform vector in \(\mathcal F\) forces zero outside the star, since all coordinates are nonnegative. Each leaf inequality then reads \(f_u\le f_v\). These are all equalities at the uniform vector, so both split vectors must have equality at every leaf separately. Normalization forces each to be precisely the uniform vector.
- If a rainbow-star support has an extra edge between leaves \(u,w\), perturb its uniform vector by \(\pm\epsilon(e_u-e_w)\). The two perturbed coordinates remain positive for small \(\epsilon\). The only tight support inequalities are those at degree-one leaves, which see only the unchanged center and are unchanged. All other support inequalities are strict before the perturbation, with positive finite slack, so a sufficiently small nonzero \(\epsilon\) preserves them. Outside coordinates stay zero, so their inequalities still hold. The original uniform vector is the midpoint of two different feasible vectors and is not extreme. The edge-star case has no extra leaf edge and is covered by the first argument.

In particular, a mean-maximizing frequency is a mixture of critical **induced** stars. Noninduced tight stars can still be essential for the length semigroup in (3); the continuous convex hull and the integer support of lengths are different.

## 6. Every real feasible frequency with bounded prefix discrepancy

Fix any \(f\in\mathcal F\). In the affine hyperplane of total mass one, a convex combination of its vertices uses at most \(n\) terms: remove terms by affine dependence until at most \(n\) positive weights remain. Write these as \(\alpha_i>0\), \(\sum_i\alpha_i=1\), on supports \(S_i\) of sizes \(s_i\), \(i=1,\ldots,b\) with \(b\le n\). Set \(q_i=\alpha_i/s_i\). For block type \(i\) schedule one occurrence at each real event time \((h-1/2)/q_i\), \(h=1,2,\ldots\). Run all such events in nondecreasing order with a fixed tie-break. Each finite interval has finitely many events and every type occurs infinitely often. Emit the corresponding star at the event with the legal order in §1, from the chosen prefix.

At any completed block boundary after event time \(t\), the number \(n_i\) of emitted blocks of type \(i\) satisfies \(|tq_i-n_i|\le1/2\), even during a tie (a tied type has either already been emitted at that time or is still due). For \(\epsilon_i=tq_i-n_i\), total emitted length \(L=\sum_i s_i n_i\) and the count \(C_v=\sum_i n_i\mathbf 1_{v\in S_i}\) obey
\[
 C_v-L f_v=\sum_i\epsilon_i(s_i f_v-\mathbf 1_{v\in S_i}) .
\]
Since \(f_v\le\sum_{u\sim v}f_u\le1-f_v\), \(f_v\le1/2\). Thus every coefficient in the last sum has absolute value at most \(D/2\), giving discrepancy at most \(bD/4\) at block boundaries. Within any one block the label occurs at most once, and there are at most \(D\) added positions, so the change in the discrepancy has magnitude at most \(D/2\). For every continuation prefix length \(L\ge0\),
\[
 |C_v(L)-L f_v|\le (b+2)D/4 \qquad \text{for every } v .
\tag{6}
\]
This realizes each feasible real frequency by a single infinite legal sequence, not only a subsequential limit, with a uniform bound independent of denominators or lengths. For any maximizing \(f\), every vertex used in its convex representation is maximizing (each is at most \(\lambda\) and the mixture equals it). Emit the ready positive singletons before these critical stars. It adds at most \(a\) to the discrepancy bound and achieves the score envelope exactly at every subsequent complete block boundary, by (3). These results address the original undirected source. They do not assume or assert the corresponding star decomposition for directed release.

## 7. Proof and verification boundary

The graph decomposition, polytope, semigroup, least period and schedule arguments for arbitrary graphs and real weights above are paper reasoning. The Lean file checks exact rational deficit cancellation, equality in the nonnegative sum, lower charging, the modular obstruction to any shorter period of a proper arc, the full-arc case, equality in active mixture constraints, and the boundary-discrepancy algebra. Exact finite replay independently calculates whole-word optima via the blocked-set automaton, checks the deficit against literal words, compares induced-star profiles to vertices found via all active-row bases, and replays centered deadline schedules. It does not confer official acceptance or determine any unsolved registered statement. No external write was performed.

