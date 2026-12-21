# Erdős 628 exact wide H2: separator defect and boundary identification

2026-12-21 UTC · Round 46 paper stage · not a solution to the full problem

## Scope

Target: [live exact wide H2 agent TXT](https://lefttosolve.com/p/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2/agent.txt), checked 2026-12-21. All graphs are finite and simple; subgraphs named by vertex sets are induced. Suppose \(G\) satisfies the target hypotheses but has no partition into sets of chromatic numbers at least \(a\) and \(b\). Thus \(3\le a\le b\), \(a+b=k+1\), \(k\ge2a+2\), \(\chi(G)=k\), \(G\) is vertex-critical and \(K_k\)-free, \(G\) is \(K_b\)-free, there is an \(a\)-clique, and each \(a\)-clique has at least \(r=b-1=k-a\) common neighbors. In fact deleting any \(a\)-clique \(T\) leaves exactly chromatic number \(r\): at most \(b-1\) by the absence of the split, and at least \(k-a\) by coloring \(T\) with \(a\) new colors.

**Results.** Every vertex cut \(S\) of size at most \(r\) satisfies \(\chi(G[S])\le |S|-a\). In particular \(G\) is \((a+1)\)-connected; a cut of size \(a+1\) is independent, has exactly two components outside it, and yields a strictly smaller *exact* counterexample with the same \(a,b,k\) by identifying its boundary on one side. Thus any minimum-order counterexample for fixed parameters is \((a+2)\)-connected. For \((a,b,k)=(3,6,8)\), using the earlier lower-order branch exclusions and Jensen–Royle, every exact counterexample of order at most 50 is 5-connected; this is not an exclusion of all such orders.

## 1. Choosing the low-chromatic side

For \(|S|\le r\), an \(a\)-clique \(T\) can be moved off \(S\). As long as \(T\) meets \(S\), at most \(|S|-1\le r-1\) of its common neighbors can be in \(S\) (they avoid \(T\)). Replace one vertex of \(T\cap S\) by a common neighbor outside \(S\), and repeat. Take \(A\) to be the vertex set of the component of \(G-S\) containing the resulting clique; let \(B=V(G)\setminus(A\cup S)\). Both are nonempty and there are no edges between them. Set \(X=G[A\cup S]\) and \(Y=G[B\cup S]\). Then \(\chi(X)\le k-1\) by criticality, and \(\chi(Y)\le r\) because \(Y\subseteq G-T\). The next step applies to any separator disjoint from an \(a\)-clique, even without its size restriction.

## 2. Separator defect

Fix a \((k-1)\)-coloring of \(X\). Write \(t=|S|\) and let \(d\) denote the number of classes it induces on \(S\), of which \(m\) have more than one vertex. Its classes are independent and \(d+m\le t\). We want to color \(Y\) so that it induces exactly the same classes on \(S\), after which relabeling colors by a permutation in a palette of size \(k-1\) gives a global coloring.

If \(d\le a-1\), start from an \(r\)-coloring of \(Y\) and give each target class its own fresh color: at most \(r+a-1=k-1\) colors suffice. Otherwise suppose, towards a contradiction, that \(\chi(G[S])\ge t-a+1\). The \(m\) nonsingleton classes can themselves be colored in \(m\) colors, so the singleton vertices induce a subgraph with chromatic number at least \(\chi(G[S])-m\). Any \(r\)-coloring of \(Y\) therefore uses at least
\[
\chi(G[S])-m\ \ge\ t-a+1-m\ \ge\ d-a+1
\]
different colors on those singleton vertices. Retain \(d-a+1\) singleton vertices of distinct current colors. Recolor each of the remaining target classes with its own fresh color. Exactly \(a-1\) fresh colors suffice, and the colors on retained vertices cannot interact with any recolored boundary class. This again gives the same pattern on \(S\) in a \((k-1)\)-coloring of \(Y\) and contradicts \(\chi(G)=k\). Hence \(\chi(G[S])\le t-a\). For nonempty cuts \(t\le a\) this is impossible; for the empty cut it is also impossible since \(a>0\) and \(\chi(\emptyset)=0\). At \(t=a+1\) it gives an independent boundary, and at \(t=a+2\) a bipartite boundary, since \(r\ge a+2\).

## 3. Forced color patterns at an \((a+1)\)-cut

Every \((k-1)\)-coloring of \(X\) must use all \(a+1\) distinct colors on \(S\) (the boundary is rainbow). The case \(d\le a-1\) was excluded above. If \(d=a\), at least one class is a singleton because \(a+1<2a\). Keep one such vertex in an \(r\)-coloring of \(Y\), recolor the other \(a-1\) target classes in fresh colors, and glue, a contradiction.

Every \(r\)-coloring of \(Y\) must be monochromatic on \(S\). Otherwise retain two different colors on \(S\) and use \(a-1\) fresh colors on the other vertices of \(S\). This makes the boundary rainbow using at most \(k-1\) colors, so it glues to \(X\). Also \(\chi(Y)=r\): starting with at most \(r-1\) colors, one could retain one boundary color and use \(a\) fresh colors, again making a rainbow boundary with at most \(k-1\) colors. The monochromatic pattern itself proves independence of \(S\).

In fact \(B\) is exactly one component of \(G-S\). If every component \(C\) of \(G[B]\) gave a \((k-1)\)-coloring of \(G[S\cup C]\) rainbow on \(S\), these would glue to each other and to \(X\). Some \(C\) thus forbids a rainbow boundary. If there were another component, delete a vertex in that component. Then \(X\) and \(G[S\cup C]\) would both survive, so no \((k-1)\)-coloring could exist, contrary to criticality.

## 4. Boundary identification and the exact smaller counterexample

Construct \(Z\) from \(X\) by merging the independent vertices of \(S\) into one vertex \(s\), joined to the union of the neighborhoods in \(A\). A \((k-1)\)-coloring of \(Z\) would color \(S\) monochromatically in \(X\), impossible. Conversely \(\chi(Z)\le \chi(G[A])+1\le k\). Thus \(\chi(Z)=k\) and \(\chi(G[A])\ge k-1\ge b\). The \(a\)-clique in \(A\) is preserved; by \(K_b\)-freeness of \(G[A]\), \(\omega(Z)\le\omega(G[A])+1\le b<k\). Also \(|Z|=|A|+1<|A|+|S|+|B|=|G|\).

A split of \(Z\) would lift to \(G\): keep the side not containing \(s\) unchanged, and on the other side replace \(s\) by \(B\cup S\). If \(s\) was on the \(a\)-side that side contains \(Y\), which has chromatic number \(r\ge a\). If \(s\) was on the \(b\)-side, an \(r\)-coloring of the lifted \(b\)-side would restrict to an \(r\)-coloring of \(Y\), monochromatic on \(S\). Identifying the color of \(S\) at \(s\) would descend to an \(r\)-coloring of the \(b\)-side of \(Z\), a contradiction. Hence \(Z\) has no split.

Take an induced vertex-critical chromatic-\(k\) core \(W\) of \(Z\). The following explains why it has the exact hypotheses, not just a weaker problem:
- The absence of a split is inherited by induced subgraphs: a split of a subgraph extends by assigning any unassigned vertices to one side. At each chromatic-\(k\) deletion step, deleting an \(a\)-clique \(T'\) leaves chromatic number \(r\) by the same argument as in the scope. No vertex of such a clique can be deleted while retaining chromatic number \(k\), since \(T'-v\) can be colored with \(a-1\) colors disjoint from the \(r\) colors on the complement. In particular the original clique in \(A\) survives. This is also the critical-core principle in Longbrake–Tariq, Lemma 2.1.
- For any \(a\)-clique \(T'\) in \(W\), take an \(r\)-coloring of \(W-T'\). If one class contained no common neighbor of \(T'\), use a distinct new color on each member of \(T'\) and move each vertex of that class to the new color of a member of \(T'\) to which it is nonadjacent. The class is independent, so this would use at most \(r-1+a=k-1\) colors. Thus each of the \(r\) classes contains a common neighbor. This is the elementary rainbow/common-neighbor principle of Longbrake–Tariq, Lemma 2.2.
- \(W\) inherits \(K_k\)-freeness from \(Z\). It is \(K_a\)-critical in the sense of Longbrake–Tariq: every \(a\)-clique deletion lowers \(\chi\) by exactly \(a\), and there is an \(a\)-clique. Their Lemma 2.3 says that such a graph containing \(K_{k-a+1}=K_b\) must be complete, contrary to \(\chi(W)=k\) and \(K_k\)-freeness. Thus \(W\) is \(K_b\)-free.

Consequently \(W\) is an exact vertex-critical counterexample at the same parameters and strictly smaller order. A minimum-order exact counterexample has no \((a+1)\)-cut; together with section 2 this proves the claimed connectivity.

## 5. Size of the low side and quantitative consequence

\(Y\) is \(K_a\)-free: otherwise its \(a\)-clique, disjoint from \(A\) with \(\chi(G[A])\ge b\), gives a split by assigning all unused vertices of \(Y\) to the clique side. Moreover, for every proper nonempty \(R\subset S\), the graph \(Y-R\) still has chromatic number \(r\). If it admitted an \((r-1)\)-coloring, give all vertices of \(R\) a single fresh color, valid since \(S\) is independent. As \(S\setminus R\) is nonempty, this would give an \(r\)-coloring of \(Y\) nonmonochromatic on \(S\). Deleting all but one boundary vertex leaves a \(K_a\)-free graph of chromatic number \(r\) and order \(|Y|-a\).

At \((a,b,k)=(3,6,8)\), Jensen–Royle's order-22 theorem for triangle-free 5-chromatic graphs gives \(|Y|\ge22+3=25\). The reduced core \(W\) has \(\omega(W)\in\{4,5\}\), since a triangle has a common neighbor and \(W\) is \(K_6\)-free. Combining the earlier exact restricted branch bounds \(|W|\ge42\) in the \(K_4\) branch and \(|W|\ge27\) in the \(K_5\) branch gives \(|Z|\ge|W|\ge27\). Since \(|G|+1=|Z|+|Y|\), a 4-cut would force \(|G|\ge27+25-1=51\). In particular the still-open order-27 class and all exact cases of order at most 50 must be 5-connected. The numeric assertion depends on both earlier branch exclusions and the published triangle-free order bound; no claim that these orders have no counterexamples is made.

### Optional further corollary

Let \(Y^+\) be \(Y\) with \(S\) completed to a clique. A \((k-1)\)-coloring of \(Y^+\) would give a rainbow boundary on \(Y\), contradicting gluing. A \(k\)-coloring is obtained from an \(r\)-coloring of \(Y\) by recoloring \(a\) of the \(a+1\) boundary vertices distinctly in fresh colors. If a vertex of \(B\) is deleted, a \((k-1)\)-coloring of \(G\) after that deletion has a rainbow boundary because \(X\) survives, and restricts to \(Y^+\) after the deletion. If a vertex of \(S\) is deleted, recolor only \(a-1\) other boundary vertices in fresh colors. Thus \(Y^+\) is \(k\)-vertex-critical and every \(s\in S\) has at least \(k-1-a=r-1\) neighbors in \(B\), by the usual minimum-degree bound for vertex-critical graphs. This is a structural corollary, not an assertion that \(Y^+\) is another exact H2 counterexample.

## References and verification limits

- Sean Longbrake and Juvaria Tariq, [Some Cases of the Erdős–Lovász Tihany Conjecture for Claw-free Graphs](https://arxiv.org/abs/2406.15164), [arXiv v2 PDF](https://arxiv.org/pdf/2406.15164v2), Lemmas 2.1–2.3 in that version. Lemmas 2.2 and 2.3 are credited there to equivalent results of Stiebitz. The present separator argument does not use their low-chromatic classification theorem.
- Tommy Jensen and Gordon F. Royle, [Small graphs with chromatic number 5: A computer search](https://doi.org/10.1002/jgt.3190190111), J. Graph Theory 19 (1995), 107–116.
- Earlier branch certificates in [personal PR #281](https://github.com/science-prince/ai-math-research-2026/pull/281) (\(\omega=4\)) and [personal PR #285](https://github.com/science-prince/ai-math-research-2026/pull/285) (\(\omega=5\)). They are inputs only for section 5, not assumptions of the general theorem.

The companion Lean 4.33.1 file checks only the elementary arithmetic (class counts, spare colors, order, and threshold); it does not formalize graph gluing, criticality, the applications of the papers, or the exact official theorem. No stock OMA verification or official acceptance is claimed, and no priority claim is made for the structural argument.
