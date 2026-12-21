# Erdős 1020: the third cover layer via Hall's theorem and a disjoint-shadow charge

**Scope.** This is a conditional rank-five result on the original, unshifted hypergraph, not a solution of the official H2 and not a proof about arbitrary cover numbers. At the first rank-five clique/star crossover for each forbidden matching size \(41\le m\le300\), it proves the star bound for every family with cover number **at most \(m+2=s+3\)**, where \(s=m-1\). The previous proved cover-two stage at these benchmarks stopped at \(m+1=s+2\). At \((r,m,n)=(5,41,224)\), only a full 40-centre star can attain equality under the new condition; in particular a family with cover number exactly 43 lies strictly below the star. The remaining unconditional problem includes covers at least 44.

The [exact site TXT](https://lefttosolve.com/p/Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2/agent.txt), retrieved on 2026-12-21, has \(r\ge5\), \(41\le m\le300\), \(rm<n\), \(2n<(3r-1)(m-1)\), and asks for an **unconditional** bound by the maximum of the clique and star. We make no claim about other ranks, priority, or OMA acceptance.

## 1. Setup and numerical criterion

Let \(\mathcal F\subseteq\binom{[n]}5\) have no \(m\)-matching, \(m\ge7\), and a vertex cover of size at most \(R=m+2\). Pad that cover to \(T\) of size \(R\) and write \(N=n-R\), \(N\ge4m\). The number of missing edges using exactly \(i\) points of \(T\) is \(G_i\), and \(C_i=\binom{N}{5-i}\) for \(i=1,2,3\). Set
\[
\theta=C_2/C_1,\quad \phi=C_3/C_1,\quad B={R\choose2},\quad J={R\choose3},\quad K={m\choose2}-1,\quad c=2m+1.
\]
The full family of all sets meeting \(T\) exceeds a full \((m-1)\)-centre star in \(T\) by exactly \(3C_1+3C_2+C_3\), counting edges meeting only the three non-centres. It is enough to prove
\[
G_1+G_2+G_3\ge3C_1+3C_2+C_3.
\]
Define
\[
L_0=3m+3m\theta+m\phi,\quad L_1=2m+1,\quad
a=(L_0-L_1)/m,\quad b=(L_1-R)/m,\quad
A=(K-c)\theta,\quad V=(B-K)\theta,\quad W=(J-m)\phi.
\]
We will assume \(a,b,A,V,W>0\) and the slack conditions
\[
3m\theta+m\phi\le3,\qquad (m-2)\theta+m\phi\le2.
\tag{1}
\]
Let \(\rho_1=\binom N4/\binom{N-4}4\), \(\rho_2=\binom N4/\binom{N-8}4\) and
\[
\beta={m\choose2}\rho_1,\quad \gamma=4\theta\beta,\quad
\kappa={m\choose3}\rho_1\rho_2.
\]
For a numerical cutoff \(d\in(0,1)\), assume
\[
 A\ge a\gamma d,\qquad A d^{3/4}\ge a,\qquad
 (A+V)d^{3/4}+W d^{1/2}\ge a+b, \tag{2}
\]
and the following polynomials are nonnegative on \(0\le x\le d^{1/4}\):
\[
\begin{aligned}
P_1(x)&=A-amx-a\gamma x^4+a\beta x^5-a\kappa x^9,\\
P_2(x)&=W+Vx-bmx^2-b\gamma x^5+b\beta x^6-b\kappa x^{10},\\
P_3(x)&=1-(m+\gamma b/V)x^4+\gamma W x^6/V+\beta x^8-\kappa x^{12}.
\end{aligned}\tag{3}
\]
Under (1)–(3), the star bound follows. All the stated numerical examples use \(d=1/(m-5)\); no assumption on \(d\) of this form is made in the proof.

## 2. The Hall shell, including overlaps

Sample an ordered list of pairwise disjoint 4-sets \(X_1,\ldots,X_m\) uniformly from \([n]\setminus T\). The singleton board has \(R\) rows and \(m\) columns; \((v,j)\) is a one if \(\{v\}\cup X_j\) is an edge. Let \(D\) be the number of zeros. The board cannot have a matching saturating the columns. A deficient \(q\)-set leaves \(q(m+3-q)\) zeros, so \(D\ge R\). A \(P\)-completion at column \(j\), \(P\subset T, |P|=2\) or 3, means the other \(m-1\) columns have an SDR after removing \(P\). It forces all \(P\cup Y\), \(Y\subset X_j\), \(|Y|=5-|P|\), to be absent. A forced absence via two replacement edges will also be valid for every such \(Y\) at the indicated column.

A triple \(Y\) outside \(T\) is **heavy** if at least \(K\) row pairs give an absent edge, **full** if all \(B\) do. A pair \(Z\) outside \(T\) is **fully triple-blocked** if all \(J\) row triples give an absent edge. Write \(H,H_f,H_3\) for these three sets of shadows. Let \(Z_2\) consist of 4-sets whose triple shadows all lie in \(H\). Let \(Z_3\) consist of 4-sets whose triple shadows all lie in \(H_f\) and whose pair shadows all lie in \(H_3\). Thus \(Z_3\subseteq Z_2\).

**Low shell \(D\le2m\).** Only \(q=1\) is possible; omit its empty column \(j\). There are at most \(m-2\) zeros in the remaining columns. With any pair or triple of rows deleted, at least \(m-1\) rows remain; a square \((m-1)\times(m-1)\) matrix would need at least \(m-1\) zeros to obstruct an SDR. Thus every pair and triple at \(j\) is absent as above. In particular \(X_j\in Z_3\).

**Intermediate and tight shell \(D\le3m+2\).** A deficient set has \(q=1,2,3\) or \(m\): for \(4\le q\le m-1\), its zero count is at least \(4(m-1)>3m+2\). Treat two empty columns first, then take any remaining deficient set; each subcase verifies the claimed dichotomy independently even when Hall obstructions overlap.

*Exactly two empty columns.* A third would cost \(3(m+2)>3m+2\). The other \(m-2\) columns have at most \(m-2\) zeros. After removing any four rows the square of size \(m-2\) has an SDR unless all \(m-2\) zeros remain aligned in one row or column; indeed the square Hall minimum is its size, attained only by a singleton column obstruction or an entirely missing row. Let \(\mathcal A,\mathcal B\) be the unions of supported row pairs over all triple shadows of the two empty stems. For \(P\in\mathcal A,Q\in\mathcal B\) disjoint, an SDR on \(T\setminus(P\cup Q)\) would give an \(m\)-matching using the two pair edges. If all four-row deletions work, the two support families are cross-intersecting. An empty support family already gives a stem in \(Z_2\); if both are nonempty, each is confined to pairs meeting a fixed pair from the other, so at most \(2R-3\) supports, giving at least \(B-(2R-3)={m\choose2}\) missing pairs on every shadow. At the aligned-column exception, the only forbidden four-row deletion is exactly that column's four permitted rows. Once a pair in one family is fixed, the other family has at most one extra disjoint partner, so still some stem lies in \(Z_2\), by the choice \(K={m\choose2}-1\). At the aligned-row exception there is one row \(v\) whose removal makes every four-row deletion containing \(v\) work. If either support family has a pair containing \(v\), the other family is again confined to pairs meeting this fixed pair, giving \(Z_2\). If neither does, each empty column forces \(R-1\) absent pairs. Here \(D=2R+(m-2)=3m+2\), and \(D+2(R-1)\theta\ge L_0\) by (1). This final case will not need a \(Z_2\) stem.

*Hall \(q=m\).* There are three globally dead rows and at most two zeros elsewhere. At every column, all three pairs within the dead triple, and the dead triple itself, have completions (use at least \(m-1\) active rows for \(m-1\) stems). These give \(3m\) pair incidences and \(m\) triple incidences, with \(D\ge3m\).

*Hall \(q=3\).* The three special columns are supported in two rows. Of that \(3\times2\) subboard at least four entries are one, so leave two columns with an SDR in the two rows and omit the third. The outside \(m-3\) columns have at most two zeros in total. Every row pair avoiding the two distinguished rows then has a completion at the omitted column, by matching the remaining \(m-3\) columns in \(m-2\) rows. There are \(\binom m2\) such pair completions, so the omitted stem lies in \(Z_2\).

*Hall \(q=2\), but not two empties.* Keep one special column with its one possible row \(v\); omit the other special column. Outside these two there are at most \(m\) zeros. Try row pairs \(P\) avoiding \(v\); after assigning \(v\) the remaining board has \(m-1\) rows and \(m-2\) columns. Any Hall obstruction of at least two columns would use at least \(2(m-2)>m\) zeros. Thus failure requires an outside column whose support in \(T\setminus\{v\}\) is contained in \(P\). This support cannot be empty (it would cost \(m+1\) zeros); at most one such column has support of size at most two (each would cost at least \(m-1\) zeros). It excludes at most \(m\) pairs not using \(v\). At least \(\binom{m+1}{2}-m=\binom m2\) pairs have completions, so the omitted stem lies in \(Z_2\).

*One empty column \(j\), no two dead rows in the remaining board.* Remove \(j\). The remaining \(m-1\) nonempty columns have at most \(2m\) zeros. In an \(m\times(m-1)\) board obtained by removing a pair \(P\), only \(q'=1,2,m-1\) are possible deficiencies: for \(3\le q'\le m-2\) the zero budget is at least \(3(m-2)>2m\). Deficiency \(m-1\) means that two rows in the remainder are dead, which by hypothesis is impossible. If no \(q'=2\) is possible for any \(P\), the \(q'=1\) failures come from a singleton support, excluding \(R-1\) pairs, or at most two supports of size two, excluding at most two pairs. A singleton costs \(m+1\) zeros and precludes another support of size at most two. If \(q'=2\) is possible somewhere, two original columns have support union \(S\) of size at most three; at most two columns have support size at most three since another would make \(3(m-1)>2m\) zeros. The union has size at least two (two singleton supports alone cost \(2m+2\)). If \(|S|=2\), the two supports must both be \(S\), using all \(2m\) zeros, and every failure pair meets \(S\), at most \(2R-3\). If \(|S|=3\), at most three \(q'=2\) failure pairs occur (pairs contained in \(S\)); \(q'=1\) failures come only from the two columns in question and cost at most \(R\) possible pairs (at most one singleton and one other size-two support, or at most two size-two supports). The total \(R+3\le2R-3\), since \(R\ge9\). Thus in all cases at least \(B-(2R-3)=\binom m2\) pairs complete at \(j\), and \(X_j\in Z_2\).

*One empty column \(j\), and two dead rows on the other columns.* Let \(Q\) be their pair. There cannot be three dead rows under \(D\le3m+2\). There are at most two additional zeros in the \(m\) active rows, and \(D\ge R+2(m-1)=3m\). At \(j\), all \(2R-3=2m+1\) pairs meeting \(Q\) and all \(m\) triples containing \(Q\) have completions, by the small additional zero budget. If the empty stem has no supported pair over any of its triple shadows, it lies in \(Z_2\). Otherwise fix a supported pair edge \(P\cup Y\) there; \(P\) avoids \(Q\). For any other column \(l\), any prospective edge \(Q\cup Y_l\) (with \(Y_l\subset X_l\) of size three) would be disjoint from the fixed edge and an SDR of the other \(m-2\) columns in the \(m-2\) active rows avoiding \(P\), using again at most two zeros. This is impossible. These \(m-1\) further forced pair absences bring the count to \(3m\); the \(m\) triple absences at \(j\) remain.

In summary, any list with no stem in \(Z_2\) and with \(D\le3m+2\) satisfies \(D+\theta(\text{forced pair incidences})+\phi(\text{forced triple incidences})\ge L_0\). The chosen pair incidences number at most \(c=2m+1\) at any column, and triple incidences at most \(m\) there. These incidences are sustained for all shadows in their respective columns. If \(D\ge3m+3\), inequality (1) alone pays \(L_0\).

## 3. Averaging with two severities

Write \(h,h_f,h_3\) for the relative densities of \(H,H_f,H_3\) in their shadow layers, and \(\delta_2,\delta_3\) for the densities of \(Z_2,Z_3\) in the 4-layer. For each chosen stem \(X_j\), sample independently and uniformly one triple shadow \(Y_j\) and one pair shadow \(W_j\) (these symbols \(W_j\) are subsets, not the coefficient \(W\)). Let \(Q_2\) count absent pair incidences on triple shadows outside \(H\), and \(Q_3\) count absent triple incidences on pair shadows outside \(H_3\). Call \(J_2,J_3\) the number of sampled shadows in \(H,H_3\), respectively. Let \(\mathcal B_i\) be the event that a stem lies in \(Z_i\). The witness classification and the large-\(D\) slack give
\[
D+\theta Q_2+\phi Q_3\ge
 L_0-(L_0-L_1)1_{\mathcal B_2}-(L_1-R)1_{\mathcal B_3}
      -\theta c J_2-\phi m J_3. \tag{4}
\]
Indeed if neither event happens, removing heavy pair slots and fully triple-blocked slots from our chosen incidences discards at most \(cJ_2\) and \(mJ_3\). If \(\mathcal B_2\) but not \(\mathcal B_3\) happens, the low shell cannot occur, so \(D\ge L_1\). If \(\mathcal B_3\) happens both do and \(D\ge R\).

Each \(X_j,Y_j,W_j\) is separately uniform on its layer. The mean of \(D\) is \(mG_1/C_1\); the two incidence means count \(mG_i/C_i\) less the contribution from discarded shadow slots. Each heavy triple shadow contributes at least \(K\) pair incidences, each full shadow an additional \(B-K\); each fully triple-blocked pair shadow contributes \(J\) triple incidences. Add these back and substitute \(\mathbb E J_2=mh, \mathbb E J_3=mh_3\) into (4) to get
\[
\frac{G_1+G_2+G_3}{C_1}\ \ge\ 
3+3\theta+\phi + A h+V h_f+W h_3 -a\Pr(\mathcal B_2)-b\Pr(\mathcal B_3).
\tag{5}
\]

By the Lovász continuous form of Kruskal–Katona, \(h\ge\delta_2^{3/4}\), \(h_f\ge\delta_3^{3/4}\), \(h_3\ge\delta_3^{1/2}\). For clarity, for a nonempty 4-family of size \(\binom{x}{4}\), its shadows at levels \(j=3,2\) have size at least \(\binom{x}{j}\) (iterate the lower-shadow assertion for \(j=2\)). Comparing the decreasing ratios \((x-i)/(N-i)\) in the normalized binomial products yields these power inequalities. Empty families satisfy the same statements.

A union bound alone on a \(Z_i\) event would lose too much near the benchmark. For a 4-set family \(Z\) of density \(\delta\) whose triple shadow is contained in a family of density \(h_0\), the number of members through any one vertex is at most \(h_0 C_2\), by deleting that vertex injectively. Conditional on a fixed \(X\in Z\), the number of members of \(Z\) disjoint from it is at least \(\delta C_1-4h_0C_2\). Thus the pair-event sum for the sampled list is at least \(\beta\delta^2-\gamma\delta h_0\); this bound is valid even when its right side is negative. The triple-event sum is at most \(\kappa\delta^3\), since after up to two stems the pool has \(\binom{N-4}{4}\) or \(\binom{N-8}{4}\) candidates and at most \(|Z|\) in the family. For \(u\ge1\) the sum \(u-\binom u2+\binom u3\) equals \(1+\binom{u-1}3\), and for \(u=0\) is zero. Taking expectations, the signed Bonferroni inequality therefore gives
\[
\Pr(\exists j:X_j\in Z)\le
\min\{1,m\delta,F(\delta,h_0)\},\qquad
F(\delta,h_0)=m\delta-\beta\delta^2+\gamma\delta h_0+\kappa\delta^3.
\tag{6}
\]
Apply (6) to \((Z_2,H)\) and \((Z_3,H_f)\).

If \(\delta_3\ge d\), then \(\delta_2\ge\delta_3\), so the shadow power bounds and the last inequality in (2) directly give \(A h+V h_f+W h_3\ge a+b\). Otherwise pay the two events separately. For the medium event, \(\delta_2\ge d\) is covered by \(A h\ge a\). For \(\delta_2<d\), its deficit satisfies \(A h-a F(\delta_2,h)\ge A x^3-aF(x^4,x^3)=x^3 P_1(x)\), where \(x=\delta_2^{1/4}\); the slope in \(h\) is nonnegative by (2). For the severe event with \(x=\delta_3^{1/4}\), if \(V h_f+W x^2\ge b\) use probability at most one. Otherwise \(x^3\le h_f\le h_*=(b-Wx^2)/V\). The affine function \(V h_f+W x^2-bF(x^4,h_f)\) is nonnegative at the first endpoint by \(x^2P_2(x)\) and at the second endpoint by \(bP_3(x)\); hence it is nonnegative throughout. This makes the final bracket in (5) nonnegative and proves the stated conditional star bound.

## 4. Exact checks, equality, and remaining scope

At \((r,m,n)=(5,41,224)\) we have \(R=43,N=181\), \(\theta=2/89,\phi=6/15931\), and \(d=1/36\). The rational bounds \(u=408249/10^6\ge d^{1/4}\), \(l_3=68041/10^6\le d^{3/4}\), \(l_2=83333/500000\le d^{1/2}\) give (2) by exact powers; all inequalities in (1) and (2) are strict. The respective degrees for (3) are \(9,10,12\). For a power polynomial \(\sum_i a_i x^i\) of degree \(t\), its Bernstein coefficient \(b_k\) on \([0,u]\) is
\[
 b_k=\sum_{i\le k} a_i u^i\frac{\binom{k}{i}}{\binom{t}{i}}.
\]
The expansion is \(\sum_k b_k\binom tk(x/u)^k(1-x/u)^{t-k}\): for one term of index \(i\), the product of binomial coefficients simplifies to \(\binom{t-i}{k-i}\), and the binomial theorem gives \((x/u)^i\). All 34 coefficients here are strictly positive as exact rationals; thus all three polynomials are strictly positive on the stated interval. The exact coefficient signs, (1)–(2), two Hall quadratic inequalities, the Bonferroni sign and the benchmark counts are independently checked by Lean 4.33.1 with trust level 0. The full Hall/KK/probability argument is written mathematics, not formalized in Lean. Python's exact certificate also proves the conditional gate for \(n=211,\ldots,224\) with \(m=41\), and at each rank-five first crossover \(41\le m\le300\) (260/260), with the official inequality checked there. Failure of this numerical certificate at other parameters asserts nothing about those parameters.

The benchmark star size is 2,829,198,008, greater than clique size 2,802,350,040; at \(n=223\) the star size was 2,774,119,998. Strictness above forces \(\delta_2=\delta_3=0\) at equality: if \(\delta_3\ge d\) the joint payment is strict; otherwise whenever \(\delta_2>0\) the medium payment is strict by the middle gate of (2) or \(x^3P_1(x)>0\). Equation (5) then forces \(h=h_f=h_3=0\), since \(A,V,W>0\). In (4) every list now has \(D\ge3m\) and equality in the global mean forces \(D=3m\) on every list: larger \(D\) gives strict slack in the full \(3m\)-pair/\(m\)-triple cases, in the exceptional two-empty aligned-row case by (1), and for \(D\ge3m+3\) by (1). Here \(N\ge4m+1\). Two 4-stems differing in one vertex admit \(m-1\) common disjoint supplementary stems, so their zero counts agree. Consequently all singleton columns have the same zero count, which equals three. The only possible Hall obstruction in a list is now \(q=m\) (each column has \(m-1>2\) allowed rows), giving a common zero triple across that list. The same supplementary-list exchange makes this zero triple global. Every pair or triple using only its vertices gives absent edges when combined with any outside shadow: extend the shadow to a 4-stem, and use the other \(m-1\) disjoint stems with the \(m-1\) good rows. Singletons using a bad row and edges disjoint from \(T\) are absent already. Therefore equality makes \(\mathcal F\) a full star on the \(m-1\) good rows.

The extra cover layer is genuine: for \(m=41,n=224\), take the family of all 5-sets meeting 39 hub vertices, plus all 5-sets in a fixed nonhub set of size 8. It has matching number exactly 40 and cover number exactly \(39+4=43\): any cover of size at most 43 has to include all hubs, and four vertices are necessary and sufficient for \(K_8^{(5)}\). A remaining obstruction with cover number 44 is 39 disjoint 5-edges plus a disjoint \(K_9^{(5)}\), giving matching 40 and cover 44, with isolates to pad to 224. This is not a violating family, but explains why the matching hypothesis does not cap the cover by 43.

Comparison: the previous cover-two theorem checked \(m=41,n=209,\ldots,248\) and all 260 first crossovers with cover at most 42; this is a larger-cover result, not an enlargement of that theorem's \(n\)-window. The separate low-end board-charge stage is unconditional clique-side at \(m=41,n=206,\ldots,209\). Earlier unconditional star-cutoff work moved 278 to 264 at \(r=5,m=41\); the new number 224 must **not** replace that unconditional cutoff. Nothing here establishes an official-submit-ready proof of H2.
