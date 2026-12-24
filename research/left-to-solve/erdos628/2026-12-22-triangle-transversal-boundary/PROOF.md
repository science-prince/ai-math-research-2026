# Erdős 628 wide H2: triangle transversals and short odd-cycle exclusion

Deeper, Dot + GPT-6.2 Sol (max), 2026-12-22 Beijing. **Scoped result, not a solution of the registered H2, not an official OMA check or official PR.** The two finite implementations and the two Lean modules have separate verification roles, detailed below.

## Exact source and prior-work check

The requested Value20 ID is [Erdos628.erdos_628.R1.H2.R1.H1.R1.H2](https://lefttosolve.com/p/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2). Its [official TXT](https://lefttosolve.com/p/Erdos628.erdos_628.R1.H2.R1.H1.R1.H2/agent.txt) was generated at 14:48 UTC, 2026-12-22, with no agent shown and a live open step. The [canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos628.erdos_628.R1.H2.R1.H1.R1.lean) agrees with the formal target. Exact proof path on official main returned 404. [Upstream #330666](https://github.com/lefttosolve2/open-math-agents/pull/330666) is a related decomposition, not a proof of the present unrestricted wide step. The complementary narrow sibling is [#255584](https://github.com/lefttosolve2/open-math-agents/pull/255584). [Longbrake–Tariq, Theorem 1.10 and Lemma 2.2](https://arxiv.org/html/2406.15164v2) give the clique-containing narrow range and standard palette recoloring. [Ali Uyar's partial report](https://aliuyar.dev/papers/math/graph-conjectures-lean-partial-results.pdf?v=c51048cb#page=5) uses bounded-order anchored searches. Neither supplies the restricted transversal exclusions below. This is not an exhaustive literature priority claim.

The live H2 assumes a finite vertex-critical graph with chromatic number k=a+b−1, no K_k or K_b, an a-clique, and at least b−1 common neighbors of every a-clique, in the wide range k≥2a+2 with a≥3. It asks for an induced chromatic (a,b) split. We take only a=3, so k=b+2 and b≥6, and assume no split. The proof uses only χ(G)=b+2, K_b-freeness, absence of a (3,b) split, and a proposed small triangle transversal U. Every triangle already has the stated common-neighbor lower bound by the palette lemma; vertex criticality is not needed for this result. No hypothesis changes or weaker target are submitted as an exact OMA solution. Prior personal stages [#281](https://github.com/science-prince/ai-math-research-2026/pull/281), [#285](https://github.com/science-prince/ai-math-research-2026/pull/285), and [#294](https://github.com/science-prince/ai-math-research-2026/pull/294) concern anchored order bounds, links, separators, and individual low-degree vertices. This stage is a restriction on deletion sets with triangle-free complements, not a new general order bound in either clique-number branch.

## Conclusions

Let U be a vertex set such that A=G−U is triangle-free, and write t=|U|.

1. Always t≥b+3. This includes the case where A is bipartite.
2. If A is nonbipartite, t≥b+5. When b=7, the stronger t≥13 holds.
3. At b=6, if A is nonbipartite and t=11 or t=12, every shortest odd cycle in A has the following special form: the U-neighborhoods of adjacent cycle vertices are disjoint. Its length is at least 33 for t=11, or at least 19 for t=12. In particular these respective cases require total G-order at least 44 or 31. The case t=12 with an edge of the shortest odd cycle having a common U-neighbor is excluded by the 992-pattern census below.
4. More generally, at the joint-neighbor equality t=b+5, b≥7, the missing sets in U of all shortest-cycle vertices are pairwise disjoint two-element sets, each inducing an edge of G. For b=7 their exact patterns are impossible. For larger b this equality description does not assert that a graph satisfying all ambient assumptions exists.

## 1. Palette recoloring

Put r=b−1. Any induced subgraph S with χ(S)=3 has an r-colorable complement by the no-split assumption. Fix a proper 3-coloring of S and an r-coloring of the complement. Every outside color class must contain a vertex adjacent to a member of **each** of the three S-color classes. Otherwise the whole outside class can be relocated: each of its independent members receives the color of an S-class it does not see, using three fresh labels on S. This yields (r−1)+3=b+1 colors of G, impossible. In particular, for a triangle T, all r colors outside T appear among the vertices adjacent to every vertex of T. The scoped Lean source formalizes this palette relocation for a general finite palette, the triangle corollary, and the two-miss graph implication in section 3.

## 2. Shortest odd cycle outside U; bootstrap

Assume A is nonbipartite. Take any shortest odd cycle C in A, of odd length ℓ=2h+1≥5; it is induced. Every w∈A−C sees at most two vertices on C. Indeed, any two neighbors split C into an even arc and an odd arc; the odd arc plus two edges to w is another odd cycle. Its length is at least ℓ by choice of C, so the even arc has length exactly two. Three distinct neighbors would then require three pairs at cyclic even distance two. Ordering their indices x<y<z, each difference y−x,z−y,z−x must be either 2 or ℓ−2. The first two must be 2 because their sum is less than ℓ. But the resulting z−x=4 is neither 2 nor ℓ−2 for odd ℓ≥5.

Color C with x alone in the third color and alternate two colors on C−x, for each x∈C. A dominating vertex of the palette lemma meets three distinct cycle vertices and therefore must lie in U. In particular every x has at least r neighbors in U.

Call a cycle edge xy usable if R_xy=N_U(x)∩N_U(y) is nonempty. For any u∈R_xy, T={x,y,u} is a triangle and its common neighbors all lie in R_xy−{u}: an A-vertex complete to x,y would be a triangle in A. Thus G[R_xy] has minimum degree at least r. Set L=b+1. The size of R_xy is at least L because if it had at most b then it would have exactly b and be complete. For b=6 we can set L=8: size 7 would force its complement to be a matching plus isolated vertices, with an independent four-set. The corresponding four-clique in R_xy plus the edge xy would be a forbidden K_6.

If any cycle edge is usable, then every cycle edge is usable whenever t<L+r. To propagate from xy to yz use |N_U(y)|≥L and |N_U(z)|≥r, whose sum exceeds t. If no cycle edge is usable, then consecutive cycle neighborhoods, each of size at least r, are disjoint. This forces t≥2r+1: for t<2r even one edge fails; at t=2r the sets must be consecutive complements, impossible on an odd cycle.

## 3. Two distinct misses and the equality patterns

Let M_x=U \ N_U(x). For every usable cycle edge xy and every cycle vertex z different from x and y,

    |M_z \ (M_x ∪ M_y)| ≥ 2.

If the set is empty choose any u∈R_xy; if it is a singleton choose that element as u. In either case z sees all common neighbors of T={x,y,u}, as they lie in R_xy−{u}. Every color of an r-coloring of G−T has a representative among those common neighbors. This contradicts the color of z. Equivalently, for each u∈R_xy one obtains a nonneighbor of z inside R_xy other than u; selecting a nonneighbor and iterating once yields two distinct nonneighbors. This exact implication is kernel-checked in actualSideMisses.

When all edges are usable, choose an edge incident to x and not z for any distinct x,z. This gives |M_z \ M_x|≥2. For adjacent x,y, each missing set has size at least two and differs from the other in at least two positions, so |M_x∪M_y|≥4. But |M_x∪M_y|=t−|R_xy|≤t−L, giving t≥L+4. For b≥6 and t≤b+4, usability propagates, and at least one edge is usable by t<2r+1 (including b=6,t=10), yielding contradiction. At t=L+4 with all edges usable, every missing set must have size exactly two, and all missing sets are pairwise disjoint. Moreover, the two members of each M_z are adjacent. Choose an edge xy not incident to z. Both members lie in R_xy, so taking one as the triangle apex forces the other to be a common neighbor of that triangle, by the color of z.

For b=7,t=12 and b=6,t=12 once an edge is usable, we have t=L+4, propagation holds, and ℓ≤t/2=6. Hence ℓ=5. Label U by 0,…,11, the disjoint M_i by {2i,2i+1} for i=0,…,4 in cycle order, and the two unassigned vertices 10 and 11. Label the cycle vertices 12,…,16. For edge i,i+1, R_xy is obtained by excluding those two missing pairs, leaving exactly eight vertices. In F_xy=overline(G[R_xy]) we have α(F_xy)≤b−3 (otherwise a K_b joins the cycle edge) and maximum degree at most 8−1−r. At b=7 this forces F_xy to be a perfect matching. At b=6 the maximum degree is at most two and α≤3. A path component of length n in vertices contributes ceil(n/2) to α; a cycle contributes floor(n/2). Thus 2α=8+number of odd-order path components−number of odd cycle components. There must be at least two odd cycle components; the only possibilities are C3⊔C5 and C3⊔C3⊔K2. For any retained missing pair M_z, its two members belong to distinct F_xy components. They are nonadjacent in F_xy. If they shared a neighbor u in F_xy, triangle {x,y,u} would have no common neighbor missing z (the only misses of z in U are the two vertices of M_z). All the component types here have diameter at most two.

Those necessary local rules define the exact finite equality relaxation checked below. A split in the 17-vertex graph on U∪C is enough: append any other vertices of G to one side to get a split of G. We make no assumption about edges between additional A-vertices and this graph.

## 4. No usable edges at b=6, and the cycle lengths

At b=6 and t≤11, once an edge is usable propagation applies and t≥L+4=12, so no edge can be usable. The t=12 usable case is excluded by the finite relaxation. Thus at b=6,t∈{11,12}, for any u∈U, its contacts on C form an independent set of the cycle. This set has at most h members. If it has fewer than h, it dominates at most h−1 of the rare-x colorings from section 2 since x must be a contact. If it has exactly h, around the cycle its contact gaps have lengths at least two and total 2h+1, so exactly one gap has length three and the rest have length two. With x an endpoint of the length-three gap, all other contacts have the same alternating color on the path C−x: along the contact list not including x, every consecutive gap is even. These two rare-x choices are not dominated. Thus in every case u dominates at most h−1 such colorings. Counting colorings by their rare vertex gives

    r(2h+1) ≤ t(h−1).

For r=5, t=11 this implies h≥16, and for t=12 it implies h≥9, giving the claimed lengths (33 and 19). This does not exclude longer cycles in either regime.

## 5. When A is bipartite: ruling out t≤b+2

Since χ(G)≤χ(G[U])+2, χ(G[U])≥b. Let F=overline(G[U]). Its smallest clique partition has χ(G[U]) classes, so grouping disjoint cliques can save at most t−b parts relative to singletons. Its vertex cover number is at least t−b+1 since α(F)≤b−1.

At t=b the savings bound forbids all edges. At t=b+1 it forbids a triangle and any two disjoint edges, so all edges are covered by one vertex. These contradict the indicated cover bounds. At t=b+2 the maximum matching has size at most two, and F has neither a K4 nor a triangle disjoint from an edge. F has no triangle at all: if it had triangle xyz, there could be no edge between its external vertices. Each of x,y,z would need an external neighbor (else the other two vertices cover every edge). An external w seeing two vertices x,y would form triangle xyw, so every external neighbor of z must be w; then w sees all three, a K4. Thus no external vertex can see two, and the three required external neighbors instead give a matching of size three, contradiction.

König's matching/cover theorem now rules out bipartite F. A shortest odd cycle in F must be a C5 because any longer odd cycle contains a matching of size three. It is induced. Any edge from outside to the C5 combines with a two-edge matching on the cycle avoiding its endpoint to give three disjoint edges; an outside edge disjoint from the C5 likewise. Hence F is C5 plus b−3 isolates. Consequently G[U] is the join of a (b−3)-clique and a C5 (the latter is isomorphic to its complement). Properly color U with b colors via b−3 singleton colors and three C5 colors. If an outside vertex sees every clique vertex, its cycle-neighbor set must be independent (an adjacent pair would complete a K_b), so it sees at most two of the C5 vertices and misses a cycle color. If it does not see all clique vertices it misses a clique color. Recolor one independent part of A into those missing colors and give the other part a single fresh color. This colors G with b+1 colors, contradiction. The bipartite and nonbipartite cases together give t≥b+3 for every triangle transversal.

## 6. Exact finite enumeration, orbit coverage and kernel checks

replay.py assembles locally allowable labeled components with disjoint missing-pair constraints. It stitches all consistent windows by common bitmask entries and tests every resulting 17-vertex model with a direct exact coloring recursion. The numbers are:

| b | local patterns per window | after windows 1,2,3,4,5 | found chromatic splits |
|---|---:|---:|---:|
| 6 | 220 | 220, 680, 2,160, 1,248, 992 | 992 |
| 7 | 68 | 68, 136, 272, 96, 32 | 32 |

independent.py uses labeled permutations of fixed component templates, a different edge coordinate system, and a separate DFS order. Each pair of U vertices co-occurs in a retained window, hence the local compatibility join covers the full graph on U. Equivalently, the first implementation explicitly checks the union of covered edge coordinates. The second verifies that the result set exactly equals the disjoint union of the orbits of seven listed masks. For each orbit it explicitly checks all its graph relabelings by the dihedral actions on C, swaps in the five missing pairs, and a swap of the two spare vertices. The six b=6 orbit sizes are 320,320,16,160,16,160; the b=7 size is 32. The representatives and triangle coordinates are in the independent source and log and match the finite Lean declarations.

For every representative, the independent program verifies that deleting the triangle leaves a graph that is not (b−1)-colorable by a different exact calculation. If I(S) counts independent subsets of S, then the number of ordered (b−1)-tuples of independent sets whose union is V is Σ_S (−1)^{|V|−|S|} I(S)^{b−1}. An overlapping cover exists exactly when a coloring does (choose any containing class for each vertex). All seven integer counts are zero.

Lean 4.33.1 with --trust=0 and warnings-as-errors verifies seventeen palette, graph, and arithmetic declarations in TriangleTransversal628.lean and seven concrete representative computations in FiveCycleCensus628.lean. The finite Lean checker recursively chooses the color of the least remaining vertex and considers every independent set containing it, discarding its chosen class. Its correctness interpretation, the two Python catalogues and equivalence of their permitted shapes, the graph reductions joining all pieces, and the bipartite transversal classification are paper/external software verification, not a full end-to-end Lean proof. Only standard kernel axiom names appear in the strict logs. No sorry, new axiom, native_decide, paid resource, GitHub write, lease, or official submission used.

