# Royle six-colouring: the complete total-deficit-two case

**Research-stage result for N85 / MO143656.** The [original question](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques) asks whether the line graph of a simple, 4-regular, 3-partite, 3-uniform hypergraph always admits six colours. We work within the matching-pair [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/409543) of the [LeftToSolve target](https://lefttosolve.com/p/mo-143656), and do not re-claim that reduction or its already proved small step. **Stage 32 now closes every case with optimal total deficit exactly two** (all four values of the secondary minimum \(Z\)); see §6. This record still does **not** prove [R3.H2](https://lefttosolve.com/p/mo-143656.R3.H2), does not settle the main problem, and was not submitted to the official repository.

A [2027-01-02 supplement](HEAVY_BLOCKS_AND_CHAIN.md) gives an all-deficit sufficient criterion and a connected family of exact optimal deficit `4t`. It does not settle arbitrary larger deficits.

## 1. An optimality order and a two-coordinate swap

Let \(M,N\) be disjoint hyperedge matchings. Maximize \(|M|+|N|\), and among the maximizers minimize the number \(Z\) of hypergraph vertices covered by neither. Write the matching deficits \(\delta_M=k-|M|\), \(\delta_N=k-|N|\), \(d=\delta_M+\delta_N\). Each original fibre has four edges; a label has residual fibre size \(2+e\), where \(e\in\{0,1,2\}\) counts the two matchings that miss it. If \(Z_P\) labels in part \(P\) are missed by both, the number of labels missed by \(N\) but covered by \(M\) in \(P\) is \(s_N(P)=\delta_N-Z_P\), and vice versa. Each part has total \(e\) equal to \(d\).

Fix a residual codegree \(t\) of two labels \(a,b\) in different parts \(A,B\), both missed by \(M\). The \(t\) corresponding edges have distinct third labels \(w\), since the triples are simple. Every such \(w\) is covered by \(M\): otherwise one can add the edge and improve the primary objective. Swap the \(M\)-edge at \(w\) for \(abw\). If \(r\) of \(a,b\) were also missed by \(N\), \(r\) double omissions disappear. Any new double omission must be one of the displaced mate's two labels in \(A,B\), formerly covered by \(M\) and missed by \(N\). Distinct \(w\)'s give disjoint original mates. Minimality of \(Z\) therefore gives:

* If \(r=2\), then \(t\le\min(s_N(A),s_N(B))\). The symmetric bound using \(M\) also applies.
* If \(r=1\), then \(t\le s_N(A)+s_N(B)\).

A pair of double omissions of residual codegree \(t\) consequently forces \(\delta_M,\delta_N\ge t+1\). In particular, when \(d=2\) and there is any double omission, each matching misses exactly one label in each part. Thus no residual edge may contain two double omissions. A pair consisting of a double omission and a single omission has residual codegree at most one: swap in the matching that misses both endpoints and apply the second bound.

## 2. Which residual large cliques survive?

Consider at least five pairwise intersecting distinct triples. If every pair shares at least two labels, they all share the same fixed two labels: take two triples differing in one coordinate, and any triple sharing two with both must include the other two. That would allow at most four triples. Thus take a pair \((a,b,c),(a,d,e)\) sharing exactly \(a\). A triple outside the \(a\)-fibre has one of the fixed pairs \((b,e)\) or \((d,c)\). If both outside types occur then their first coordinates must agree, leaving at most one outside triple of each type, and every \(a\)-fibre triple must be one of the original two. This contradicts five triples. For the sole outside pair, name its centres \(a,b,e\). The clique then has:

* \(t\) outside triples containing \(b,e\) but not \(a\);
* \(p\) triples containing \(a,b\) but not \(e\);
* \(q\) triples containing \(a,e\) but not \(b\);
* \(r\in\{0,1\}\) central triples \((a,b,e)\).

Here \(p,q,t\ge1\), and the three centre multiplicities \(p+q+r,\ p+t+r,\ q+t+r\) are each at most four. For a six-clique the only possibility is \(p=q=t=2,\ r=0\), so all three centres are double omissions with codegree at least two. The swap bound rules out a residual \(K_6\) when \(d\le5\).

For a five-clique the intrinsic centre-degree multiset is \((2,4,4), (3,3,4)\) or \((3,4,4)\). In both cases with two degree-four centres, that pair has codegree at least three. Thus \(d\le5\) leaves only the \((3,3,4)\) type. Its degree-four centre has codegree two with each other centre. If one of the latter has degree four after adding outside edges, the double-double bound already fails, so both are single omissions. When \(d=2\), the double-single bound also fails. Therefore the optimally chosen residual is always **\(K_5\)-free for deficit two**.

Ordinary maximum-total selection alone does not suffice: the explicit 16-edge example below has deficit two but some such residuals contain \(K_6\). The secondary objective is essential to the argument.

## 3. Two deficit-two branches are four-colourable

An edge touching no residual fibre of size at least three has at most three neighbours in the residual line graph. Remove all such edges and colour the remaining core. Any colouring then extends greedily to the removed edges. Colour the two stored matchings with two additional colours.

### Three double omissions: a paper proof

There is one double omission in each part and there are no single omissions. By the swap lemma, no residual triple contains two of these labels. The retained core is three disjoint cliques of size four (one for each double omission). Between any pair of cliques, adjacency is only through a low fibre in the remaining coordinate, so the between-clique edges form a matching. Colour the first clique with four different colours. The second can inject four colours, avoiding its at most one matching neighbour at each vertex; one specific colour is forbidden at at most one vertex, so Hall holds. In the third each list has size at least two, and any specific colour is forbidden at at most two vertices by the two matchings. All subfamilies of size at least three collectively have the full palette, so Hall holds. This proves four colours on the core.

### Two double omissions: paper reduction plus an exact small audit

Name the disjoint degree-four cliques \(A,B\) for the double omissions. The third part has two degree-three fibres \(C,D\), each missed by one of the matchings. A degree-four clique intersects each of \(C,D\) in at most one vertex; call an intersection vertex a *door*. The two three-cliques are disjoint. Between \(C\) and \(D\) there are two possible coordinate matchings, one for the \(A\)-part and one for the \(B\)-part. If the corresponding doors occur at both ends, that coordinate matches exactly those doors; otherwise a door cannot be matched across that coordinate to a non-door. Between the non-door vertices of \(A\) and \(B\) there is a matching through low labels of the third coordinate. There are no \(A\)–\(B\) edges incident with a door except an edge already supplied by a common \(C\) or \(D\). A non-door of \(A\) sees at most one free vertex of \(C\cup D\) through its low label from the \(B\)-part. That free vertex is not already matched across \(C,D\) in that coordinate. The analogous statement holds for \(B\). These matching conditions may overestimate the possibilities; for example, a low label already used twice *inside* \(C\) still cannot be used elsewhere in an actual hypergraph, but our enumeration need not impose that additional restriction.

If one of \(A,B\) has no doors, name it \(B\), and colour \(C\cup D\) first. Its cross-edge set is a union of two matchings, so the bipartite complement between the two three-cliques has minimum degree one. If \(A\) has two doors and its two non-doors have distinct free neighbours across \(C,D\), optionally impose an additional inequality between those two free neighbours. This removes at most one edge of the bipartite complement. Each side still has at least two active vertices, so that complement has a matching of size two: a nonempty bipartite graph with matching number one is a star. Pair the matching endpoints into shared colours and give the other two vertices separate colours. The available palette on \(A\) excludes its already coloured doors. Each non-door then has at most one additional forbidden colour. For at least three non-doors, no specific colour can be forbidden at all of them, since it occurs at most twice in \(C\cup D\) and the cross edges are a matching. For two non-doors, the optional inequality gives the same conclusion. Hence \(A\) is colourable. Each \(B\) vertex sees at most one \(A\)-vertex and at most one \(C\cup D\) vertex. Each colour is forbidden at most three times in \(B\), and for three \(B\) vertices to all forbid the same two colours would require at least three incidences of those two colours in the \(A\) matching, where at most two such incidences exist. This gives Hall on \(B\).

It remains that both \(A,B\) have at least one door. Encode the subset of \(C,D\) touched by each as a nonzero two-bit mask. Swapping \(A,B\) and swapping \(C,D\) leaves the four cases \((1,1),(1,2),(3,1),(3,3)\). Enumerate all allowed partial coordinate matchings between \(C,D\) as above, and then take **maximal-size** matchings on the remaining sockets for the connections from \(A\) and \(B\) and between their non-doors. This is without loss for a sufficient check: on each fixed complete bipartite pair of still available sets, an actual partial matching can be extended to a largest matching, adding only adjacencies in a supergraph. Thus every actual core is covered without needing to reconstruct a hypergraph from the supergraph.

The four enumerated families have 36,504, 32,856, 4,992 and 242 labelled graphs respectively: **74,594 in total**. Every graph admits four colours. The Node program fixes \(A\)'s four colours and searches; the independent Python program instead fixes \(B\), enumerates \(A\)'s permutations, then searches the remaining vertices. Both programs check each returned colouring against the actual edges. The independent run finished EXIT 0 in 2.459 seconds. These two branches prove six colours for deficit two **when the secondary optimum \(Z\) is 2 or 3**. These two mechanisms do not directly handle \(Z=0,1\); those branches are covered by the separate finite reduction in §6.

## 4. A stronger size bound for a residual 5-critical graph

The [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/409543) bounds a minimum-degree-four residual obstruction by \(9d\) vertices. For a **5-critical** induced subgraph \(T\), let \(n=|T|\), let \(\ell_1\) be the number of fibre labels occurring exactly once on \(T\), let \(h_3,h_4\) count those occurring three and four times, and count \(Q\) pairs of vertices in \(T\) that share two coordinates. Distinct triples share at most two coordinates, so the exact count is
\[
 2E(T)=3n-\ell_1+3h_3+8h_4-2Q .
\]
The [Kostochka–Yancey bound](https://doi.org/10.1016/j.jctb.2014.05.002) says \(4E(T)\ge 9n-5\). It yields
\[
 3n\le5-2\ell_1+6h_3+16h_4-4Q
 \quad\text{and}\quad
 n\le6d+\left\lfloor\frac{4Z+5}{3}\right\rfloor\le8d+1 .
\]
For the last inequality one uses \(\binom{x}{2}\le x/2+3e/2+\mathbf1_{e=2}\) on \(0\le x\le2+e\), \(\sum e=3d\), and \(2Z\le3d\). In particular, for \(d=2,Z=0\), there are at most twelve critical vertices; the nominal bound thirteen would require all six heavy fibres to have size three on \(T\), after which parity in each part forces at least three singletons and contradicts the exact inequality. For \(Z=1\) at most fourteen: the nominal fifteen requires the degree-four label and all four degree-three labels to be full on \(T\), again forcing at least three singletons by parity. These size restrictions are the basis of the exhaustive small-core checks in §6.

A separate local restriction: no common neighbourhood of an adjacent pair in such a line graph contains an induced odd cycle of length at least five. If the pair shares two coordinates, its common neighbours lie in the union of those two cliques. If it shares one coordinate, use the same \(X,P,Q\) decomposition as above (common first-coordinate clique, two outside cliques). For any induced cycle of length at least five, each clique contributes at most two. Thus only length five could occur. Between \(P\) and \(Q\) edges form a matching, since their first labels are individually distinct; from \(X\) a vertex sees either all of \(P\) or none, and similarly for \(Q\). A two-vertex outside group has no neighbour in \(X\) on an induced cycle. Sizes \(2,2,1\) then either disconnect \(X\) or leave a vertex of a two-vertex outside group with degree one. This rules out the remaining length-five case, including the \(K_2\)-join-\(C_5\) obstruction.

## 5. Concrete selection example and reproduction

Take labels \(0,1,2,3\) in each part. On the nonzero labels, take the nine cyclic Latin triples and additionally \((3,3,3)\); add the six triples with two zeros and singleton nonzero label 1 or 2. There are sixteen distinct triples and every label has degree four. A perfect matching is impossible: each edge contains an even number of zeros, but a perfect matching would contain three zero occurrences in all. The positive witness has two disjoint size-three matchings, so \(d=2\) is achieved. The literal census finds 264 maximum-total pairs, three leaving a \(K_6\), 54 with maximum residual clique five, and 108 secondary-optimized pairs (\(Z=0\)), all four-colourable in this example. The example is not a counterexample to the original question.

```sh
node audit_deficit_two_doors.js
python3 verify_deficit_two_doors.py
node audit_parity_example.js
lean DeficitArithmetic.lean
```


## 6. Complete deficit two: all critical cores at \(Z=0,1\)

**Theorem.** A regular simple tripartite triple system of the type in the question is six-colourable whenever its maximum disjoint matching pair has total deficit exactly two. The \(Z=2,3\) branches are above. This section proves the other two by exhaustively discharging every eligible critical core. Nothing here proves that every instance has deficit at most two, or handles arbitrary larger deficits.

If the optimally chosen residual is not four-colourable, choose an induced vertex-minimal non-four-colourable graph \(T\). It is 5-chromatic, and removing any vertex leaves a four-colourable graph. The usual critical edge bound also applies to this choice: one can remove edges down to an edge-critical graph on the same vertex set (no vertex can be dropped because \(T-v\) was already four-colourable). We retain the actual induced \(T\) for the fibre and overlap counts. Its minimum degree is at least four and it contains no \(K_5\) by §2. Thus there are at least seven vertices: with five vertices, the only obstruction is \(K_5\); on six vertices, a two-edge matching in the complement gives a four-colouring, and if there are no disjoint complement edges the complement is a star (giving \(K_5\)) or a triangle (giving an independent triple and a four-colouring). At most four vertices is trivial.

A fibre is marked **heavy in \(T\)** only if its size *within \(T\)* is at least three. Every triple of \(T\) has at least one such label, since otherwise it has at most one neighbour per coordinate. When \(Z=0\), there are only size-three heavy fibres, at most two per part. Section 4 bounds \(|T|\) by twelve. When \(Z=1\), there is a single residual size-four fibre in its part and at most two residual size-three fibres in each other part. If \(T\) does not use four triples from the size-four fibre, it has only size-three heavy fibres, at most two per part, and the same all-three-fibre search applies; in fact the critical edge bound then gives \(|T|\le11\). If \(T\) does use four, the critical bound gives \(|T|\le14\).

For each permitted number of heavy fibres in each part, give them names 1 and 2 (only 1 is needed for the four-fibre part). Each graph vertex has a *signature* of three entries: its heavy-fibre name, or 0 if its coordinate in that part is low. The all-zero signature cannot occur. Distinct completely heavy triples have distinct signatures; a signature with a low coordinate may occur more than once. Enumerate all multiplicities for two- and three-heavy signatures subject to these restrictions and the heavy sizes; all one-heavy counts are then forced by those sizes. To avoid repeats it is safe to quotient by permuting equal-sized parts and by exchanging the two same-sized heavy labels in any part. The search therefore explicitly covers the isomorphism type of every possible heavy data set and makes no assumption about the missing-colour type of its heavy labels.

For each heavy structure, the vertices at low positions of any part are partitioned into singletons and pairs by a partial matching. Independently enumerate every such matching for each part, with no assumption of linearity (two triples may agree in two coordinates). Form the actual intersection graph. Reject a triple duplicate, any minimum degree below four, and any completion violating the necessary exact inequality
\[
 3|T|+2\ell_1+4Q\le5+6h_3+16h_4.
\]
A \(K_5\) cannot be present in the optimally chosen residual and is also excluded. The search checks a proper four-colouring of every remaining candidate, edge by edge. It does **not** rely on Gallai-tree pruning or on the random exploratory runs.

| Heavy data | Canonical signature trials | Graphs reaching literal check | Excluded because of \(K_5\) | Four-coloured |
| --- | ---: | ---: | ---: | ---: |
| Only heavy triples, at most two per part | 2,011 | 44,837 | 0 | 44,837 |
| One heavy quadruple, remaining heavy groups triples | 832 | 1,471,268 | 18 | 1,471,250 |

One implementation builds the low partitions by allowing a vertex to be unmatched or pairing it, takes the lexicographically minimum heavy signature vector and one search order. The alternative enumerates the unmatched set *before* the pairings, takes the maximum heavy signature vector under the same relabelling group, and reverses the colouring search tie order. It reproduces the exact counts at each order and also verifies all colours edge by edge. All runs ended without an admissible non-four-colourable graph. The whole original problem remains open outside the other known branches: in particular this does not deal with optimal deficits above two.

```sh
node audit_Z0_critical_core.js
node audit_Z1_critical_core.js
node verify_Z0_critical_core.js
node verify_Z1_critical_core.js
```
