# Royle six-colouring: optimal-match swaps and two closed deficit-two branches

**Research-stage result for N85 / MO143656.** The [original question](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques) asks whether the line graph of a simple, 4-regular, 3-partite, 3-uniform hypergraph always admits six colours. We work within the matching-pair [R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/409543) of the [LeftToSolve target](https://lefttosolve.com/p/mo-143656), and do not re-claim that reduction or its already proved small step. This record does **not** prove [R3.H2](https://lefttosolve.com/p/mo-143656.R3.H2), does not settle the main problem, and was not submitted to the official repository.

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

The four enumerated families have 36,504, 32,856, 4,992 and 242 labelled graphs respectively: **74,594 in total**. Every graph admits four colours. The Node program fixes \(A\)'s four colours and searches; the independent Python program instead fixes \(B\), enumerates \(A\)'s permutations, then searches the remaining vertices. Both programs check each returned colouring against the actual edges. The independent run finished EXIT 0 in 2.459 seconds. These two branches prove six colours for deficit two **when the secondary optimum \(Z\) is 2 or 3**. They do not cover \(Z=0,1\).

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
For the last inequality one uses \(\binom{x}{2}\le x/2+3e/2+\mathbf1_{e=2}\) on \(0\le x\le2+e\), \(\sum e=3d\), and \(2Z\le3d\). In particular, for \(d=2,Z=0\), there are at most twelve critical vertices; the nominal bound thirteen would require all six heavy fibres to have size three on \(T\), after which parity in each part forces at least three singletons and contradicts the exact inequality. For \(Z=1\) at most fourteen: the nominal fifteen requires the degree-four label and all four degree-three labels to be full on \(T\), again forcing at least three singletons by parity. This identifies the remaining finite small-core cases, but does not automatically colour them.

A separate local restriction: no common neighbourhood of an adjacent pair in such a line graph contains an induced odd cycle of length at least five. If the pair shares two coordinates, its common neighbours lie in the union of those two cliques. If it shares one coordinate, use the same \(X,P,Q\) decomposition as above (common first-coordinate clique, two outside cliques). For any induced cycle of length at least five, each clique contributes at most two. Thus only length five could occur. Between \(P\) and \(Q\) edges form a matching, since their first labels are individually distinct; from \(X\) a vertex sees either all of \(P\) or none, and similarly for \(Q\). A two-vertex outside group has no neighbour in \(X\) on an induced cycle. Sizes \(2,2,1\) then either disconnect \(X\) or leave a vertex of a two-vertex outside group with degree one. This rules out the remaining length-five case, including the \(K_2\)-join-\(C_5\) obstruction.

## 5. Concrete selection example and reproduction

Take labels \(0,1,2,3\) in each part. On the nonzero labels, take the nine cyclic Latin triples and additionally \((3,3,3)\); add the six triples with two zeros and singleton nonzero label 1 or 2. There are sixteen distinct triples and every label has degree four. A perfect matching is impossible: each edge contains an even number of zeros, but a perfect matching would contain three zero occurrences in all. The positive witness has two disjoint size-three matchings, so \(d=2\) is achieved. The literal census finds 264 maximum-total pairs, three leaving a \(K_6\), 54 with maximum residual clique five, and 108 secondary-optimized pairs (\(Z=0\)), all four-colourable in this example. The example is not a counterexample to the original question.

```sh
node audit_deficit_two_doors.js
python3 verify_deficit_two_doors.py
node audit_parity_example.js
lean DeficitArithmetic.lean
```
