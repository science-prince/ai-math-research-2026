# Erdos151 literature scout: sparse links and exact adaptability

Date: 2026-11-30. Scope: primary-source check and written proofs only. This is **not** a proof of the unrestricted `Erdos151.erdos_151.variants.cliqueFree_four` statement, and no Lean compilation or external submission was performed. Work on topic12 is not claimed here.

**Recommendation.** Formalize the following structural special case: a K4-free graph satisfies the desired transversal bound if every nonempty induced subgraph has a vertex belonging to at most nine triangles. This is a useful additional sufficient hypothesis, rather than a claim of new mathematical discovery. It follows conceptually from Hell--Zhu's exact 2008 characterization. A finite formalization can instead use scout-local's existing eight-vertex catalogue, together with leaf removal; no further enumeration is needed.

## 1. Primary sources and novelty adjudication

1. **P. Hell and X. Zhu, _On the adaptable chromatic number of graphs_, European Journal of Combinatorics 29 (2008), 912--921.** [Publisher / DOI](https://doi.org/10.1016/j.ejc.2007.11.015); [author-hosted complete paper](https://www.math.nsysu.edu.tw/~zhu/papers/adaptedcoloring/Hell-ZhuFinal.pdf); [author's publication list](https://www.math.nsysu.edu.tw/~zhu/papers.html), item 120. The complete author PDF was downloaded and read, particularly manuscript pp. 3--6: Proposition 2.1, Theorem 2.1 and Corollary 2.1. Local evidence: `Hell-ZhuFinal.pdf`, `Hell-ZhuFinal.txt`. The web reader timed out on this PDF; the direct download succeeded. Its host presented a certificate-name mismatch, so that download used certificate checking disabled; the DOI metadata and author publication list independently agree on authors, title, venue, year and pages.
2. **A. Bikov, _Small minimal (3,3)-Ramsey graphs_ (2016), arXiv:1604.03716.** [Primary preprint](https://arxiv.org/abs/1604.03716); [full text, Section 8](https://arxiv.org/html/1604.03716v1#S8); [PDF](https://arxiv.org/pdf/1604.03716). Theorem 8.2, manuscript p. 19 and Figure 13, gives minimum degree at least eight for a minimal K4-free (3,3)-Ramsey graph, seven possible degree-eight links, and three edge-minimal members of that list. These are established results, not new discoveries from the scouts' catalogue. Local evidence: `Bikov1604.03716.pdf`, `Bikov1604.03716.txt`.
3. **A. V. Kostochka and X. Zhu, _Adapted List Coloring of Graphs and Hypergraphs_, SIAM Journal on Discrete Mathematics 22 (2008), 398--408.** [Publisher / DOI](https://doi.org/10.1137/070698385); [author-hosted paper](https://kostochk.web.illinois.edu/docs/2008/sidma08z.pdf). Definition 1.4 and Theorem 1.6 distinguish adaptable **choosability** from the fixed common-palette notion needed here. For a connected simple graph of minimum degree at least two, adaptable 2-choosability is characterized by being the union of two or three internally disjoint paths between two vertices. That stronger list-coloring theorem is not the theorem required for our Boolean link constraints.
4. **P. Erdos, T. Gallai and Z. Tuza, _Covering the cliques of a graph with vertices_, Discrete Mathematics 108 (1992), 279--289.** [Primary publisher record / DOI](https://doi.org/10.1016/0012-365X(92)90681-5). Historical source for the clique-transversal question. Only the publisher's abstract/metadata, not its complete proof text, was checked here. The current [problem page](https://www.erdosproblems.com/151) was also retrieved. It supplies no resolution of the exact K4-free target. This limited literature check is not a certification that every possible subsequent preprint or formal submission has been excluded.

The parent snapshot already contains the componentwise near-bipartite sufficient condition in reduction `R3.H1`, marked solved. Consequently, neither that sufficient condition nor the seven-vertex extension should be advertised as new. The proposed contribution is a transparent sparse-link corollary and its structural transversal theorem, with explicit scope beyond the two hypotheses named in the assignment.

## 2. Exact known answer to the conceptual question

For an edge coloring c:E(L)->{0,1}, a vertex coloring d is adapted when no edge xy satisfies d(x)=d(y)=c(xy). Call L universally adaptable if such a d exists for every c.

Hell--Zhu Theorem 2.1 and Corollary 2.1 say:

> A finite graph is universally adaptable exactly when each connected component can be made bipartite by deleting at most one edge.

For a connected component this is also equivalent to the absence of both of the following configurations:

- an **odd edge-bicycle**: two edge-disjoint odd cycles joined by a path, whose edges are disjoint from both cycles; the joining path may have length zero and the cycles may share vertices;
- an **odd edge-K4**, in the sense of their Figure 2: the six routes of a K4 configuration are edge-disjoint but may meet at other vertices, and its four triangular boundary closed walks are odd.

The edge-disjointness convention matters: these are not merely forbidden induced subgraphs or ordinary graph minors. In an odd edge-K4 every used edge appears in exactly two of the four boundary walks.

The easy sufficient direction has a particularly small proof worth formalizing independently. Take a bipartition after the exceptional edge e is removed. If e crosses the partition, that partition is already an adapted coloring for every c. Otherwise, its two endpoints lie on one side. Label the two sides by 0 and 1 so that the label on that side differs from c(e). Every other edge crosses the two sides; e is also safe. Different connected components can choose their two labels independently. An already bipartite component needs no exceptional edge.

**Terminology warning.** This is common-palette adaptable 2-colorability, not adaptable 2-choosability. For example K(2,4) is bipartite and hence universally adaptable in our sense, although its minimum-degree-two core is a union of four length-two paths, so it fails Kostochka--Zhu's adaptable 2-choosability characterization. Applying the stronger list theorem would discard valid links.

## 3. Lemma 1: a sharp sparse-link criterion

**Lemma.** Let L be a finite graph. Suppose every connected component C is either bipartite, or has odd girth g(C) and satisfies

    |E(C)| < 2 g(C).

Then L is universally adaptable. In particular, every triangle-free graph whose connected components have at most nine edges is universally adaptable, regardless of its number of vertices.

**Full proof.** Work in one nonbipartite component C, and write g=g(C). Every odd closed walk in C has length at least g: split a repeated-vertex closed walk into two shorter closed walks; if the original length is odd, one part is odd. Repeating yields an odd simple cycle no longer than the original walk.

If C contained an odd edge-bicycle, its two edge-disjoint odd cycles would each have at least g edges. Their union, even before the connecting path is counted, would have at least 2g distinct edges. This contradicts the hypothesis.

If C contained an odd edge-K4 certificate, each of its four odd boundary closed walks would have length at least g. Each certificate edge is counted twice in the sum of those four lengths. Thus, writing F for its edge set,

    2 |F| = sum of the four boundary lengths >= 4g,

so |E(C)| >= |F| >= 2g, again a contradiction. Hell--Zhu Theorem 2.1 now implies that C can be made bipartite by deleting one edge, and therefore admits an adapted vertex coloring for every edge coloring. Bipartite components do so directly. Combine the component colorings.

For triangle-free nonbipartite C, g(C)>=5. Hence |E(C)|<=9 implies |E(C)|<2g(C). This proves the specialization. QED.

The strict inequality is sharp even on eight vertices. Let T consist of four internally disjoint u--v paths of lengths 2,2,3,3. It has eight vertices, ten edges and no triangle. Pair one length-two path with one length-three path, twice, obtaining two edge-disjoint C5's through u. On the first C5 color the edges, cyclically starting at u, by 0,1,0,1,0. If d(u)=0, the adapted constraints successively force the other four vertices to be 1,0,1,0, and the final edge is forbidden. Thus any adapted coloring must have d(u)=1. Use the complementary pattern 1,0,1,0,1 on the other C5; it forces d(u)=0. Since the two cycles have no common edge, these edge colorings coexist. No adapted coloring exists. Thus ten cannot replace nine.

**How this explains the scout-local three shapes.** The theta above is an odd edge-bicycle. The other two standard ten-edge, eight-vertex certificates are subdivisions of K4 in which the lengths of the three pairs of opposite edges are respectively (1,1,3) or (1,2,2). Every one of their four triangular boundary cycles has length five; the total edge count is 2(1+1+3)=2(1+2+2)=10, and the vertex count is 4+(10-6)=8. These are the odd edge-K4 obstruction type. This identifies the conceptual roles of the catalogue members without rerunning its enumeration or claiming an independent exhaustive classification here.

A further immediate specialization: if a component has no odd cycle of length below seven, thirteen edges are permitted. The relevant quantity is its edge count relative to odd girth, not its vertex count.

## 4. Lemma 2: a structural extension for the exact transversal bound

For a vertex v of H, let t_H(v) be the number of triangles containing v. Equivalently,

    t_H(v) = |E(H[N_H(v)])|.

**Lemma.** Let G be a finite K4-free graph on n vertices. Suppose that every nonempty induced subgraph H of G has a vertex v such that every connected component of H[N_H(v)] has at most nine edges. Then

    cliqueTransversalNumber(G) <= n - H(n).

It is sufficient to assume the simpler condition that every nonempty induced H has a vertex v with t_H(v)<=9. Both statements allow arbitrarily large vertex degrees.

**Full proof.** First prove by induction on |V(H)| that every induced subgraph H of G has a red/blue edge coloring with no monochromatic triangle. The empty graph is immediate. For nonempty H choose v as in the hypothesis, and color H-v by induction. The link L=H[N_H(v)] is triangle-free, since a triangle in L together with v would be a K4. Restrict the existing edge coloring to L. Lemma 1 supplies an adapted vertex coloring d of L. Give each new edge vx the color d(x). A triangle avoiding v was already safe. A triangle vxy is safe because adaptedness says its two new edge colors d(x),d(y) cannot both equal the existing color c(xy). This proves the induction.

Apply it to G. Recolor every edge contained in no triangle red. This creates no monochromatic triangle: an altered edge belongs to no triangle at all. The spanning graph R consisting of the red edges is triangle-free, so the definition of H(n) gives an R-independent vertex set S of size at least H(n).

The set S contains no maximal edge of G: every maximal edge belongs to no triangle and was therefore colored red. It also contains no triangle, since a triangle inside S would have no red edge and would be a blue monochromatic triangle. In a K4-free graph every maximal clique of size at least two is either such a maximal edge or a triangle. Consequently V(G)\S meets every relevant maximal clique, so

    cliqueTransversalNumber(G) <= |V(G)\S| = n-|S| <= n-H(n).

Finally, if t_H(v)<=9 then the entire link has at most nine edges, and hence each of its components does. QED.

The stronger odd-girth version of Lemma 1 may replace the nine-edge condition componentwise in Lemma 2, with exactly the same induction. One may also combine these deletion choices with any already-proved universally adaptable links, such as links on at most seven vertices, without redoing topic12's work.

**A connected example outside both named previous hypotheses.** Let B be the three-page book: vertices u,v,w1,w2,w3, edges uv and uw_i,vw_i for i=1,2,3. Form the Cartesian product

    G = B square K(6,6).

This graph has 5*12=60 vertices and minimum degree 2+6=8; therefore it is not seven-degenerate. Each copy of the edge uv lies in exactly three triangles, so the at-most-two-triangles-per-edge hypothesis fails. A triangle in a Cartesian product lies entirely in one factor fiber: if three steps changed both coordinates, each coordinate would have to change at least twice to return, requiring at least four steps. Thus the only triangles come from B. Every vertex lies in at most three triangles. This bound persists in every induced subgraph, so Lemma 2 applies. Finally every clique of size at least three in a Cartesian product lies in a factor fiber, and B is K4-free while K(6,6) is triangle-free; hence G is K4-free. Thus this additional sufficient condition handles connected graphs of minimum degree eight lying outside both previously stated hypotheses.

## 5. Wagner neighborhoods: the precise limitation

A blanket exclusion of Wagner neighborhoods in K4-free graphs of minimum degree eight is false. Here is an explicit, non-enumerative example, which also explains why failure of local extension is not itself a counterexample to the Erdos target.

Let P have vertices Z/17Z and join x,y when

    y-x belongs to R = {+/-1,+/-2,+/-4,+/-8}.

Every vertex has degree eight. At 0, order its neighbors as

    1,2,4,8,16,15,13,9 = (2^i : i=0,...,7).

Multiplication by 2 preserves R. Consecutive terms differ by an element of R, and antipodal terms differ by 2^(i+1), also in R. Terms separated by two or three positions have differences equal, up to multiplication by an element of R and sign, to 3 or 7; neither belongs to R. Therefore the neighborhood at 0 is exactly the Wagner graph: an eight-cycle with its four antipodal chords. Translations give the same neighborhood at every vertex. Wagner is triangle-free, so P is K4-free.

Wagner cannot be made bipartite by deleting one edge. Label its cycle 0,...,7 and antipodal chords i(i+4). Its C5's

    (0,1,2,3,4,0) and (0,7,6,5,4,0)

share exactly the edge 04. A one-edge deletion destroying both would therefore have to delete 04. But the C5 (1,2,3,4,5,1) avoids 04. Thus no such deletion works, and Hell--Zhu says Wagner is not universally adaptable. It also contains an explicit odd edge-K4 of type (1,1,3): remove chords 04 and 15, leaving branch vertices 2,3,6,7 and route lengths 1,1,1,1,3,3.

Nevertheless P has a triangle-avoiding edge two-coloring. Color differences {+/-1,+/-4} red and {+/-2,+/-8} blue. The red difference set A={1,4,13,16} satisfies (A+A) intersect A = empty mod 17, so red has no triangle. Blue is the image of red under multiplication by 2, and also has no triangle. This proves P is not (3,3)-Ramsey despite all its links being nonadaptable.

**What remains unsettled here.** This example does not settle whether a Wagner link occurs in an edge-minimal K4-free (3,3)-Ramsey graph, nor whether it can be excluded from an appropriately chosen counterexample to the clique-transversal bound. Bikov's necessary list includes it but does not establish that every listed type is realized, or that it can be removed. Any such exclusion needs an additional global argument controlling which link colorings extend from G-v. Local nonadaptability only says that at least one bad link coloring exists; it does not say that every coloring of G-v induces one.

## 6. Practical formalization route, without a full Hell--Zhu formalization

For the nine-edge specialization there is a short alternative to formalizing the complete obstruction characterization:

1. Prove that adding an isolated vertex or a vertex with one neighbor preserves universal adaptability. In the degree-one case, choose the new color opposite c(xy) if the old endpoint has that color; otherwise either color works.
2. If a graph with at most nine edges were nonadaptable, choose an induced nonadaptable subgraph of minimum order. Step 1 gives minimum degree at least two. The degree sum gives |V|<=|E|<=9.
3. If |V|=9, every degree is two, so the graph is a union of cycles. Each even cycle is bipartite; deleting one edge makes each odd cycle bipartite. The elementary side-flip proof in Section 2 colors every component, contradiction.
4. Otherwise |V|<=8. Scout-local's existing catalogue says that every nonadaptable triangle-free graph on at most eight vertices contains a ten-edge minimal obstruction. Therefore it cannot have at most nine edges. This uses that already-produced catalogue as a finite certificate; this scout did not verify its Lean status.
5. Prove Lemma 2 by the coloring induction and spanning-red-graph construction above. The correction for maximal edges is essential; choosing an independent set in one color alone does not automatically hit maximal two-vertex cliques.

This route reduces the additional formal work to a leaf-extension argument, degree counting, cycles, and a structural wrapper around existing finite certificates. The full Hell--Zhu theorem is the conceptual justification and a possible later reusable formalization, not a prerequisite to rerunning a larger search.

This literature scout did not rerun the complete classification. Its preliminary `explore_links.py` / `eight_vertex_checks.json` artifacts are not used as a new classification claim in this report; use scout-local's independently checked catalogue instead. This scout spawned no agents and ran no Lean compiler, and its writes stayed in this directory. Central verification by the parent, if completed, is recorded separately under `../verification/`.

