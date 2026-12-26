# Near-extremal independence in sphere triangulations (OEIS A007030)

**Scope.** Original queue #25, OEIS A007030. This counts a specified subclass, not all non-Hamiltonian graphs, and is not an official solution. Counts are of isomorphism classes, not labeled graphs. The structural exchange result and order-18 control are credited to the prior personal PR [#311](https://github.com/science-prince/ai-math-research-2026/pull/311) (`oeis-a007030/ind10` materials). The complete A007030 count at order 18 is 1,879,665, credited to Sean Irvine in the [OEIS entry](https://oeis.org/A007030); our order-18 result of 1,566 is a known control for a much narrower subclass. The contribution here is an all-order completion quotient through smaller triangulations, exact comparison with a different map encoding, and wider finite counts.

## 1. Family and core reduction

Let G be a simple sphere triangulation on N ≥ 12 vertices. Its graph is maximal planar and 3-connected; its embedding is unique up to sphere equivalence and reflection (Whitney's embedding theorem). A core map below keeps face incidences and also permits reflection; it need not be 3-connected.

Put k = floor((2N−4)/3), e = 2N−4−3k, and m = N−k. Thus e is 0, 1, or 2, N = 3m−4−e, k = 2m−4−e, and m ≥ 6. The bipartite plane graph of all edges incident to an independent set I has at least 3|I| edges, since each marked vertex has degree at least 3. The bipartite planar bound gives at most 2N−4, so |I| ≤ k. We count the cases attaining this integer bound. For N ≥ 13 we have k > N/2; a Hamilton cycle would send each of the k marked vertices to a distinct successor outside the set, which is impossible. At N=12 the bound alone does not imply non-Hamiltonicity.

Fix an independent mark I of size k. On deleting its vertices, the embedded core is connected: reroute any path segment through a deleted vertex along its cyclic link, entirely in the complement. Every deleted vertex leaves a face bounded by its simple cyclic link. The open stars of independent vertices are disjoint, though their boundaries may meet. Other faces are exactly original triangles untouched by I. Decorate the core by distinguishing formerly filled faces from vacant triangles. Conversely, insert one new vertex in each filled face, adjacent to all its distinct boundary vertices. The result is simple and triangulated, and its k new vertices are an independent set. By uniqueness of G's embedding, isomorphisms of (G,I) restrict to decorated map isomorphisms; conversely, every decorated map isomorphism extends. The reduction therefore classifies marked pairs, not arbitrary embeddings of a core graph.

Each marked vertex v is incident to d(v) distinct faces, none counted for another mark. If t₀ is the number of vacant triangles, t₀ + Σ(v in I)(d(v)−3) = e. Writing T for a vacant triangle, Q for a filled quadrangle and P for a filled pentagon, the complete list is:

| e | Defect types |
|---:|---|
| 0 | all faces filled triangles |
| 1 | T, Q |
| 2 | TT, QT, QQ, P |

## 2. The restricted completion-flip quotient

Complete each nontriangular face by inserting diagonals without introducing duplicate edges. In a quadrangle, at most one of its candidate diagonals exists outside, since the two have alternating endpoints on the boundary and would cross in the exterior disk. For a pentagon, any candidate diagonals already present outside form a noncrossing set in cyclic boundary order. This set is empty, a singleton, or a compatible pair. The five pentagon triangulations are fans forming a 5-cycle under flips. A forbidden diagonal removes the adjacent pair of fans containing it; a compatible pair forbids two such adjacent pairs with exactly one common fan. The legal sets have 5, 3, or 2 fans, respectively, and are connected under flips. Quadrangles in one map can be completed sequentially: after the first insertion the exterior-crossing argument still applies to the second.

For QQ, the pairs of diagonals form a binary product after excluding exterior edges of the uncompleted map from each factor. Invalid joint choices now occur only when the two insertions are the same edge. If two candidate diagonals coincide across the quadrangles, their two opposite pairs coincide, so both boundary cycles are the same. For two distinct faces to occupy both sides of that cycle there can be no other vertices in the connected map, contradicting m ≥ 6. Hence at most one product cell is forbidden. A nonempty binary product after deleting at most one cell is connected by single-coordinate changes. Q and QT need at most one quadrangle flip, and e=0, T and TT need none.

On the completed core, record the added diagonals as erased edges, together with the vacant triangles. Conversely, erase the recorded edges from the appropriate one-, two- or three-triangle patches to reconstruct the map. Each legal flip of an erased edge preserves the decorated map. Conversely, identify two isomorphic maps and apply the preceding flip connectivity to their completions. After quotienting decorated completions by their isomorphisms, connected components under these flips are therefore *exactly* marked classes. The second computation instead erases the edges and canonically encodes the resulting colored polygonal maps.

For e=1 this gives a useful exact orbit formula. Let U be the number of unflippable erased-edge orbits, F the number of flippable ones, and S the number of flippable ones fixed by the flip involution (whole decorated nodes must be isomorphic before and after the flip). Then the Q count is U+(F+S)/2. The T count is the number of face orbits of the m-vertex triangulations. The fixed term is needed even though every flip changes the edge as a pair of labels.

## 3. Exactly when a graph is counted twice

Suppose I and I' are distinct maximum sets, J=I∩I', s=k−|J|, and D is outside I∪I'. J is nonempty: since 2k≥N, disjointness is impossible unless the two sets partition G at 2k=N, which would make G bipartite despite its triangles. Each vertex of J has all its incident edges to D and at least three such edges. The bipartite bound on J∪D (at least four vertices) gives 3(k−s)≤2(N−2s)−4, hence s≤e.

If s=2, then e=2 and the plane bipartite graph saturates its edge bound. It is connected, since otherwise components could be joined by an additional edge in a bipartite plane embedding, choosing their exterior vertices and swapping colors as needed. It has no bridge: after deleting one, the original graph's edge count guarantees a cyclic component, which has at most 2a−4 edges for a vertices, while the other has at most 2b−2 edges for b vertices (including b=1). Restoring that bridge would give at most 2(a+b)−5 edges. By Euler's formula and the lack of bridges, each face is bounded by a simple 4-cycle. In each face j–a–j'–b with j,j' in J and a,b in D, the full triangulation has a,b consecutive in each J corner's link: none of the edges incident to J were omitted. This forces the chord ab *inside that face* between its D corners, and the two triangles fill the face. No exchange vertex can be inside any face, a contradiction. If distinct faces both force the same chord, that too is impossible.

Thus s=1. Write I=J∪{x}, I'=J∪{y} and δ=Σ(v in J)(d(v)−3). Exactly e+3−δ triangular faces avoid J. If x and y are not adjacent, the sets of triangles incident to them are disjoint and cover at least six of these at most five faces. If adjacent, they share exactly two triangles, whence d(x)+d(y)+δ≤e+5≤7. Adjacent degree-three vertices force a tetrahedral sphere: their links produce its four boundary faces on x,y and their other two neighbors. Thus the exchanged degrees must be exactly 3 and 4; e=2 and δ=0. The two marks have types TT and QT respectively. No third mark can occur, since every distinct pair must have different degree types. No graph automorphism swaps these two marks: their degree multisets differ. Thus every double-marked unmarked graph contributes exactly two marked classes and should be subtracted exactly once.

For the exact subtraction, name the degree-three exchange vertex x and the degree-four exchange vertex y. Delete x first, restoring its cyclic-link triangle yab. Then delete y, now of degree three, restoring abc. The edge ab of this face is distinguished. Delete all of J, whose vertices are degree three and adjacent to neither exchanged vertex; each leaves one triangle without disturbing abc. The smaller triangulation has m−1 vertices and exactly k faces, of which k−1 came from J and the unique remaining face is abc. Conversely, start with an (m−1)-vertex simple sphere triangulation and a face abc pointed at its unoriented edge ab, star every original face except abc using J, insert y into abc, and insert x into the subface with edge ab. This recovers the two independent sets of size k. The constructions respect isomorphism, including reflection. Every full-graph isomorphism preserves x, y and J as the unique degree-designated exchange data, and hence maps the distinguished face and its edge together. Therefore the correction is exactly the number of *incidence orbits*, not independent face and edge orbit counts. There is no correction at e≤1.

## 4. Exhaustive enumeration and distinct cross-checks

Both encodings take as input the same exhaustive set of smaller sphere triangulations. By Euler's degree sum each triangulation with >4 vertices has a degree-3, -4, or -5 vertex. On deleting it, the same polygon argument of §2 completes its link disk with no vertex insertion, reducing the order by one. Conversely triangulated patches to undo this are a single triangle, two adjacent triangles, or a dual path of three triangles with all vertices on its simple pentagonal boundary. Every such patch is generated; edges of its face union are checked, including the one simple cycle of the appropriate length containing all patch vertices. The reversal replaces the patch by triangles from a new central vertex to consecutive boundary vertices, maintaining simplicity. Starting at the tetrahedron proves exhaustive generation by induction. The totals for m=4,…,11 are 1, 1, 2, 5, 14, 50, 233, 1249.

To canonicalize triangulations, consider ordered root triangles with minimal local signatures (an isomorphism-invariant prefilter). Root at each eligible one, label by deterministic dual traversal, and take the least sorted relabeled face list. A matching code is itself a sphere-map isomorphism, and an isomorphism preserves rooted traversal. All relabelings of an already canonical triangulation attaining its canonical code are its automorphisms, so they compute exact orbits of erased-edge decorations and pointed face-edge incidences. Orders of the three root vertices include both orientations. For the distinct direct core encoding, discard erased edges, take oriented boundary edges of colored polygonal faces as roots and traverse cyclically in the dual, then minimize the full relabeled list of colored cyclic boundaries. This is likewise an isomorphism code including reflection. Direct map counting does not use flip components. Its counts agree with the flip-quotient DSU by defect type; for the main table both use the pointed correction.

A third check at e=2 explicitly reconstructs full graphs, canonicalizes them as sphere triangulations, and enumerates every independent subset of the original core. Adding all compatible stars necessarily recovers every maximum set, since omitted compatible stars could otherwise be added. The actual maximum-set degree-type lists agree with the generated marked types. The set of canonical full graph codes having two maximum sets is compared for equality with the full graph codes constructed independently from pointed incidences. This checks full sets rather than just counts, through N=21. At N=12, a separate subset-DP Hamilton-cycle test agrees with recursive search: 2 out of the 45 in this restricted independence class are non-Hamiltonian. No assertion is made about other graphs at order 12.

## 5. Counts and verification scope

The last column is the number of distinct simple sphere triangulations with α(G)=floor((2N−4)/3). For N≥13 this is a certified subclass of non-Hamiltonian triangulations (and hence a lower bound for the A007030 count); it is not the total unless separately established. N=18 is a control matching personal #311; earlier scope is not claimed as fresh work.

| N | k | m | e | Marked by defect type | Double correction | Unmarked |
|---:|---:|---:|---:|---|---:|---:|
| 12 | 6 | 6 | 2 | P 4; QQ 12; QT 18; TT 13 | 2 | 45 |
| 13 | 7 | 6 | 1 | Q 5; T 4 | 0 | 9 |
| 14 | 8 | 6 | 0 | all filled triangles 2 | 0 | 2 |
| 15 | 8 | 7 | 2 | P 14; QQ 62; QT 109; TT 67 | 8 | 244 |
| 16 | 9 | 7 | 1 | Q 18; T 16 | 0 | 34 |
| 17 | 10 | 7 | 0 | all filled triangles 5 | 0 | 5 |
| 18 | 10 | 8 | 2 | P 69; QQ 378; QT 743; TT 414 | 38 | 1,566 |
| 19 | 11 | 8 | 1 | Q 88; T 78 | 0 | 166 |
| 20 | 12 | 8 | 0 | all filled triangles 14 | 0 | 14 |
| 21 | 12 | 9 | 2 | P 396; QQ 2,621; QT 5,414; TT 2,895 | 211 | 11,115 |
| 22 | 13 | 9 | 1 | Q 489; T 457 | 0 | 946 |
| 23 | 14 | 9 | 0 | all filled triangles 50 | 0 | 50 |
| 24 | 14 | 10 | 2 | P 2,503; QQ 19,574; QT 41,292; TT 21,709 | 1,299 | 83,779 |
| 25 | 15 | 10 | 1 | Q 3,071; T 2,938 | 0 | 6,009 |
| 26 | 16 | 10 | 0 | all filled triangles 233 | 0 | 233 |
| 27 | 16 | 11 | 2 | P 16,905; QQ 152,671; QT 324,831; TT 169,750 | 8,590 | 655,567 |
| 28 | 17 | 11 | 1 | Q 20,667; T 20,118 | 0 | 40,785 |
| 29 | 18 | 11 | 0 | all filled triangles 1,249 | 0 | 1,249 |

At N=27 the 664,157 marked classes give 655,567 unmarked classes after removing the 8,590 double contributions. At N=28, the Q data are U=10,953, F=19,254, S=174, giving 20,667; T contributes 20,118. At N=29 the 1,249 unmarked classes are in bijection with the 1,249 triangulations of the 11-vertex core. The canonical table serialization is in `COUNTS.json` as a single line without a trailing newline, and its SHA-256 is `61602a078d4486498a0b4158e50f527fb52c75f0600e4a4ec12999b5df42e80e`. Row format is [N, k, m, e, marked-by-type, double, unmarked].

`Support.lean` has 19 Lean 4.33.1 audits for the cyclic obstruction, slack arithmetic and classification of degree excesses, exchange inequalities, and exact restricted flip graph templates. The latter three finite templates use kernel `decide`: there are no extra axioms and no externally evaluated oracle. Axiom reports are either empty or confined to Lean's standard propext, Classical.choice and Quot.sound. The entire topological reduction and census are not encoded in Lean: those checks are paper arguments plus exact Python replays, not a stock official verification. Neither full A007030 coverage nor priority over the general literature is claimed.

Replay with `LEAN=/path/to/lean bash verify.sh` (Lean 4.33.1, Python 3.10+ and ordinary POSIX tools). The Python scripts do not use external dependencies or network. The main replay includes all rows and may take several minutes; `python3 -I -B census.py 10 both` is a shorter exact comparison.
