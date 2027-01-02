# Odd-module root extensions and a certified order-twelve subclass

This is N87 stage 29, building on the [prescribed-pair order-eleven packing](ORDER11.md); Zeng's earlier ordinary numerical minimum is credited [here](PRIOR_WORK.md). It gives two constructive infinite families and a complete, reproducible **subclass** at order twelve. It is neither a numerical claim about all order-twelve tournaments nor a proof of the full [Yuster conjecture](https://www.openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament). No official submission or stock acceptance is claimed.

## 1. Two new vertices on three odd cyclic modules

Let \(m\) be odd, and let \(A,B,C\) be three \(m\)-vertex modules directed cyclically \(A\to B\to C\to A\). Internals are arbitrary. On \(A\to B\) possibly reverse \(s\) arcs forming a matching. Add two arbitrary vertices \(x,y\). Let \(D\) count reversed pairs \(ab\) with \(a\in A,b\in B\) for which **both** new vertices dominate \(b\) and lose to \(a\), and let \(J\) count vertices of \(C\) to which \(x,y\) have different directions. If \(D\le J+1\), the enlarged tournament has an arc-disjoint TT3 packing of size \(B(3m+2)\). In particular, without reversals, **any** two added vertices are allowed.

**Construction.** Align the \(A,B\) slots so that the reversed matching is among the aligned edges. Choose an alignment of \(C\) later. On each module of odd size \(m\), colour edge \(ij\) by \((i+j)/2\bmod m\), leaving colour \(i\) unused at vertex \(i\). Use that colour to choose the apex in the next module, with the missing interface arc set equal to the prescribed alignment. Each used interface has uniform forward direction on the arcs actually used, since the reversed arcs are among the missing ones. This covers all internal arcs with \(3\binom m2=B(3m)\) triangles and leaves \(m\) disjoint aligned triples.

For an unflipped aligned triple, each root forbids at most one old edge of the directed cycle. Hence there are distinct suitable edges on which to place the two new triangles. A flipped aligned triple has the old transitive order \(b\to c\to a\), \(b\to a\). There is no pair of distinct suitable edges exactly when the two roots have the same unique suitable edge. This requires both roots to dominate \(b\), both to lose to \(a\), and both to have the same direction to \(c\): the only masks over the transitive order that have a single suitable edge are \(100\) and \(110\). Put distinguishing vertices of \(C\) into the marked flipped slots until at most one remains. On that last slot use the unique old edge for one single-root triangle, and put the edge \(xy\) in the triangle with the third old vertex. The latter is transitive for either orientation of \(xy\), since the two roots have the same bit there. Distinct aligned triples have disjoint old vertices, so no root spoke is repeated; \(xy\) is used at most once. The added \(2m\) triangles meet \(B(3m+2)\).

## 2. Three new vertices, a deficit bound, and the balanced order-twelve subclass

Start instead with no reversals and add three arbitrary roots. In group \(i\), let \(p_i\) be the number of old vertices dominated by **all three** new vertices and \(q_i\) the number dominating **all three**. Put
\[
 D=\sum_{i\pmod3}\max\{0,p_i+q_{i+1}-m\}.
\]
If \(D\le3\), the enlarged tournament has a packing of size \(B(3m+3)\). The condition always holds at \(m=3\), so this includes **every** order-twelve tournament formed by adding three vertices to a cyclic three-module \(3+3+3\) tournament.

Use the same odd colouring and place the \(p_i\) vertices first and the \(q_i\) vertices last in each module. In an aligned directed triangle each root has at least two suitable old edges; Hall only fails if the same edge is unsuitable for all three. This is exactly a slot in which a first-type vertex in one block points to a last-type vertex in the next. There are \(D\) such aligned triples: the overlap at interface \(i,i+1\) has size \((p_i+q_{i+1}-m)_+\), and two different interfaces cannot be unanimously bad at the same slot since the old vertex at their intersection cannot have both extreme types. In particular \(D\le m\). On an exceptional cycle \(u\to v\to w\to u\), where \(u\to v\) is forbidden to every root, assign a distinct pair of roots \(x,y\) to each exceptional cycle. Use \(xyu\), \(xvw\) and \(zwu\), where \(z\) is the remaining root. These are transitive and arc-disjoint: both \(x,y\) dominate \(u\), and \(vw,wu\) are suitable old edges. With at most three bad slots, the three root-pair arcs suffice. This adds \(3m\) triangles.

The literal Node checks enumerate 256 two-root and 4,096 three-root setups at \(m=1\), use additional odd orders through 41, validate 1,263,938 chosen triangles, and explicitly distinguish ineligible setups from failures. Three local Init-only Lean checks verify the small chain/cycle choice tables; they use only propext and do not purport to formalize the full constructions.

## 3. Certified order twelve when an old nine-core has SCC size at most seven

**Theorem.** Let \(U\) be a twelve-vertex tournament containing an induced nine-vertex tournament \(T\) in which every strongly connected component has at most seven vertices. Then \(U\) contains 18 arc-disjoint transitive triangles, exactly \(B(12)\). The result includes a transitive nine-core. There are 1,387 eligible unlabelled nine-cores. This seven-vertex-component bound is the Stage 30 extension of Stage 29's complete bound of six. This is a complete finite theorem on that family, not a sample or a claim about arbitrary twelve-vertex tournaments.

**Stronger intermediate property.** For any such \(T\) and any two further vertices \(x,y\), there is a 15-triangle packing on \(T+x+y\) whose leave is a disjoint union of cycles on ten vertices and a single isolated vertex. The leave is **extendable**: for every possible direction mask of a third further vertex \(z\), it has three vertex-disjoint old edges that individually form transitive triangles with \(z\). Adding these three triangles proves the theorem. The same witness geometry can deal with either direction of \(xy\) by the rules below.

### Certificate geometry

Start with one of the two \(K_9-C_9\) old decompositions described and audited in [ORDER11.md](ORDER11.md). Keep it only if all old packing triangles are transitive in the core's orientation. The two operations considered are elementary:

* **One removed old triangle / use \(xy\).** Remove one of the nine old triangles. The old leave is the cycle plus its three returned edges. Select two edge-disjoint three-edge matchings, both touching all three returned-triangle vertices, and whose supports together omit one old vertex \(v\). Use \(v\) for \(xyv\), demanding equal root bits there, and use the matchings for three single-root triangles each. Each match has six support vertices. The other common support vertex becomes isolated; the other ten vertices have leave degree two. There are eight old, six single-root, and one double-root triangles.
* **Two removed old triangles / avoid \(xy\).** Remove two vertex-disjoint old triangles. Select two edge-disjoint four-edge matchings in the cycle plus the six returned edges, both touching all six returned-triangle vertices and omitting different individual old vertices. Give one matching to each root. Here the 15 triangles are seven old and eight single-root, and the new leave contains \(xy\). Again there is an isolated vertex and ten of leave degree two. This operation avoids an important limitation of the first: complementary root masks need not agree at any pivot.

Verify that all relevant root triangles are transitive. For a fixed geometry, left/right masks are grouped by their bits at the unused spokes and, when present, the pivot. The used single-root matching restricts its own mask by literal transitivity. Once grouped, whether the resulting oriented leave is extendable depends only on the two groups and possibly the direction of \(xy\). Thus each certificate removes Cartesian rectangles of mask pairs. For the second operation both directions of the unused \(xy\) are checked independently for extendability.

The extendability table is finite and direct. The ten active vertices are a union of cycles of lengths \(10\), \(3+7\), \(4+6\), \(5+5\), or \(3+3+4\). For each numbered shape, enumerate the three-edge matchings and all 1,024 orientations of its ten edges. For each of the 1,024 attachment masks on those ten vertices, an edge \(u\to v\) is unsuitable exactly if the root has bit 1 at \(u\) and bit 0 at \(v\). Test whether three disjoint suitable edges remain. The isolated vertex contributes no extra condition. For the particular pair selected by each greedy search step, a direct alternative BigInt implementation separately verifies extendability and a literal audit validates every used triangle and the claimed leave.

### Exhaustion and independent replay

Strong components of a tournament are totally ordered by their interfaces. Enumerate all ordered compositions of nine into strong tournaments of sizes at most seven. The strong isomorphism counts at sizes 1–7 are \(1,0,1,1,6,35,353\), found by one-vertex extension and explicit strong-connectivity tests; the underlying canonicalization is the same invariant procedure as in the order-eleven calculation. This yields **1,387** nine-core classes, **739** after reversal, and every one of the **131,328** unordered mask pairs at every representative is covered by positive certificates. The two reproducible runs used 127,150 geometries and 228,418 cycle visits, completed in 34.921 and 22.207 seconds, and ended without unresolved masks. The consecutive ranges `[0,390)` and `[390,739)` partition the full ordered representative list. All possible third-root masks are covered by the ten-edge table; these are not reported as literally emitted individual triples.

The transitive-core row has an independent Python certificate with 158 geometries (126 using \(xy\), 32 avoiding it), separately auditing both directions for 316 literal 15-triangle packs and covering all 131,328 unordered mask pairs using 4,160 independently checked direction profiles. The implementation uses literal orientation/arc checks and computes extendability by an independent union of suitable-mask sets for each matching rather than reading the Node table. SCC bounds four, five and six are also available as complete separate regression runs.

**Another order-twelve corollary.** A globally dominant or globally dominated vertex may always be added to the Stage 28 order-eleven packs. In the no-\(xy\) case, \(xy\) remains unused, as do three edges of the old nine-cycle. Any three distinct edges of that cycle contain two disjoint edges, giving a three-edge matching together with \(xy\). In the pivot case, four old cycle edges remain and the root with two singles has four unused old spokes. Four edges of the nine-cycle have two different possible four-vertex supports of a two-edge matching: this follows by their path-length partitions \(4,\ 3+1,\ 2+2,\ 2+1+1,\ 1+1+1+1\). Choose a support different from the four neighbours on those unused spokes, then choose one spoke to an uncovered neighbour. All three edges of either matching are suitable for an extreme vertex, proving the corollary without the additional SCC enumeration.

### Reproduce

```sh
node audit_odd_root_extensions.js
lean OddAttachmentLocal.lean
node audit_robust_leaf_examples.js 0 6500 20160 6123453 1 0
python3 verify_robust_transitive.py
node audit_bounded_scc_cores.js 0 6500 20160 6123453 390 0 scc7
node audit_bounded_scc_cores.js 0 6500 20160 6123453 349 390 scc7
```
