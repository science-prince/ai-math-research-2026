# MO 143656 — a four-slot Kempe obstruction at a frozen hole

Research stage, 2026-12-31, dot + GPT-6.2 Sol (Max), Wider. This paper material does not settle the six-colorability conjecture or the official frozen-K4 leaf.

## Setting and exact scope

The graph comes from three partitions into four-element fibers. Vertices are triples of their defining labels; two vertices are adjacent if they agree in a coordinate. In the nine-regular induced set T of the official frozen branch, the three sets of neighbors of any x (one per label of x) each have size at most 3 and have union of size 9. Thus each has size 3 and they are disjoint. In particular active fibers are full, any two distinct triples in T agree in at most one coordinate (linearity), and every vertex has at most 3 neighbors through any label. We work inside T.

The exact leaf requires, among other conditions, that for every hole v and every proper six-coloring of G−v, each color occurs once or twice in N(v), and there is a four-clique C containing v with the following properties. Let S be the three colors occurring once at v and D the other three. The three colored vertices of C use S one each. Every x∈C has two neighbors of each color of D outside C, and no outside neighbor of color S. Call such a C a frozen block for that hole coloring. We use these universal conditions for the new hole colorings we construct, not merely for the first coloring. A full proper six-coloring is already impossible under the same universal profile condition: deleting v would give zero neighbors of its own color.

## 1. Which four-cliques can be frozen?

Every four-clique is either a defining fiber, or an intercalate

    (a0,b0,c0), (a0,b1,c1), (a1,b0,c1), (a1,b1,c0)

with two distinct values in each coordinate. To see this, if three members share a label and the fourth does not, the fourth must be adjacent to all three via its other two labels; then two of the three would share a second label. Thus any label used three times is common to the four. Otherwise, each vertex meets its three clique neighbors via three different labels; the coordinate-colored six edges of the clique split into three perfect matchings. Choosing its first vertex as (a0,b0,c0) gives precisely the displayed table, after naming the other entries.

In a defining fiber, any exterior vertex touches at most two clique vertices, since the common label is full and the other coordinates are all distinct on the four. In an intercalate, every pair of the displayed label values in two specified coordinates occurs on one of the four rows. Thus an exterior vertex cannot have two labels from the displayed six, by linearity. With one displayed label it meets exactly two clique vertices, and with none it meets zero. In particular:

    Every vertex outside C is adjacent to at most two vertices of C.       (1)

For a given adjacent pair in T there is at most one non-defining four-clique containing it: the two cross positions in the other two coordinates are forced and occur at most once by linearity. The other possible four-clique containing that pair is its unique defining fiber.

## 2. A Kempe component must have the same boundary count at all four slots

Fix one proper coloring of G−v and its frozen block C. Fix a∈D and s∈S. In the exterior graph G−C take any connected component K of the subgraph induced by the two colors a,s. Define

    m_x = #{ y∈K : y~x and y has color a },   x∈C.

Then for all four x the value m_x is the same, in {0,1,2}.

Indeed exchange a and s on K. This is a proper exterior coloring: any exterior edge between K and another vertex with these two colors would make the latter a member of K. Originally C had no exterior s-neighbor and had two a-neighbors at each slot x. The swap changes exactly m_x of those two to s; in particular no new a from an old s can be a neighbor of C. The two untouched D colors remain forbidden at all slots, and the two colors in S other than s remain available at all slots. In addition s is available exactly at a slot of type m_x=0, and a exactly at a slot of type m_x=2.

* If both types 0 and 2 occur, assign s and a to two such slots and the two universally available colors to the others. This properly colors all of the clique and completes a full six-coloring, a contradiction.
* If type 1 occurs together with type 0, leave a type-1 vertex x as the new hole. Assign s to a type-0 slot and give the remaining two vertices their two universally available colors. This is a proper coloring of G−x. At x the external counts of a and s are each one, and the internal colored vertices use s and the two other S colors. Thus s is doubled, a is a singleton on an exterior vertex, and the two other singleton vertices are in the old clique. The universally assumed frozen block for the new hole coloring must consist of x and precisely these three singleton neighbors: they are the only possible neighbors carrying its required singleton colors. Its exterior singleton vertex would then have to meet three old clique vertices, contrary to (1).
* If type 1 occurs with type 2, instead use a at a type-2 slot and leave a type-1 vertex as the hole. The corresponding unique exterior singleton is now of color s, and the same three-adjacency contradiction applies.

The same argument works for a union of any set of bichromatic components, since their simultaneous exchange is proper. In particular, the components that actually meet the a-colored exterior boundary of C consist of either one component meeting every slot twice, or two components each meeting every slot once. This statement is about degree counts at the four vertices, not about four distinct outside vertices in a component.

Two further consequences: (a) every boundary vertex of color a has at least one s-neighbor outside C for each s∈S, since an isolated {a,s} vertex would have positive boundary count at no more than two slots; (b) for every boundary vertex y, at least one connected component of the subgraph of G−C induced by the old palette S has the property that, in every proper 3-coloring of that component, the neighbors of y in it use all three colors. Otherwise one could 3-color each such component so its y-neighbors miss a color, and independently permute the three labels so that color is a single fixed s. Leave the D colors and the old C coloring unchanged (old S positions outside C never meet C). The new valid hole coloring has the same frozen C but no exterior s-neighbor at y, contradicting (a).

## 3. Additional two-color route on an intercalate block

If C is an intercalate, each of its six shared-label fibers has two C vertices and two exterior vertices, and the latter meet exactly those two C vertices. The 12 exterior vertices are distinct by (1) and its intercalate proof. The two colors on a given exterior pair are distinct and in D. At each x∈C, its three exterior pairs each omit one of the three colors in D. The doubling condition says that the omissions are all different. Thus, on the copy of K4 on C, the omitted color is a proper edge 3-coloring, hence a 1-factorization. It agrees up to permutation with the coordinate 1-factorization of an intercalate: each color of either edge coloring occupies one of the three pairs of disjoint edges, which are the only three perfect matchings of K4.

Now choose distinct a,b∈D and look at any {a,b} component in G−C. For every x∈C its counts of a- and b-neighbors in this component must balance. To prove this, leave x as the hole by moving the hole within C if necessary and keep the exterior colors. Such a move amounts to freely assigning the other three C positions all three S colors; there are no exterior S-neighbors. Swapping the chosen exterior component leaves a proper hole coloring, since no C position is colored a or b. At x its a,b counts still sum to four, and neither can exceed two. Hence they must still be both two, giving the balance.

In the two defining fibers omitting the third color c∈D, the a,b vertices are adjacent and so are in the same bichromatic component; each contributes the same count at each of its two C endpoints. Ignore these balanced pairs. In the other four fibers there is just one a or b: the two fibers omitting a contribute lone b-boundary vertices and the two omitting b contribute lone a-boundary vertices. The associated two distinct perfect matchings on C have union a 4-cycle. At each x on the cycle the component is required to contain either both of the consecutive lone vertices or neither, by the balance. It follows that a single exterior {a,b} component contains all four lone vertices. This is extra routing through the exterior, not a proof that the routing is impossible.

## 4. Separate uniformly colorable saturated subfamily

Consider any finite linear δ-regular tripartite 3-uniform hypergraph, with graph adjacency when two triples share a coordinate. Suppose that in **one fixed layer A**, every pair of distinct triples sharing an A label lies in an intercalate (as in §1). Then the incidence-connected components are precisely Latin tables of the elementary abelian group of order δ=2^m, up to separate relabeling of the three parts. In particular for δ=4 their graphs are 4-colorable. This saturation is an extra hypothesis, not deduced from the frozen block.

Here is a direct reduction to Latin tables. At an A label its δ triples give distinct B labels b_i and C labels c_i. Saturation fills the two crossed B,C positions for every pair i≠j. Thus the B−C shadow of this block is K_{δ,δ}. Because each B and C label has total degree δ and linearity makes the shadow simple, this is a full shadow component. Every B or C vertex belongs to such a component by taking any incident A label. Every A label has exactly its own associated component, so separate components share no label in any layer. There are δ² triples in each shadow component, and every associated A label contributes δ, giving exactly δ A labels. Consequently each such A row is a permutation σ_a of the B columns onto the C symbols, and the rows give a Latin square.

Identify B and C using one base row so that σ_0 is the identity. For different rows a,b, take column i and let j=σ_a⁻¹σ_b(i), necessarily j≠i by the Latin property. Intercalate saturation for the cells in row a at columns i,j forces row b as the second row: b is the unique row with symbol σ_a(j) at column i. The other exchanged entry is then σ_b(j)=σ_a(i). So σ_a⁻¹σ_b is an involution without fixed points. With the base row this makes every row permutation an involution or the identity, and with arbitrary a,b it makes them commute. The group they generate is elementary abelian, transitive on the columns by the Latin property. A transitive abelian permutation group is regular: an element fixing one column commutes with ways to reach all other columns and hence fixes every column. This group therefore has order δ and consists exactly of the row permutations. Choosing an origin identifies the table as c=a+b. The elementary-abelian characterization in the already Latin case is classical; see Gill et al., [Canonical Labeling of Latin Squares in Average-Case Polynomial Time, §2](https://onlinelibrary.wiley.com/doi/full/10.1002/rsa.70015). The shadow argument above identifies the blocks directly in the linear regular triple model.

For δ=2^m≥4 identify the group with the additive group of F_{2^m} and choose α∉{0,1}. Assign triple (a,b,a+b) the color a+αb. Distinct triples sharing a or b plainly get distinct colors; when a+b is fixed, the color equals the fixed symbol plus (α−1)b and is again injective. The δ=2 block is a K4 intersection graph, so this last δ-color conclusion is intentionally only for δ≥4.

## 5. A concrete boundary of the universal hypothesis

One frozen hole coloring alone does **not** imply saturation or the four identical slot counts. For an explicit linear four-regular example, use the 124 triples (a,a+d,a+2d) modulo 31, with a=0,…,30, d in the listed order (0,1,5,25), and enumerate by a first. Each label has four triples, and the relation z=2y−x determines a triple from any two coordinates. There is no intercalate: if two distinct rows a0,a1 and columns b0,b1 formed one, the two cross equalities would force 4(b0−b1)=0 modulo 31, hence b0=b1. Coloring by the four possible d's gives a proper full four-coloring.

Yet there is a legitimate six-coloring with a hole at index 0 and frozen block C={0,1,2,3}, given by this word (0-based colors, "-" for the hole):

    -012415343502304431251232403015325030435341023540253540303250314235104212014523442351345102452315431502123454153012545020521

The two exterior neighbors of each D color at each slot are checked in the audit. In G−C, the exterior {a=3,s=0} component through vertex 27 has slot vector (1,0,0,1). Its actual component is {27,26,57,56,60,38,61,111,36,68,65,34,35,101,7,73} (order immaterial). Swapping the component, leaving slot 0 as the hole and using the type-0 slot as in §2 yields singleton neighbors {2,3,51}; they do not form a clique. Thus the universal frozen-hole hypothesis fails in this test despite the existence of the displayed frozen coloring. This is not a counterexample to the original coloring conjecture.

## 6. Reproducible finite checks

The attached audit checks all 81 vectors with entries 0,1,2 by an independent SDR recursion and the explicit hole move (50 full completions, 28 mixed hole cases, 3 constant patterns); the 124-vertex fixture and its actual recoloring; every reduced Latin square of orders 2 to 6 by enumerating intercalates; and the actual four-coloring of the saturated order-four model. These are finite independent checks of parts of the paper argument, not proofs of the all-size assertions.

## Sources and limitations

Royle's [MathOverflow 143656](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques) gives the original problem. The work here concerns the exact nine-regular frozen branch mo-143656.R1.H1.R1.H2.R1.H3.R1.H2. We use that branch's assumptions and do not replace them by existence of one specially chosen partial coloring. None of the preceding conditions proves that every possible Kempe routing is impossible or that any frozen block forces the saturation of §4. No Lean acceptance is claimed.

Fresh official preflight: main `42e87c101ea88d85c9338f491cde75678bb77a90`; exact proof and further reduction both absent. Open #411726 has only sibling H1; #292549 concerns the different R3 reduction. No exact matching personal PR existed before this archive.
