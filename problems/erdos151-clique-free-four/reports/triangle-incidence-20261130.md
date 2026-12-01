# Erdos151 K4-free: triangle incidence with maximum multiplicity three

Date: 2026-11-30. Independent scout; all created files are in this directory.
The first 165 lines of `../brief-erdos151.txt` and the selected residual steps
in `../problem-erdos151.json` were read. No Lean command, external posting, or
subagent was used. Python was exclusively
`D:/Anaconda3/envs/selfcontrol/python.exe`.

## Immediate handoff

**Proved on paper.** If each edge of a finite graph is in at most three
triangles, and every nonempty triangle-incidence component has an edge in
fewer than three triangles, then its edges have a two-coloring with no
monochromatic triangle. A component here is formed by triangles sharing
**graph edges**, not merely graph vertices. Edges in zero triangles impose
no constraint and are ignored in this component condition.

For a K4-free graph of order n this proves the exact inequality
`tau(G) <= n - H(n)`. It extends the edge-triangle-multiplicity-at-most-two
class and has examples of minimum degree eight. A second transfer lemma
below yields examples of arbitrarily large minimum degree by independent
blowups, without a multiplicity-three restriction. No numerical value or
bound for H(n) is used.

**Lean handoff.** `ForestCertificate.lean` is an actual, uncompiled draft of
the requested bounded rank induction. Its main declarations are:

- `Erdos151Scout.forest_coloring_below`;
- `Erdos151Scout.forest_coloring`;
- `Erdos151Scout.clause_coloring_of_forest`;
- `Erdos151Scout.clause_coloring_of_owned_parent`.

The last two turn a parent/rank certificate for finite clauses into a Boolean
coloring making every clause nonmonochromatic. They apply to triples but do
not need the cardinality-three assumption. The file contains no placeholders
in its declarations. **It has not been compiled or kernel checked.** In
particular, Hall matching and the certificate construction below have not
been formalized by this scout.

## 1. Hypergraph notation and exact sparsity condition

Let F be a finite 3-uniform hypergraph on X. Write d(x) for the number of
hyperedges containing x. Assume d(x) <= 3. Its incidence graph is bipartite,
with nodes X on one side and hyperedges on the other. Unless stated otherwise
we discard isolated variable nodes. For S a collection of hyperedges, write
U(S) for their union.

The following conditions are equivalent:

1. Every nonempty incidence component contains a variable x with d(x) < 3.
2. No incidence component with a hyperedge is 3-regular on the variable side.
3. Every nonempty S satisfies |U(S)| >= |S| + 1.
4. Every nonempty subfamily S has a variable x in U(S) with d_S(x) <= 2.
   Equivalently, the hypergraph has empty degree-three core: repeatedly
   remove variables of degree at most two together with their incident
   clauses, discarding isolated variables, until no clauses remain.

**Proof.** Counting incidences always gives

    3|S| = sum over x in U(S) of d_S(x) <= 3|U(S)|.

If equality |U(S)| = |S| holds, each x in U(S) has d_S(x) = 3.
Since d(x) <= 3, all hyperedges containing x belong to S. Thus S together
with U(S) is a union of entire incidence components, each 3-regular on its
variable side. Conversely, in any such regular component the same incidence
count gives |X_component| = |F_component|, violating condition 3 when S is
the whole component. This proves the equivalence. In particular, for a
connected nonregular subcubic hypergraph, strict inequality holds for **every**
nonempty collection of hyperedges, not just for the whole hypergraph.
Condition 3 implies condition 4 by the same incidence count: the average
degree within any nonempty S is strictly below three. Conversely, failure
of condition 2 supplies an S for which every variable has degree three,
contradicting condition 4. The equivalent peeling formulation is valid
because a stalled nonempty residual has every remaining variable of degree
at least three, while all degrees are at most three. QED.

This strict Hall condition is the useful incidence-sparsity formulation.
Merely requiring |F| < |X| globally is insufficient: a disconnected regular
obstruction can be accompanied by arbitrarily many isolated variables.

## 2. Full constructive proof of two-colorability

**Theorem A (subcubic nonregular incidence).** Under the equivalent conditions
above, F has Property B: a coloring c : X -> {0,1} for which every hyperedge
contains both colors.

**Step 1: a system of distinct representatives.** Form the incidence
bipartite graph with hyperedges on the left and variables on the right.
Section 1 gives |U(S)| >= |S| for every S, including the empty collection.
Hall's marriage theorem therefore gives an injection

    r : F -> X, with r(T) in T.

The variables r(T) will own their hyperedges. Put A = image(r), and call
X \ A the free variables. Each nonempty incidence component has a free
variable, since its variable count is strictly larger than its hyperedge
count. Hall's theorem is the only nontrivial general theorem invoked here.

**Step 2: the dependency digraph.** For each hyperedge T, draw two directed
arcs from its representative r(T) to the other two variables of T. Free
variables have no outgoing arcs. Every variable can reach a free variable.

To prove the last statement, suppose Z is the nonempty set of variables that
cannot reach any free variable. Every z in Z is matched, so it owns a unique
hyperedge T_z. Both out-neighbors of z also belong to Z. Therefore the |Z|
distinct hyperedges T_z are all contained in Z. Applying strict Hall to
S = {T_z : z in Z} yields

    |Z| + 1 <= |U(S)| <= |Z|,

a contradiction. This also shows why merely having one free variable in the
whole hypergraph would not suffice without strict Hall for subcollections.

The equivalent empty-degree-three-core test is a convenient sufficient
condition, but a naive reverse greedy coloring of its deletion order is
not justified: two previously colored clauses at a degree-two variable
can demand opposite choices. The matching construction resolves this
consistency problem.

**Step 3: ranks and a parent map.** Let rank(x) be the length of a shortest
directed path from x to any free variable. This is a finite natural number.
Free variables have rank zero. A matched variable x = r(T) has positive
rank, and at least one of its two out-neighbors y satisfies

    rank(y) + 1 = rank(x).

Choose such a y as parent(x). For free variables set parent(x) = x. Then

    for all x in A: rank(parent(x)) < rank(x),
    for all T in F: r(T) in A, and r(T), parent(r(T)) both belong to T.

These are exactly the hypotheses supplied to the Lean certificate theorem.
The injectivity of r is needed to define a consistent parent for each owner;
it is not needed again by the generic certificate-to-coloring theorem.

**Step 4: color.** In this shortest-path construction one can simply set

    c(x) = rank(x) mod 2.

The representative of each hyperedge and its parent have consecutive ranks,
hence opposite colors. Each hyperedge is therefore nonmonochromatic. This
completes the proof of Theorem A. QED.

**A genuinely bounded certificate proof, allowing arbitrary strict rank
decrease.** The Lean draft does not assume ranks differ by exactly one.
For every k prove there is a total coloring c_k separating x from parent(x)
whenever x in A and rank(x) < k. At k = 0 this is vacuous. Given c_k, define

    c_(k+1)(x) = NOT c_k(parent(x)), if x in A and rank(x) = k;
                 c_k(x), otherwise.

For a new constraint with rank(x) = k, its parent has rank < k, so its parent's
color is retained. For an old constraint rank(x) < k, both x and its parent
have rank < k and both colors are retained. These are all constraints with
rank(x) < k+1. Taking k = 1 + max_{x in A} rank(x) proves the result.
The empty A case is included by using the finite supremum with default zero.

Finiteness of the ambient X is unnecessary in the certificate lemma;
finiteness of A is enough. This strengthens the requested interface without
introducing additional proof obligations for the finite graph application.

## 3. Graph consequence and the exact n-H(n) deduction

For a finite simple graph G, define its triangle hypergraph F_G as follows:

- variables are graph edges;
- a hyperedge is the three-edge set of a graph triangle.

The degree of a variable uv is exactly the graph edge's triangle multiplicity
`|N(u) intersect N(v)|`. Two distinct graph triangles share at most one graph
edge, although Theorem A does not require this linearity.

**Theorem B.** Suppose every graph edge is in at most three triangles, and
each incidence component containing a triangle has some edge in one or two
triangles. Then G has an edge two-coloring with no monochromatic triangle.

**Proof.** The hypotheses are exactly Theorem A applied component by
component to F_G. Edges in no triangles can receive any color. QED.

**Corollary B1.** If G is also K4-free, then

    tau(G) <= |V(G)| - H(|V(G)|).

**Proof without any numeric information about H.** Call the two colors red
and blue. Color every edge in zero triangles red. Form the spanning graph R
consisting of the red edges. R is triangle-free. By the definition of H(n),
R has an independent set S of size at least H(n). Set T = V(G) \ S.

In a K4-free graph, every maximal clique of size at least two is either a
triangle or an edge in no triangle. Each triangle has a red edge, so it
cannot be contained in S, which is independent in R. Every maximal edge is
itself red, so it too cannot be contained in S. Thus T meets every relevant
maximal clique, and |T| <= n-H(n). This is the exact target bound. QED.

**Scope relative to the residual steps.** This proves a structural subclass
of `...cliqueFree_four.R2.H2`, including graphs with edges in exactly three
triangles. It does not prove that residual universally. It uses neither its
neighborhood threshold nor H(n) >= 10. The selected maximum-degree-eight
edge-coloring residual is likewise not claimed solved in general.

## 4. Further regular components handled by a local link

**Theorem C.** Theorem B remains true if each incidence component C is either:

1. nonregular, as above; or
2. regular, with all graph edges in exactly three triangles, and its edge
   subgraph G_C has a vertex v for which G_C[N_{G_C}(v)] is bipartite.

Here G_C has exactly the graph edges belonging to C. Its triangles are exactly
the triangle hyperedges in C: any triangle sharing an edge with C has all
three edges in C.

**Proof of the regular case.** Delete v and all graph edges incident to v.
Every nonempty incidence component of the remaining triangle hypergraph is
nonregular. Indeed, if a residual component were regular of degree three,
every one of its variable edges would retain all its three original triangle
incidences. Thus it would be closed under all original incidences, making
it an entire original component, contrary to the connectedness of C and the
fact that at least one edge of C was deleted.

Theorem A colors the remaining edges; any remaining edge in no residual
triangle can be colored arbitrarily. Choose a bipartition of the link of v.
Color vx by the side containing x. A triangle containing v has its other two
vertices on opposite sides of the link, so its two incident edges at v have
opposite colors. All other triangles retain their valid coloring. QED.

A link whose every connected component becomes bipartite after deleting at
most one edge also suffices: after choosing such a side assignment, flip
all sides in a link component if its one exceptional edge would complete
a monochromatic triangle at v. However, in a regular degree-three triangle
component every vertex of this link has degree three. A cubic graph cannot
have a bipartition with exactly one internal edge: counting degrees on its
two sides would give 3(|L|-|R|) = 2 or -2. Thus this apparent one-edge
strengthening collapses to bipartiteness in the regular case.

## 5. Reproducible examples beyond a degree-seven bound

`check_certificates.py` constructs and checks the coloring, rather than just
testing a Boolean satisfiability oracle. Full edge colorings, Hall matching
witnesses, ranks, and component statistics are in `certificates.json`.

### A. Three-page book

Take an edge ab and three independent common neighbors. Its central edge is
in three triangles; each other edge is in one. Its triangle hypergraph is
connected and nonregular, so Theorem B applies. This explicitly extends
maximum edge multiplicity two. A book with four or more pages falls outside
Theorem B's degree hypothesis, though it is trivially edge-colorable and can
also be obtained by an independent blowup of a triangle.

### B. A 21-vertex 8-regular example for Theorem B itself

Take vertices (p,i), with p in Z/3Z and i in Z/7Z. Add edges

    (p,i)--(p+1,i+d),  d in {0,1,2,3},

with coordinates reduced modulo 3 and 7. The graph is tripartite, hence
K4-free, and each vertex has four neighbors in each other part, hence degree
eight. An edge with directed difference d is in respectively

    1, 1, 2, 3 triangles for d = 0, 1, 2, 3.

This follows by counting x,y in {0,1,2,3} with d+x+y = 0 mod 7.
The script checks all incidences and finds eight triangle-incidence
components, each with a boundary variable of degree below three. It has
84 graph edges and 49 triangles. A graph whose every vertex has degree eight
is not seven-degenerate. Thus this is a concrete separation from a theorem
restricted to seven-degenerate graphs. The general proof does not rely on
the finite computation.

### C. All edges at multiplicity three, degree twelve

Let P be the Petersen graph and L(P) its line graph. Replace each vertex of
L(P) by an independent set of size three, joining modules completely where
the corresponding vertices of L(P) were adjacent. The resulting graph has
45 vertices, all of degree twelve, and every edge is in exactly three
triangles. It is K4-free. Its triangle-incidence components are copies of
K_{3,3,3}, one for each vertex of P, and each has bipartite links. Theorem C
applies. The script checks 270 edges and 270 triangles and all ten components.

## 6. Independent blowups preserve the exact comparison method

**Proposition D.** If a graph Q has an edge two-coloring with no monochromatic
triangle, every blowup replacing its vertices by nonempty independent sets
has such a coloring: give every edge between two modules the color of the
corresponding edge of Q.

**Proof.** Every triangle in the blowup uses three distinct modules whose
base vertices form a triangle of Q. Its three colors are the colors of that
base triangle. QED.

K4-freeness is also preserved: a clique uses at most one vertex from each
independent module and projects injectively to a base clique. Applying the
red comparison argument at the blowup's **actual order N** gives
`tau(blowup) <= N-H(N)` without requiring any formula relating H(N) to H(n).
This is a transfer of the coloring certificate, not a claim that the bare
numerical inequality for Q automatically transfers under substitutions.

For example the fourfold independent blowup of L(P) has 60 vertices, all of
degree sixteen, and all edges in four triangles. The script verifies the
pulled-back coloring on all 640 triangles. More generally arbitrarily large
uniform blowups give arbitrarily large minimum degree within the exactly
bounded class. This supplies a second way to go beyond a fixed degeneracy
bound, and goes beyond edge triangle multiplicity three as well.

## 7. Limits and a small counterexample to an unsafe strengthening

The connected nonregular theorem proves existence of a coloring. It does
**not** imply that arbitrarily precolored boundary variables can be extended.
This distinction matters when trying to glue independently solved pieces.

The Fano plane, on variables 1,...,7, has clauses

    123, 145, 167, 246, 257, 347, 356.

It is a regular linear 3-uniform hypergraph of maximum degree three and has
no proper two-coloring. Removing clause 123 produces a connected nonregular
subcubic hypergraph. Every proper coloring of the remaining six clauses has
c(1) = c(2) = c(3); otherwise adding 123 would color the Fano plane. There
is a coloring: color 1,2,3 red and all others blue. Therefore a precoloring
such as c(1)=red, c(2)=blue cannot be extended, despite strict Hall expansion.
The script enumerates all 128 colorings and finds ten proper colorings of
the six-clause system, all with that boundary equality.

For completeness, the Fano plane's non-two-colorability has a short proof.
Choose a largest color class, of size at least four. A subset of the Fano
plane containing no line has size at most four; if it has size four, its
complement is a line. To verify both assertions, identify the points with
the seven nonzero vectors of F_2^3 and lines with triples summing to zero.
For a line-free subset A, fix a in A. The distinct vectors a+b for b in
A\{a} are all outside A, so |A|-1 <= 7-|A| and |A| <= 4. If |A|=4,
there are three outsiders; each outsider is the sum of exactly two of the
six unordered pairs from A, so the sum of all four vectors of A is zero.
All seven nonzero vectors sum to zero, so the three outsiders sum to zero
and form a line. Thus every two-coloring has a monochromatic line.

This is **not a graph counterexample**. The Fano plane cannot occur even as
a subhypergraph of the triangle hypergraph of a simple graph. Every pair of
its variables appears in a clause, so all seven hypothetical graph edges
would be pairwise incident. A family of at least four pairwise incident
edges in a simple graph must be a star: after taking ab and ac, an edge
avoiding a would have to be bc, and no fourth edge meets all three. But no
three edges of a star form a graph triangle. Therefore the Fano obstruction
is unrealizable here.

No proof is claimed for all regular subcubic triangle-incidence components
with nonbipartite links. The Hall argument reaches a precise obstruction:
a closed 3-regular incidence component has equally many variables and
clauses, so a full matching has no free root. Other ideas are required there.
Nor does this work claim to solve the maximum-degree-eight residual, the
full K4-free Erdos151 problem, or any numeric Ramsey/H statement.

## 8. Verification record and provenance

The local command used was:

    D:/Anaconda3/envs/selfcontrol/python.exe scout-combinatorics/check_certificates.py

It completed successfully. The script checked every subcubic 3-uniform
hypergraph on at most five labeled variables: 341 hypergraphs passed the
degree filter, and 320 of their nonregular components were colored by the
algorithm. It additionally checked 387 nonregular components from 400
reproducibly generated larger instances. These finite checks are diagnostic
evidence, not substitutes for the proofs in Sections 1-4.

The matching algorithm, construction of ranks, proper coloring, K4-freeness,
graph counts, and blowup coloring were checked with standard-library Python.
No third-party package installation was needed. These Python checks do not
establish a Lean verdict. The later core Lean compilation and axiom audit
are recorded in `../verification/local-core-check.json`.

The strict-Hall hypergraph argument is supplied self-contained; no global
novelty claim is made. The material read from the problem JSON is input
context rather than a theorem imported as an established mathematical fact.

The selected residual IDs read were:

- `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2`;
- `Erdos151.erdos_151.variants.cliqueFree_four.R3.H2`;
- `Erdos151.erdos_151.variants.cliqueFree_four.R3.H2.R1.H2`;
- `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H1`.

## Literature correction after the independent derivation

The nonregular subcubic 3-uniform hypergraph theorem is established literature,
not a new theorem of this session. It is explicitly attributed to Henning and
Yeo (2013) as Theorem 2.3 of Janicova, Madaras, Sotak and Luzar,
*From NMNR-coloring of hypergraphs to homogenous coloring of graphs*, Ars
Mathematica Contemporanea 12 (2017), 351–360, printed p.354.
The original reference is M. A. Henning and A. Yeo, *2-colorings in k-regular
k-uniform hypergraphs*, European Journal of Combinatorics 34 (2013),1192–1202,
DOI 10.1016/j.ejc.2013.04.005. The 2017 direct download failed; no archived-paper claim is made. Theorem 9 and its proof in the original 2013 publisher-hosted paper were subsequently checked through the search reader. Theorem 9 states precisely the nonregular subcubic 3-uniform result; its proof invokes Seymour's minimally non-bipartite hypergraph theorem. The full 2013 paper was not downloaded.
The Hall/parent proof above is an independent derivation and useful certificate
construction; novelty is not asserted for its conclusion. At the initial handoff,
the Lean draft covered only explicit rank certificates. The later `StrictHall.lean`
now contains the full strict-Hall-to-rank construction, and
`../StrictHallToTransversal.lean` gives its graph application. The actual central
kernel verdict is recorded in `../verification/local-core-check.json` with source hashes.
The 2026-12-01 addition `../IncidenceProgress.lean` now formalizes the
incidence-counting bridge under an explicit low-degree-element hypothesis
for every nonempty intersection-closed subfamily, including general uniformity k.
It does not prove equivalence with a `ConnectedComponent` formulation or
handle the regular incidence components. See `../README.md` and the separate
local incidence receipt for its exact scope.
