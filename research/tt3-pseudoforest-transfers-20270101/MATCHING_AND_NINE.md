# Two exact extensions: nine-base Hamiltonian leaves and matching reversals

**Research stage 26 (N87).** These are stronger integral subfamilies of Yuster's target; they are not a general solution. See [stage 25](README.md) for the pseudoforest transfer and background.

## 1. Every order-nine tournament has a Hamiltonian leave

A TT3 packing consists of arc-disjoint transitive triples. Every tournament on nine vertices has a nine-triple packing whose unused underlying edges form a single **Hamiltonian cycle**. This is stronger than the [previously certified ordinary value](https://github.com/05oz/certify/blob/main/tt3-paper/note.md), which asks for nine triples without restricting the shape of the leave.

The independent enumeration begins with one class on one vertex and extends every order-(j−1) representative by all directions at a new vertex. A canonical form refines ordered classes by counts of out-neighbours in each cell; while a cell has size >1, it tries all choices of an individualization, and takes the least adjacency word among final ordered labelings. Refinement and branching are invariant under isomorphism, and equal final words witness isomorphism. Every order-j tournament comes from an order-(j−1) class and such an extension. This gives exactly 191,536 classes at order nine, matching the prior independent count.

For each class, the search branches on an unused arc: either put an available TT3 through it into the packing, or fix the arc to remain unused. A candidate cannot touch a vertex whose current leave degree is already 2, because its degree must remain at least 2 in the final Hamiltonian leave. If two fixed incident arcs already remain at a vertex, any other live incident arc must be packed. These are necessary restrictions. After nine triples the residual degrees are even, at least 2, and sum to 18; direct traversal checks whether the leave is connected. The program also verifies all three actual directed arcs at each returned triple and checks arc disjointness from scratch. All 191,536 instances succeeded with a single 9-cycle; no fallback to a weaker 2-factor was needed. The complete run took 24.450 s and 5,927,944 search nodes, with EXIT 0.

The attachment to [stage 25's substitution lemma](README.md) is immediate: the base leave has no tree component, so **every uniform blow-up of any order-nine tournament**, with arbitrary internals in its nine modules, has a packing of size exactly B(9m)=9m(9m−3)/6. This is an exhibited size, not an upper bound for every such tournament. For odd m, the lifted leave can itself be Hamiltonian: the residual round-robin matchings around the base 9-cycle can be chosen so that their composition is an m-cycle. For even m, the residual leave is a connected unicyclic graph with a 9-cycle, by the spare-colour construction. The standalone audit literally checked 126 such lifts (193,914 triples).

## 2. Matching reversals: all parities and reversal counts

Let A,B,C each have m vertices, with initially A→B→C→A and arbitrary tournaments inside the parts. Reverse exactly s arcs in one interface, and require the reversed arcs to form a matching. Define B(n)=max(0,ceil(n(n−3)/6)). The exact packing optimum is

- **B(3m)+s if m is odd;**
- **B(3m)+min(s,m/2) if m is even.**

The first upper bound is B(3m)+s: every transitive triple using all three modules consumes a reversed arc, and each other triple consumes an interior arc. For m even the underlying tournament has odd degree at every vertex. Removing any triangle subtracts degree 2 from each of its three vertices, so the leave has odd degree at every vertex, at least 3m/2 unused arcs. This gives the upper bound B(3m)+m/2. Stage 25 attained these bounds for odd m for every s and for even m with s≤m/2.

### Saturation for even m and s>m/2

Write m=2k and t=s−k. Without loss, only A–B is reversed. Exactly k reversed arcs will be reserved for extra transitive triples with distinct C apices; the t other reversed A endpoints will be used safely in the pack of internal A edges. All other B and C packing uses only the usual matching-reservation argument and is unaffected by the A–B orientation.

Pair 2t reversed A endpoints. In each pair select the internal winner for the reserve set R and the loser for the extra set. Put all unpaired reversed endpoints into R, so |R|=k. A successful internal colouring of K_A needs these two features:

1. There are k deficient colours, each used on k−1 edges, and each missing one member of R and one nonreserved vertex. Match each deficient colour to the B endpoint of its missing reserved A vertex's reversal. Thus the k reserved reversed cross arcs are all spare.
2. The other k colours are perfect matchings, and the t selected winner→loser edges have pairwise distinct perfect colours. Match each such colour to the B endpoint of its loser's reversal. Then the only A-edge triangle using this extra reversed arc uses an internal edge w→u into the extra endpoint u: with the B apex b its directions are w→b, b→u, w→u. Hence it remains transitive. Assign all remaining perfect colours to the other B vertices.

Here is how to obtain that colouring. Partition A into two k-sets, and use perfect colours between them (a Latin edge-colouring of K_(k,k)). Allocate deficient colours to complete graphs within these two k-sets.

- **k odd.** Put the k reserved vertices on one side and the other vertices on the other. Combine the standard near-perfect matching colours of the two k-sets, so each deficient colour misses one reserved vertex and one unreserved vertex. The t selected edges form a matching across the two sides. The cyclic Latin square of odd order has a transversal, so place the matching on distinct-colour transversal edges by relabeling endpoints.
- **k even, k≥4.** Place the t winner/loser pairs across the two sides and distribute the winners as evenly as possible, then place the remaining reserved and unreserved vertices so each side has k/2 of R. In each side equitably k-edge-colour K_k. Exactly k/2 colours are deficient, each missing two vertices, with disjoint missed pairs. Use complementary sets of deficient colour names in the two sides, so every combined colour misses precisely a pair in one side. Relabel each pair inside its side to contain one reserved vertex. A Latin square of even order k≥4 with a transversal exists by prolonging the odd cyclic square of order k−1 along one transversal; an offset-one transversal disjoint from it remains and extends through the new bottom-right cell. Thus between sides the t selected winner→loser edges can again receive pairwise distinct perfect colours.
- **k=2.** If t=1 any bipartite Latin colouring is sufficient. For t=2 every A vertex is a reversed endpoint. Choose a directed two-edge path r→u→v in A, with fourth vertex w. Let R={r,w}, extras {u,v}, and the two sides {u,w}, {v,r}. The two selected incoming edges r→u and u→v share u, so any proper bipartite colouring gives them distinct perfect colours. Internal deficient colours are exactly as in the even construction. This also proves the argument does not need a nonexistent transversal in the order-two Latin square.

Finally reserve the k required B–C and C–A partial matchings, using the equitable-colour method from stage 25, pack all remaining within-module edges, and add the k three-module triangles. The exhibited size attains the degree-parity upper bound; the leave is necessarily a perfect matching.

## 3. Reproduction and boundaries

- `node audit_nine_leaves.js` reruns the complete order-nine census and direct validation. `node audit_nine_lift.js` exercises the uniform construction.
- `node audit_even_saturated.js` checks 259 beyond-threshold even patterns (89,340 triples), including all 64 labelled internal orientations of the A module in the m=4, s=4 exception.
- `lean TT3LiftAudit.lean` checks the four earlier scalar/structural declarations and two added statements (the arithmetic degree-parity bound and a finite directed two-path table on four vertices). The pinned local verification succeeded without sorryAx, but it is not a formalization of the whole packing theorem.
- No CircleCI, Colab, original stock checker or official PR was used. No solution of the unrestricted integral conjecture is claimed.
