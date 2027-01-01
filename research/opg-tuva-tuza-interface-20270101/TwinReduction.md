# Sharp local removal for adjacent twins with a small common boundary

Tuza N101, research stage 22. This is a local reduction in arbitrary finite simple graphs, not merely a maximum-degree or split-graph result. It does not settle the official root conjecture. The public control data are [McKay's catalogues of order-seven and order-eight graphs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html). The induction is in [Puleo's reducible-set framework](https://arxiv.org/abs/1308.2211), Definition 4.2 / Lemma 4.3; we claim no historical priority for the twin specialization.

## 1. The interface and the lifting argument

Let x,y be distinct vertices with the same neighbors outside {x,y}, namely S, and let H=G[S]. They need not have any common neighbors elsewhere, by definition. Let J consist of H plus both sets of spokes to S; include xy when the twins are adjacent. Every triangle involving x or y lies in J.

A two-vertex local certificate is a triangle packing P in J and an edge set X of J satisfying:

1. X meets all triangles of J that contain x or y.
2. Every packed edge with both ends in S belongs to X.
3. |X| ≤ 2|P|.

P may contain triangles wholly within S. Condition 2 therefore does real work; merely covering the private triangles cannot justify extending an independent packing of the outside graph. Put G'=(G−{x,y})−(X∩E(H)). Then no edge used by P remains in G'. A packing of G' lifts by union with P, and a cover of G' lifts by union with X. In particular,

    τ(G) − 2ν(G) ≤ τ(G') − 2ν(G').

All applications below use a strictly smaller graph. A vertex-minimal counterexample cannot contain adjacent true twins of degree at most nine. A vertex-minimal counterexample also cannot contain nonadjacent false twins of degree at most eight. The degree here is the degree of the twins, not of every graph vertex. Attachment to a previously verified edge-deletion-closed graph is also possible: add any number of mutually nonadjacent outside modules, each a pair of twins with a common boundary contained entirely in the unchanged base vertex set. Reduce modules in any order; boundary-edge deletions do not change the remaining modules' spoke sets. This does not assert closure under arbitrary four-vertex separators or arbitrary deletions of module spokes.

## 2. Verified certificates

For D⊆E(H), take a minimum vertex cover U of H−D. Use D, both spokes xu,yu for every u∈U, and xy when adjacent, for X. This covers all triangles incident to the twins. Search for a packing of size at least ceil((|D|+2|U|+δ_xy)/2) in the graph whose boundary edges are exactly D. A success is verified directly on its full edge set, checking that all packed base edges are bought and that every private triangle is hit.

* Adjacent: order 8 exhausts 12,346 boundary isomorphism types. Every type has a certificate. Both implementations bought all boundary edges for 12,288 types; the other 58 require a different witness in these searches. The same JS method exhausts all orders 2–7 as well. For order 0 take P=X=∅; at order 1 the single triangle is packed and covered by xy.
* Nonadjacent: all 12,346 order-eight types are again certified independently in JavaScript and Python, of which 12,277 in each passed with all boundary edges bought. The all-order JS checks show exactly 1,044 order-seven cases and all smaller orders 2–6; orders 0 and 1 have no private triangle. The two witness searches additionally try sub-stars as residual graphs in the nonadjacent case.
* The JS implementation generates the graphs from scratch by extending all previous representatives by one vertex in all possible ways and canonizing under all permutations within degree classes. The exact count and explicit handling of all extensions justify exhaustiveness. The Python implementation instead reads the canonical catalogue from ANU and uses a separate low-degree-vertex packing recursion. Neither proof uses an unverified optimum for an accepting instance.
* For instance at the complete boundary K8 with true twins, the JS witness buys the 21 edges of K7 on {1,…,7}, the twin edge 89, and both spokes to boundary vertex 0. This costs 24. Its twelve triangles are
     
      089, 128, 348, 568, 135, 147, 169, 246, 367, 239, 257, 459.
     
  The packed triangles wholly inside the boundary use only the bought K7 edges. These are witnesses, not claims of global optimality.

## 3. Sharpness for adjacent twins: complete boundaries of order at least nine

The nine-neighbor obstruction is a failure of this local certificate, **not** a Tuza counterexample: the entire local graph is K11.

Assume H=K_s, with both twins adjacent, and suppose a local certificate exists. Let d be the number of bought boundary edges and c the number of bought private edges. In P let m be the number of triangles with exactly one twin, h the number of entirely boundary triangles, and δ∈{0,1} the number containing both. The local conditions give

    d ≥ m+3h,   d+c ≤ 2(m+h+δ),   m+δ ≤ s.

At each twin the m triangles use pairs of spokes and δ consumes one additional spoke. If ε=s mod 2, this proves m+2δ≤s+ε (if δ=1 then m≤2⌊(s−1)/2⌋; if δ=0 then m≤2⌊s/2⌋). Consequently

    c+h ≤ s+ε,   d+3c ≤ 4s+2ε.

### Not buying xy

Every triangle xya then requires at least one of its two spokes bought, so c≥s. The two sets of unbought-spoke endpoints are disjoint and have total size 2s−c. Because H is complete, all pairs within either of those sets must be bought. For s=9, c is 9 or 10; the balanced lower bounds on d are 16 and 12, whereas the displayed upper bounds are 11 and 8. For s≥10, the minimum sum of the two binomial coefficients at total size s−ε is already greater than s+2ε (even case lower bound 20 at s=10; odd case 20 at s=11; the lower increments dominate). This contradicts d≤s+2ε.

### Buying xy

For fixed D⊆E(H) of bought boundary edges, the spokes at each twin must independently be a vertex cover of H−D. Replace both spoke sets by the smaller of the original two, decreasing cost if needed. This does not affect P or D, and preserves the triangle cover because xy is bought. If u boundary vertices have neither spoke bought, then c=1+2(s−u) and D contains the clique K_u. Hence

    u ≥ ceil((s+1−ε)/2),  binom(u,2) ≤ d ≤ 6u−2s+2ε−3.

At s≥10 the bound is impossible already at the smallest permitted u: in the even case the right side there is s+3, in the odd case s+2, both below binom(u,2) (base s=10 or 11). Increasing u grows the binomial by at least six per step, never erasing the gap.

For s=9 let e=d−binom(u,2) count bought boundary edges outside K_u. The only rows are:

| u | c | allowed e |
|---|---:|---:|
|5|9|0,1|
|6|7|0,1,2|
|7|5|0,1,2|
|8|3|0,1|

Any P must be a packing in J_D, the graph with exact boundary D and all original spokes plus xy. In a graph any triangle uses two incident edges at each of its three vertices. The two twin degrees in J_D are 10 and each other degree is degree_D+2. Thus a packing can have at most floor((19+d−o(D)/2)/3) triangles, where o counts odd vertices in D. If u is odd, e=0 gives o=0 and e=1,2 force o≥2; if u is even, e=0,1 give o≥u and e=2 gives o≥u−2 (each added edge has at least one endpoint outside the old clique). Comparing this bound with ceil((d+c)/2) rules out every row except u=7,e=0. This finite comparison is kernel-checked in the small Lean audit.

In that one row the graph is K9 on the twins plus U, with two other vertices linked only to the two twins. Any triangle containing either other vertex uses xy; at most one can be packed. If none is packed, the K9 has at most 12 triangles in a packing by edge count; if one is packed, the remaining K9−xy has at most floor(35/3)=11, again at most 12 in total. But the bound needs 13. Thus all complete boundaries with s≥9 forbid this certificate, and the universal adjacent bound s≤8 is sharp for this local rule.

As a separate tiny check, there can also be no false-twin local certificate at H=K9: with no central edge, symmetry gives c=2(9−u), m≤8, d+3c≤32. Therefore u≥5 and binom(u,2)≤6u−22; for u=5,6,7,8,9 this fails. Thus the largest universal boundary cap for this rule is exactly eight in the nonadjacent case as well; no assertion is made about all individual larger boundaries.

## 4. Reproduction and scope

* `node audit_twin_modules.js 8 true` and `node audit_twin_false8.js 8 false` generate and check the certificate universes; the former also audits order seven with `7 false`.
* `python audit_twin_catalogue.py 8 adjacent PATH_TO_graph8.g6` and `python audit_twin_catalogue.py 8 false PATH_TO_graph8.g6` independently check the two largest certified universes. Catalogues are linked above; their exact checksums are in the log.
* `node audit_twin_obstruction.js` independently enumerates all 389 remaining candidate D sets in the K9 true-twin obstruction and checks that no required packing exists. The full obstruction also has the paper argument above.
* `TwinTuzaAudit.lean` contains six stock Init arithmetic or finite bridges, not a full graph formalization or original checker run. No public official PR or remote CI.
