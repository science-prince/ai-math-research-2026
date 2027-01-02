# Four sharp 16-vertex graphs are excluded as Tarsi counterexamples

This concerns Tarsi's [forest plus 2-degenerate conjecture](https://lefttosolve.com/p/opg-coloring-the-union-of-degenerate-graphs).
It excludes a particular equality family, **not every 16-vertex graph**
and not an official reduction leaf. No Lean or original stock checker
claim is made.

A minimum counterexample, if it has 16 vertices, is an edge-disjoint
union with 44 edges and is 6-critical: this is the edge bound and
Ore exclusion already recorded in [the preceding stage](https://github.com/science-prince/ai-math-research-2026/blob/7e046282269c6463f7ea45f8fd853d91a84922ad/research/opg-coloring-the-union-of-degenerate-graphs/20270101-fibre-core-lifting/Paper.md).
At precisely this order and size, Kostochka and Yancey's sharp
3-connected 6-critical family gives four different graphs, by their
[Construction 58 (Toft) and Construction 60](https://arxiv.org/abs/1408.0846).
Here we show **all four are nondecomposable** into a forest and a
2-degenerate graph. Moreover **every one of their 176 single-edge
deletions is decomposable**. So they are four minimal forbidden graphs
for that edge decomposition class, not counterexamples to 5-colourability
of the class.

## The four graphs

Two cliques U,V each have five vertices. Make all four cross edges
between their first two vertices; a vertex w adjoins the other three
vertices in each clique. This is H_{6,2}, the 11-vertex, 30-edge seed.
Delete u₁v₁ and add a new five-clique X, partitioned into three
nonempty parts of sizes a,b,c with a+b+c=5. Each member of X has one
old neighbour: u₁, v₁ or w according to its part. There are 16
vertices and 44 edges, and the hypotheses of Construction 58 follow
from Claim 61 of the cited paper.

The swap of U and V interchanges a,b. The four types are
(3,1,1), (1,1,3), (2,2,1), and (1,2,2). They are pairwise
nonisomorphic. Their sequences of degrees larger than five are
(8,7,6,6,6), (9,6,6,6,6), (7,7,7,6,6), and (8,7,6,6,6).
In the two repeated cases the unique degree-eight vertices
are in ten and seven triangles, respectively, by counting the
edges induced by their neighbours.

## Why the CNF is exact

For each edge use one Boolean, with true meaning red (forest) and
false meaning blue. In each layer choose a total order on the
vertices. The variables for pair order are antisymmetric by
construction, and the two forbidden directed 3-cycles for every
three vertices make this strict order transitive. A fresh directed
indicator is exactly the conjunction of the edge having this
layer and its tail preceding its head. Pair clauses allow at most
one red forward edge at each vertex; triplet clauses allow at
most two blue ones. These constraints are necessary and sufficient:
a forest has a leaf-first order and a 2-degenerate graph has a
degree-at-most-two elimination order. Conversely each induced
subgraph's earliest vertex meets the required degree bound.

The original instances also include two redundant sharp-count
constraints, each justified without using a SAT result:

1. Each intact K₅ contains at most four red edges and at most
   seven blue edges (the size bound for a 2-degenerate graph).
2. The induced old 11-vertex graph has 29 edges, saturating the
   ten-red and nineteen-blue bounds, while the full graph's
   44 edges saturate fifteen red and twenty-nine blue. Hence
   precisely five red edges have an endpoint in X.

For single-edge deletions we do not add sharp-count constraints.
Every solver model was independently checked by literal forest
cycle prevention and blue degree peeling, not by trusting its
internal order assignment.

## Proof-bearing computation

Four UNSAT answers are backed by text LRAT certificates, not only
solver exit codes. The independent verifier check_lrat_rup.cc does
not call CaDiCaL. For an added clause it assumes all its literals
false, follows only already established positive-hint clauses, and
checks an explicit unit-propagation contradiction. This proves the
new clause from the earlier ones; deletion of old clauses cannot
invalidate derived clauses. Any negative/RAT hint is refused by this
particular verifier. All four certificates are pure RUP and derive
the empty clause. In total: 921,165 verified additions and
10,047,965 positive hints. A corrupted positive-hint certificate
is rejected by the control.

The four raw proof files are about 116 MiB total and are not
duplicated in this draft; the exact proof and CNF SHA-256 values,
standalone generator/verifier, commands, and raw successful
verification logs are included. Regenerate with the Lean 4.33.1
toolchain's CaDiCaL 2.1.2 binary, or a compatible LRAT generator.
The model witnesses for all 176 single-edge deletions are embedded
in the portable replay log and have a standalone independent verifier.

This covers only the first Toft graft on the sharp seed. It adds no
priority claim about the construction, proves no bound excluding
all remaining 16-vertex critical graphs, and neither the general
Tarsi conjecture nor an official H1 has been settled here.
