# Exact eight-vertex local-link boundary

**Minimum nonadaptable edge count: 10.** There are exactly **three** edge-minimal
nonadaptable triangle-free graphs on eight vertices, all with ten edges.
Of all **410** isomorphism classes, **403** are adaptable and **7** are not.
The 266 classes with at most nine edges are all adaptable.

For every triangle-free graph on **at most eight vertices**, the following are
equivalent:

1. Every symmetric Boolean edge-coloring has an adapting Boolean vertex assignment.
2. None of F1, F2, F3 below embeds as an **ordinary subgraph**.
3. Every connected component becomes bipartite after deleting at most one edge.
4. The whole graph becomes bipartite after deleting at most one edge.

The component/global equivalence uses the fact that a triangle-free nonbipartite
component has at least five vertices, so two such components cannot fit here.
Adding isolated vertices extends the order-eight classification to smaller orders.

## Three minimal obstructions

All use vertices 0,...,7. The graph6 strings are our local canonical encodings,
not names from a standard published canonical-labeling convention. A bad mask's
bit k is the color of edge k in the edge order in `obstruction-certificates.json`.

| ID | graph6 | Structure | Degree sequence | All bad color masks |
|---|---|---|---|---|
| F1 | `G?Ce^_` | Four-path theta(2,2,3,3) | 2,2,2,2,2,2,4,4 | 361,421,602,662 |
| F2 | `G?LTMO` | K4 with a four-cycle subdivided once on each edge | 2,2,2,2,3,3,3,3 | 230,345,451,572,678,793 |
| F3 | `GKCiSK` | K4 with a perfect matching subdivided twice on each edge | 2,2,2,2,3,3,3,3 | 172,323,492,531,700,851 |

Their branch paths, each listed from endpoint to endpoint, are:

- **F1**: 6-0-7; 6-1-7; 6-4-3-7; 6-5-2-7.
- **F2**: 4-7; 5-6; 4-2-6; 4-3-5; 5-1-7; 6-0-7.
- **F3**: 4-5; 4-6; 5-7; 6-7; 4-3-0-7; 5-2-1-6.

F1 is a graph with four internally disjoint paths, not the usual three-path
theta convention; the notation theta(2,2,3,3) is explicitly defined here.
F2 and F3 are two different subdivisions of K4. F2 subdivides all four edges
of a four-cycle once. F3 subdivides the two edges of a perfect matching twice.

F2 and F3 are contained in M8; F1 is not, since F1 has degree-four vertices
and M8 is cubic. Among the 66 ways to delete two edges from M8, exactly six
leave a nonadaptable graph: two copies of F2 and four of F3. These are C8 with
two opposite chords retained; their 36 bad colored patterns are recorded in
`m8-deletion-analysis.json`. Full M8 coloring/orbit classification is left to Topic12.

Every bad coloring listed above is a **clause-minimal** unsatisfiable monotone
2SAT instance: all 256 assignments fail, while removing any one of its ten
clauses has an explicit satisfying assignment. More strongly, every single-edge
deletion of each underlying graph is adaptable for **all** 512 remaining
colorings. The thirty complete assignment tables contain 15,360 byte entries.
This distinguishes minimality of an uncolored graph from minimality of a
particular colored formula. No claim is made that every clause-minimal formula
on a larger, non-minimal underlying graph has ten clauses.

For an independent SAT tool, `F1.cnf`, `F2.cnf`, and `F3.cnf` contain one bad
instance each. Each edge of color zero gives `(x_u or x_v)`, and color one gives
`(not x_u or not x_v)`. All sixteen bad patterns have implication-path UNSAT
certificates and ten deletion witnesses in `obstruction-certificates.json`.
The implication rule is `(u,c) -> (v,1-c)` along a color-c edge; paths in both
directions between `(v,0)` and `(v,1)` certify contradiction.

## All seven bad representatives and explicit embeddings

In a vertex-map string, character v is the image of source vertex v. These
maps preserve edges; nonedges need not be preserved. The two 12-edge bad graphs
include M8 (`G@Umf?`) and a different graph (`G?Ku^_`).

| Target graph6 | Edges | 28-bit graph mask | Source ID: vertex map |
|---|---:|---:|---|
| `G?Ce^_` | 10 | 33133056 | F1: 01234567 |
| `G?LTMO` | 10 | 41069312 | F2: 01234567 |
| `GKCiSK` | 10 | 204034572 | F3: 01234567 |
| `G@TclO` | 11 | 45390496 | F2: 02314567; F3: 01472356 |
| `G?CmnO` | 11 | 49664512 | F1: 01243567 |
| `G@Umf?` | 12 | 15062688 | F2: 12560347; F3: 31460572 |
| `G?Ku^_` | 12 | 33141504 | F1: 01234567 |

The bad edge-count distribution is 3 at ten edges, 2 at eleven, and 2 at twelve.
The bipartization-number distribution for the complete 410-graph list is
303 at zero, 100 at one, and 7 at two. Thus there are **no adaptable exceptions
requiring two edge deletions** at this order.

## Consequence for the existing R3 core bound

The numerical lower bound of ten link edges / triangles is **sharp for local
adaptability**. A stronger universal core bound would need additional global
compatibility arguments, not just this local edge count.

There is nevertheless an exact refinement at a degree-eight obstructive core
vertex: its link must be one of the seven rows above, must contain one of F1/F2/F3,
has **10-12 edges**, and every link degree lies in **2-4**. Consequently each core
edge incident with that vertex belongs to 2-4 core triangles. A degree-eight
link with at least thirteen edges is adaptable. Equality at ten edges restricts
the link exactly to F1/F2/F3. Nothing here classifies links of order nine or more,
or proves or refutes the full Erdos151 K4-free conjecture.

## Why the finite classification is exhaustive

`research.py` generates graphs by adding edges to the fixed **eight-vertex**
empty graph. It adds an edge precisely when the endpoints have no common
neighbor, and merges isomorphic graphs by exact individualization/refinement.
No enumeration at order seven was performed.

The separate verifier imports none of the generator code. It checks all
**3,886** edge-addition transitions using explicitly stored vertex permutations.
The list contains the empty graph and is closed, up to those isomorphisms,
under **every** triangle-free edge addition. Induction on edges therefore proves
coverage of every triangle-free eight-vertex graph, without trusting the
canonical-labeling algorithm or an external catalogue. Independent isomorphism
backtracking checks pairwise distinctness (794 pairs after degree pruning).

As an additional cross-check, the verifier independently filters all 12,346
graphs in Brendan McKay's order-eight catalogue, finds 410 triangle-free graphs,
and matches them bijectively to our list. The downloaded catalogue, its source
page, and SHA-256 digests are retained in `data/` and `sources.json`. This is a
cross-check, not a prerequisite of the edge-addition completeness argument.

Adaptability was computed by exact integer bitsets covering all **561,883**
graph/coloring cases across these representatives. Positive results also have
much smaller constructive certificates: if a side function has only exceptional
edge ab, define `d(v) = not c(a,b)` on the side of a, and `d(v) = c(a,b)` on the
other side. Crossing edges have different endpoint values, and the exceptional
edge has endpoint values opposite to its edge color. With no exceptional edge,
use the side function itself. Nonadaptability propagates along ordinary
subgraph injections by extending the bad coloring arbitrarily to other edges.

## Lean source and central verification

`CatalogueCertificate.lean` is self-contained apart from `import Mathlib` and
does not depend on the main task's separate F1 file. It contains:

- `masks`, `sideMasks`, `exceptionEdges : Fin 403 -> Nat` and a global
  near-bipartition certificate in **ten chunks** (nine of 41 rows and one of 34).
- The generic `nearColor` argument and `listedGood_adaptable`.
- Seven graph masks and seven **fixed** bad-color masks. One precomputed
  violating edge per vertex assignment makes each of the 1,792 checks small.
- `listedBad_fixed_certificate`, `listedBad_violation`, and
  `listedBad_not_adaptable`, using `decide` rather than `native_decide`.

**This scout and the Python verifier ran no compiler.** The parent integrates
the current proof bodies into `../AllResults.lean`. Its actual kernel and axiom
verdict is indexed by `../verification/closeout.json` and matching source hashes;
absence of that index does not imply acceptance. A successful bundle verifies
the properties of the explicitly listed representatives. Catalogue coverage
up to isomorphism remains **external / uncertified in Lean**. The bundle does
not certify that each standalone file's minimal imports suffice.

## Reproduction and status

Run from this directory in PowerShell:

```powershell
& 'D:\Anaconda3\envs\selfcontrol\python.exe' research.py --fetch --classify --certificates
& 'D:\Anaconda3\envs\selfcontrol\python.exe' generate_lean.py
& 'D:\Anaconda3\envs\selfcontrol\python.exe' verify_certificates.py
& 'D:\Anaconda3\envs\selfcontrol\python.exe' write_report.py
```

All computation uses the existing selfcontrol environment, Python standard
library, and one execution thread. Inputs are retained for offline runs.
`verification.json` records a passed independent check of the graph closure,
distinctness, all positive and negative certificates, all 15,360 deletion-table
entries, the external-catalogue match, and the emitted Lean numeric payload.
There are no sampling-based or experimental claims in the final classification.
The distinction is between exhaustive finite computation and the parent's
separate kernel verdict under `../verification/`. Computation alone is not a
Lean verdict. No Topic12 files were modified by this scout, and this scout
performed no posting or remote mutation.
