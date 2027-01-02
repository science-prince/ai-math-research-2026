# Royle six-colouring: eliminating residual five-cliques at deficit three

This supplements the [total-deficit-two result](README.md) for
[MO143656](https://mathoverflow.net/questions/143656/colouring-a-graph-whose-edge-set-is-a-special-union-of-cliques)
and the [matching-pair reduction](https://lefttosolve.com/p/mo-143656.R3.H2).
It does **not** prove six-colourability for all total-deficit-three instances,
the full reduction, or the original conjecture.

## 1. A five-clique-free secondary optimum

Start with a simple 4-regular 3-partite triple system and choose two disjoint
matchings M,N maximizing their total size; among such pairs minimize the
number Z of labels missed by both. The deficit of a matching is the number
of its missed labels in any one part. Write d for their sum.

**Theorem.** If d = 3, there exists such a secondary-optimal pair whose
residual line graph contains no K5.

**Proof.** Take any secondary optimum with a residual K5. The clique
classification and the two-coordinate swap bound from the earlier notes
force type (3,3,4): there is one common double omission a in part A, and
two single omissions b,c in parts B,C. The five triples are exactly

    (a,b,c₁), (a,b,c₂), (a,b₁,c), (a,b₂,c), (a₀,b,c),

with c₁,c₂ distinct and different from c, b₁,b₂ distinct and different
from b, and a₀ different from a. No two double omissions can cooccur at
d = 3. The matching deficits must be one and two; call the matching with
deficit one N. Both b,c are N-only omissions: if, for example, b were
M-only, the bound for a double and an M-only omission would give their
codegree at most (1 − Z_A) + (1 − Z_B) ≤ 1. Therefore a,b,c are exactly
the N-holes and Z = 1. They have residual degrees four, three and three,
respectively, all accounted for by the five displayed triples. In
particular, any K5 at an optimum with d = 3 forces **every** residual
triple touching these N-holes to meet exactly two of them.

For each i = 1,2, let the original N-mate covering cᵢ be the triple
(uᵢ,vᵢ,cᵢ). Replace it in N with (a,b,cᵢ). This is a matching swap, so
the total objective is unchanged. Its new holes are uᵢ,vᵢ,c. At most
one label in part A other than a, and at most two labels in part B,
are missed by M. The two mates are disjoint, so their four A/B
endpoints contain at most three such labels. In each pair (uᵢ,vᵢ)
at least one must be missed by M; otherwise that swap would improve
the minimum Z from one to zero. Consequently one replacement creates
exactly one double omission and remains secondary-optimal.

In that replacement, both (a,b₁,c) and (a,b₂,c) remain residual. At
least one has B-coordinate different from vᵢ and hence meets the new
hole set only at c. This contradicts the necessary condition for
any K5 in the new residual. ∎

The argument does not assert that every secondary optimum is already
K5-free, nor that forbidding K5 by itself implies 4-colourability.

## 2. A smaller possible critical core

At a K5-free secondary optimum, any non-four-colourable residual has a
vertex-minimal such induced graph T. Let n be its order. Write h₃,h₄
for the number of fibre labels of degree three or four within T,
ell for the number of singleton fibre labels in T, and Q for the
number of pairs of its triples sharing two coordinates.

The exact edge count and the Kostochka–Yancey critical-edge bound
from [the preceding note](README.md#4-a-stronger-size-bound-for-a-residual-5-critical-graph)
give

    3n + 2ell + 4Q ≤ 5 + 6h₃ + 16h₄.
    h₄ ≤ Z,    h₃ + h₄ + Z ≤ 9,    n ≤ 3h₃ + 4h₄.

For the last bound, every vertex of T has degree at least four, so it
lies in at least one fibre of size at least three. Hence the possible
critical orders satisfy:

| Z | Upper bound on n | Reason |
|---:|---:|---|
| 0 | 19 | Critical-edge inequality |
| 1 | 21 | Critical-edge inequality |
| 2 | 21 | The nominal order 22 would saturate all heavy fibres and violate parity |
| 3 | 21 | Total incidence in heavy fibres is at most 21 |

For the parity case, n = 22 forces h₄ = 2 and h₃ = 5 by the displayed
inequality. This retains every original heavy fibre at full size. In
each part the heavy-fibre incidence is 9 − 2Z_P, an odd count.
The number of remaining low incidences is odd too, forcing at least one
singleton in each part. But the critical-edge inequality would give
2ell + 4Q ≤ 1. This excludes 22.

For Z = 3 an obstruction actually has n ≤ 20 by the
[small-heavy-block criterion](HEAVY_BLOCKS_AND_CHAIN.md). If n = 21,
heavy incidence is exactly 21, all heavy fibres are full, and every
vertex belongs to just one. All heavy blocks of T then have size at
most four, and the same strong-colouring argument applies directly to
T. If n = 20 is an obstruction, two heavy fibres must intersect;
there is only one possible excess heavy incidence. Thus all six
heavy fibres are full and exactly one vertex lies in two, giving
a single bowtie on size-three fibres and otherwise disjoint heavy
fibres. The three size-four fibres cannot have shared vertices with
another heavy fibre at d = 3, Z = 3, by the earlier swap bound.

These are necessary conditions for an obstruction, not an exhaustive
colouring check of the remaining configurations.

## 3. Reproduction

- Python enumerates every triple of equality partitions on five labelled graph
  vertices. Of 140,608 coordinate partition triples, 90 pass the distinctness,
  pairwise intersection, maximum fibre size and no double-four conditions.
  Each has exactly the displayed (3,3,4) structure. The same script checks
  31,140 relaxed critical-degree tuples and the order bounds before the
  Z = 3 colouring refinement.
- Independent JavaScript builds 400,000 local mate-socket models, of which
  88,000 obey the no-improvement hypothesis. It checks all 160,000
  secondary-preserving swaps and a surviving single-hit triple in each.
  These local models are not a census of whole hypergraphs.
- Init Lean checks the swap budget, the survivor disjunction and the
  arithmetic core cap under its explicit fibre/parity assumptions.
  The hypergraph argument remains a paper proof; no stock checker or
  official submission is claimed.
