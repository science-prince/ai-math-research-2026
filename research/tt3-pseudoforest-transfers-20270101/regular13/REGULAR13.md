# Exact TT3 packing spectrum of regular 13-vertex tournaments

**N087 task stage, no official or Lean proof and no all-tournament claim.**
The all-orders Yuster conjecture and the nonregular order-13 classes are
not resolved by this note. Wider, 2027-01-02.

A **TT3** is a transitive triangle, and \(\nu\) is the largest number of
arc-disjoint TT3s. Write \(\nu^*\) for its fractional relaxation. For
each listed class below, every lower bound has a literal packing witness,
except for the explicit fractional completion of the carousel.

| Regular order-13 isomorphism classes | \(\nu\) | \(\nu^*\) |
|---:|---:|---:|
| 1 (cyclic three 4-blocks and a balancing vertex) | 24 | 24 |
| 9 (one changed cross arc and a balancing vertex) | 25 | 25 |
| 1 (the carousel) | 25 | 26 |
| 1,495,286 (all remaining regular classes) | 26 | 26 |

Thus the exact minimum on **regular** tournaments of order 13 is 24,
attained in a unique class; the exact independent audit checks all
1,495,297 regular classes. In this regular order, the carousel is also
the unique strict integrality gap, of size one.

## 1. Exact balancing-vertex construction at all orders \(6m+1\)

Fix \(m\ge1\). Take three semi-regular tournaments of order \(2m\)
(with outdegrees \(m-1,m\)), and orient all interblock arcs cyclically
\(A_0\to A_1\to A_2\to A_0\). In each block let \(L_i\) and \(H_i\)
be the low and high outdegree classes; both have size \(m\). Add one
vertex \(x\) with \(L_i\to x\to H_i\). The result is regular: low
points gain their extra outgoing arc and high points do not; \(x\)
has outdegree \(3m\).

Assign weight 1 to within-block arcs, weight \(1/2\) to each of the
\(6m\) arcs incident to \(x\), and zero elsewhere. A TT3 not
containing \(x\) uses an internal arc or else is a three-block
directed cycle (which is not TT3). A TT3 containing \(x\) uses two
of its half-weight spokes. Thus
\[
       \nu\le \nu^*\le 3\binom{2m}{2}+3m=6m^2.
\]

To attain this bound with a specified leave, work in each block
for a moment with its *unoriented* complete graph. Use the round-robin
one-factorization on \(\{\infty\}\cup\mathbb Z_{2m-1}\): color \(c\)
pairs \(\infty\) with \(c\), and \(c-j\) with \(c+j\)
for \(1\le j<m\). Label the vertices so that the \(m-1\) pairs
\((0,1),(2,3),\ldots,(2m-4,2m-3)\) each match one low and
one high vertex, with \(2m-2,\infty\) the remaining low/high pair.
The selected edges have pair sums \(4j+1\) for \(0\le j<m-1\),
all different mod \(2m-1\). Consequently they occupy different
colors and can be moved into one new color. Now \(m\) colors are
perfect, and \(m\) are deficient by exactly one low and one high
vertex. Each vertex is omitted by exactly one deficient color.
For \(m=1\) this just adds an empty color to the one-factorization.

In block \(A_i\), label its perfect colors by the \(m\) low vertices
of \(A_{i+1}\) and its deficient colors by the \(m\) high vertices.
Every internal edge is extended to a TT3 with its color vertex
in \(A_{i+1}\); no cross edge repeats. For each deficient color
\(h'\in H_{i+1}\), let \(l\in L_i\) and \(h\in H_i\) be its
omitted vertices. Add the TT3 \((l,x,h')\): its arcs are
\(l\to x\to h'\) and \(l\to h'\). The center spokes used by
different TT3s are disjoint because each omitted low and each
next high appears exactly once. The only uncovered arcs are the
matching edges \(h\to h'\) between the high parts of consecutive
blocks. The bijections from deficient colors to high vertices can
be chosen independently to prescribe any three such interblock
matchings; in particular the leave can be \(m\) disjoint directed
triangles. This attains \(\boxed{\nu=\nu^*=6m^2}\) for every
orientation of the semi-regular internal blocks.

The earlier ordinary cyclic three-block bound is due to
[Yuster (2004)](https://doi.org/10.1016/j.disc.2004.07.005),
with fractional discussion in
[Kabiya–Yuster (2008)](https://cris.haifa.ac.il/en/publications/packing-transitive-triples-in-a-tournament/).
Here the balancing vertex gives regularity without sacrificing
sharpness on this explicit family. No claim is made that the
family is globally extremal among regular tournaments at any order
greater than 13.

## 2. The ten rational upper certificates, with structure

For the unique 24 entry, the independent certificate identifies
three 4-blocks and the balancing vertex as in Section 1. Each
internal block is the unique semi-regular four-vertex tournament,
so this indeed gives a single type at order 13.

The nine noncarousel 25 entries have the same kind of presentation
after deleting a center, except that precisely one cross arc is
reversed from the uniform cyclic orientation; the center then
balances their outdegrees. Put weight one on that exceptional arc
in addition to the weights from Section 1. A three-block TT3 must
use the exceptional arc, so the bound is now \(18+1+6=25\).
The exact rational verifier recovers and checks this structure on
all nine entries, verifies each of the 1,950 TT3 dual inequalities,
and matches the exact catalogue IDs to the lower witnesses.

There are at most nine such one-flip isomorphism types even before
the search. Let \(a\to b\) in \(A\to B\) be the reversed arc.
In \(A\) vertex \(a\) must have internal outdegree 2 or 3; all
other vertices must have 1 or 2. The type of \((A,a)\) is one of
the two pointed high-vertex choices of the semi-regular T4, or the
unique source over a directed triangle. Dually \((B,b)\) is
one of two pointed low-vertex choices or the unique sink under a
directed triangle. The third block is semi-regular and the balance
arcs to the center are forced. The exact catalogue identifies nine
distinct types, so all these combinations occur as distinct
classes. This argument is only a classification at order 13; it
does not certify sharpness for an arbitrary one-flip family at
larger orders.

For \(C_{13}\), weighting odd short circular distances by one mod
two gives an odd total and zero on every TT3, proving \(\nu<26\).
The previously archived carousel proof and this replay both give
25 TT3. The fractional relaxation is full: give every translate of
each distance pattern \((1,4,5),(1,5,6),(2,2,4),(3,3,6)\)
weight \(1/2\). Every pattern is transitive because its first two
entries sum to its third, and each of the six distance classes is
covered with total weight 1 per arc, accounting for duplicated
distances in the final two patterns. Thus \(\nu^*=26\).

## 3. Why the finite audit exhausts regular order 13

The primary input is [Brendan McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/digraphs.html),
whose regular order-13 file has 1,495,297 rows. The independent
verifier checks every row is a regular tournament, and proves the
rows are **pairwise non-isomorphic**, without trusting a hash
heuristic or a catalogue canonical-label convention.

For each possible root \(v\), use its six outneighbors and six
inneighbors. Canonically label their two 6-tournaments, minimizing
the \(6\times6\) adjacency matrix between them over the product of
their internal automorphism groups; tag the matrix by the two exact
canonical internal labels. This is a complete rooted invariant.
Minimize over the roots for a complete unrooted invariant. The
checker generates the internal orbit table by literal permutation
of the 56 six-vertex classes and sorts all resulting 66-bit codes.
It finds no duplicate.

An exact independent Burnside count finds the same number, so the
list is exhaustive. If a permutation has an even cycle, its half-turn
power exchanges two vertices and cannot be a tournament automorphism.
For an odd cycle of length \(a\), the internal fixed arcs form a
circulant with \(2^{(a-1)/2}\) choices and \((a-1)/2\) internal wins
per vertex. Between cycles of lengths \(a,b\) there are
\(g=\gcd(a,b)\) pair orbits. Choosing \(j\) toward the second cycle
means \(jb/g\) outbound arcs per vertex of the first and
\((g-j)a/g\) per vertex of the second, in \(\binom gj\) ways.
For the singleton cycles the remaining regularity constraint is
counted by exact score-multiset dynamic programming: choose one
labeled pivot, group remaining vertices by required wins, choose how
many of each type are beaten by it and decrement the requirement of
each of the others. Each count of choices is the corresponding
binomial product. The identity fixes 9,307,700,611,292,160 labeled
regular tournaments. Multiplication by each cycle-type class size
and division by \(13!\) gives 1,495,297 unlabeled tournaments.

## 4. Positive receipts and independence

The initial exact-cover run produced 1,495,285 full packings, one
carousel packing, ten further positive 25-packings without a full
verdict, and one unresolved case. Bounded separate replays supply
the final positive full packing and the 24-packing, and keep literal
25-packings for the other nine cases. **A cap is never an upper
bound.** The rational structural and carousel parity certificates
give every required upper bound. The final independent literal
checker reads all 1,495,297 witness records, checks transitivity
and exact disjointness/leave for each, and verifies **38,877,710**
literal TT3. The source and replay digests allow regeneration of the
binary positive witness stream, not just re-execution of the cache.

The balancing construction is also checked independently on 120
semi-regular-block instances through \(m=40\), order 241, with
398,520 literal placements and 34,398 explicit dual triangle tests.
No first-priority claim is made.
