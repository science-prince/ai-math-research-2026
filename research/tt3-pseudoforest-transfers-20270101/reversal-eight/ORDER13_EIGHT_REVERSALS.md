# Order thirteen within eight arcs of a 6+7 one-way cut

**Theorem.** A 13-vertex tournament with a 6+7 cut in which at most
eight cross arcs disagree with one common cut direction has **at least
22 arc-disjoint transitive triples**. In particular this holds if the
six largest outdegrees sum to at least 49 or the six smallest sum to
at most 23. These score conditions are equivalent to the stated cut
condition, not merely sufficient estimates.

This is a computer-assisted subclass of [Yuster's conjecture](https://www.openproblemgarden.org/op/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament),
strengthening the [one-way cut theorem](../ORDER13_ONE_WAY_CUTS.md).
Neither arbitrary strong tournaments of order thirteen nor the
general-order conjecture are proved. No official or stock checker
claim or priority claim is made.

## 1. Reduction to a small two-sided layout

Reverse the tournament if necessary and write A→B for the intended
direction, with |A|=6 and |B|=7. The set R of reversed cross pairs is
bipartite. Write R_a for its B-neighbours at a∈A, and R^b for its
A-neighbours at b∈B.

Choose a five-triple transitive packing in B, which is known for order
seven from Yuster. Ignoring orientation, its six-edge leave L is an
even graph and so is one of the three types in the prior proof:
C₆ plus an isolate, two disjoint triangles plus an isolate, or
a pair of triangles sharing one vertex plus two isolates. The
second type can in fact never be the leave of such a five-packing:
each triangle in its complement requires the isolated vertex of L.
The program nevertheless treats it in the first two phases.

For each type fix the prior validated cross-completion of all fifteen
A edges, all six L edges, and all 42 cross pairs. It gives **21**
transitive mixed triangles before reversal, in addition to the five
packed triples in B. Within A, relabel this fixture by a permutation.
This does not constrain the orientations of the A arcs.

## 2. Exact expectation gate

Let d_b be the degree of b in L, and w_b=6−d_b. The number of
A-edge triangles with apex b is w_b/2. Under a uniformly random
permutation of A, each unordered A endpoint pair has probability
1/15 at each such position. In an A-edge triangle with old directed
edge a→a', a cycle is made exactly when the pair at a is reversed
and the pair at a' is not. In a B-edge triangle with old arc
u→v, a cycle is made exactly when the pair at v is reversed and
the pair at u is not. Both-agree cases keep the triangle transitive.
Thus the expected number E of lost triples satisfies the exact identity

    30 E =
      sum over A arcs a→a' of [sum of w_b for b in R_a minus R_a']
        + 5 sum over L arcs u→v of |R^v minus R^u|.

For each unoriented edge choose its larger of the two contributions
to bound the maximum of 30 E over all possible internal orientations.
If this bound is below 150, some permutation loses at most four
triangles, giving at least 22 together with the five old triangles.
Otherwise we enumerate exactly the orientations with 30 E ≥ 150.
Every smaller actual expectation gives the same existence argument.
This gate uses an average, not a random or numerical assumption.

## 3. Two concentrations solved without the big replay

**At least four reversals at one B vertex.** Every rooted seven-tournament
admits a five-packing whose leave has at most **one incoming arc into
the root**. Our exact certificate reports a positive packing for all
456 tournament classes at all seven designated vertices; the independent
literal checker validates 3,192 certificates. The existence of a
leave with zero incoming arcs is not asserted.

Temporarily reverse all six pairs incident with this vertex b. The
given cross-completion now loses exactly the L arcs directed into b,
because all A-edge triangles with apex b are reversed on both cut
pairs. There is at most one lost triangle. Labels in A can be chosen
freely to restore some of those six pairs:

- If exactly five b-pairs should be reversed, restore the other pair
  at the apex of the single incoming L edge if present; that loss is
  cancelled. If none was lost, restoring one pair creates at most
  one loss. Thus at least 25 remain before the other at most three
  reversals.
- If exactly four b-pairs should be reversed, restore the two others
  as follows. When there is one incoming L edge, the even-degree
  vertex b also has an outgoing L edge; use their two different
  A-apices to restore the two pairs. This cancels the old loss and
  creates none. With no incoming L edge, put the two restored pairs
  in the same A-edge triangle at b (one exists since d_b≤4);
  restoring both is safe. Thus all 26 survive before the other
  at most four reversals.
- If all six are reversed, at least 25 remain before the other
  at most two reversals.

**Exactly seven reversals, all incident to one A vertex x.**
The other five A vertices dominate B, and B dominates x. The
directions between x and the other A vertices are immaterial to the
construction below. Start with a five-packing in B and delete one
suitable packed triangle to obtain four inside B.

If the six-edge leave is C₆ with isolated z, the three packed
triangles through z pair up the cycle vertices by noncycle edges.
Some such pair is opposite on the cycle: distance-two edges alone
cannot match the two odd parity classes. Delete its triangle. The
new leave is a triangle on the two opposite vertices and z, and
two other length-three paths joining the opposite vertices.
If one considers the disconnected two-triangle leave with isolated z,
the same prescription uses a packed triangle through z (the two
other vertices would lie in different triangles); this type is already
excluded by the complement observation above. If the six-edge leave
is a bowtie plus two isolates, delete the packed triangle containing
both isolates. When its third point is the bowtie centre, the new
leave is three triangles with a common centre. Otherwise the new
leave is a central triangle with one pendant triangle sharing each
of two of its vertices. For each of the three actual shapes the
literal cross fixture adds 18 triangles using all ten internal
edges of A−x and eight leave edges, never using a pair between x
and A−x. Combined with the four packed triangles this gives 22.

## 4. Complete finite residue of the proof

The row masks of R can be sorted, since all assignments of orientation
to A are considered. For each of the three B-leave shapes, we also
identify two sorted row lists related by an automorphism of that
undirected leave: this just permutes its considered orientations and
old decompositions. This reduction does not identify different
directions as equal; the residual direction choices are explicit.

The exact census has **449,185** row-multiset reversal profiles
through eight edges, evaluated on three types (1,347,555 pairs).
The count is independently recovered by a generating function:
there are binom(7,k) masks of weight k, each positive mask may be
used any number of times, and use at most six nonempty rows,
padding with zero rows. There are **48,374** canonical cases not
excluded by the maximum-expectation bound.

Three of those cases are the full-row construction above and 2,041
are covered by the concentrated-column lemma. In the other **46,330**
cases the verifier examines every A and L orientation at actual
expectation at least five. It uses an exact integer branch threshold:
a suboptimal direction consumes the difference between its two
weights, so only branches with total penalty at most the maximum
weight sum minus 150 are carried forward. This checks
**288,104,456** orientation cases in the remaining scope. For most
of these a fixture permutation has at most four lost triples.

Of the remaining 37,248 orientation cases, 21,120 are closed by
literal exchanges involving at most three currently used triples
within the cross-completion layout. For the last **16,128** cases
we include the five old packed B triples. We enumerate every
undirected five-triple partition of K₇−L, since the proof need not
know the actual one chosen at the start. These three counts are
1, 0, and 2, independently checked. To avoid making any assumption
on directions of packed B edges, the only *additional* permissible
triangles on such an edge use an A apex that sends the same sign
to its two ends. The original five triples are transitive by
hypothesis. A local exchange reaches 22 in **all 32,256** resulting
old-decomposition branches; each result is checked literally for
arc disjointness on the available triangle list. This is a positive
certificate method. An incomplete exchange search would not show
a packing impossible; here this precise bounded run has zero
uncovered cases.

The independent replay checks both the C++ census counts and the
explicit directed arcs in 32 packed witnesses for 16 of the hard
orientation cases across both possible old decompositions, without
sharing the exchange code. It also checks 37 exact expectation
controls by 26,640 literal permutations, and every rooted and
singleton fixture from the analytic shortcuts. The raw full
production and independent receipts both have EXIT0.

## 5. Reproduction and score form

On a cut with smaller side A, sum the outdegrees of the six vertices
in A. The fifteen internal arcs on that side are counted once, so
the number of backward cross arcs is 57 minus that degree sum.
Maximizing over A is precisely the top-six sum. Reversal replaces
the six largest degrees by twelve minus the six smallest original
degrees. This gives the equivalent 49/23 score criterion.

Run the commands in replay_robust_cut13.sh in this folder for the
full case list, production witness rerun and independent audit.
The case-generator logic transcript and 3,192 rooted fixtures can
also be recovered losslessly from the attached gzip pieces.
