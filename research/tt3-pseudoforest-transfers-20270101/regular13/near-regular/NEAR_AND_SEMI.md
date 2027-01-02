# Sharp near-regular order 13 and the complete semi-regular order-12 spectrum

**N087 partial research.** The results below concern two precisely
defined subclasses; they are not the full order-13 Yuster problem
and are not an official Lean submission. Wider, 2027-01-02.

## 1. Sharp lower bound at positive score imbalance at most two

For a 13-vertex tournament \(T\) set
\[
  s(T)=\sum_{v\in V(T)} (d_T^+(v)-6)_+ .
\]
Every \(T\) with \(s(T)\le2\) has **at least 22 arc-disjoint
transitive triples**, and 22 is sharp in that subclass. Equivalently,
the scope is total absolute outdegree deviation at most four.

To repair degrees, choose \(p,q\) with \(d^+(p)\ge7\) and
\(d^+(q)\le5\). If \(p\to q\) exists, reverse it. Otherwise both
\(N^+(p)\) and \(N^-(q)\) are subsets of the other eleven vertices
of size at least seven, so there is a directed \(p\to z\to q\)
path; reverse its two arcs. Either version decreases \(s(T)\) by
one, and in the two-edge version the intermediate vertex's degree
is unchanged. Thus two such repairs, using at most four arcs,
take any target tournament to a regular one. Each changed arc
invalidates at most one triple of a packing on the regular target.

From the [exact regular order-13 spectrum](../REGULAR13.md)
all but eleven regular classes have 26 TT3s, enough to survive
four changed arcs. The ten exceptional classes with 25 TT3s
need help only for four changes; the unique 24 class only for
three or four changes. A difference of fewer arcs gives at least
22 from the old packing alone. A score imbalance of 0 or 1 is
therefore already covered for every class.

For each of the eleven exceptional regular representatives, enumerate
the possible one- and two-edge directed path reversals, then a second
such reversal in the updated tournament. Keep final imbalance two
and the just-described large distance masks; deduplicate labeled
masks within each base class. This covers all relevant repair
transcripts because the reverse of each repair is a directed path
in the updated tournament. The resulting cases are precisely the
finite obligations used in the checker, not all the unordered
tournaments of order 13.

The primary replay found literal packs in **967,787** cases,
distinct within base (not an isomorphism class count).
For 949,228 cases the supplied regular packing retains at least
22 already-transitive triples; the 18,559 other cases include
literal repaired 22-packs. The first bounded repair pass left three
cases unresolved; allowing replacement of three former triples
supplied all three and the final replay exits 0. The independent
checker generates the move pairs from actual outneighbor lists,
computes the score imbalance, and checks each surviving original
triple or each literal repaired placement in the actual modified
tournament and every disjointness condition. No capped case is
counted as a proof.

For sharpness, orient three blocks of sizes \(4,4,5\) cyclically,
make the two 4-blocks semi-regular, and the 5-block regular.
The block scores are \(5,5,6,6\), \(6,6,7,7\) and five 6s,
so \(s(T)=2\). Any TT3 uses an internal arc, of which there
are \(6+6+10=22\). This is the classical cyclic-block upper
construction of [Yuster (2004)](https://doi.org/10.1016/j.disc.2004.07.005);
the new scope here is the matching sharp lower bound across all
13-vertex tournaments with the specified score condition.
No conclusion is asserted for all \(s(T)\ge3\).

## 2. Complete semi-regular order-12 spectrum

A tournament on 12 vertices is *semi-regular* when every outdegree
is 5 or 6, necessarily six of each. Its exact integral TT3 packing
spectrum over isomorphism classes is

| Number of classes | Maximum TT3s |
|---:|---:|
| 1 | 18 |
| 9 | 19 |
| 19,434,747 | 20 |

This classification does not include the non-semi-regular
12-vertex tournaments, and is not a statement about their fractional
packings.

Add a single balancing vertex \(x\), beaten by the six outdegree-5
vertices and beating the six outdegree-6 vertices. This gives a
regular 13-vertex tournament, uniquely with designated vertex
\(x\); conversely deleting any designated vertex of a regular
13-tournament returns a semi-regular tournament. These operations
are inverse on the corresponding isomorphism classes.

The sharp upper 20 for every order-12 tournament follows since the
11 total incident arcs at every vertex have odd parity. A TT3
packing leaves odd uncovered degree at each vertex, hence at least
six edges in the leave; \(66-6=60=3\cdot20\).
If the regular completion has a full TT3 decomposition, exactly
six triples meet \(x\), and deleting them leaves 20 triples in
the semi-regular tournament, with a perfect matching as its leave.

Thus it remains to check just the 143 pointed cases from the eleven
exceptional regular completions. The underlying TT3+matching-leave
exact-cover instance uses 66 edge constraints and 12 vertex
constraints, a TT3 row covers three edges, and a possible leave
edge covers its edge and its two endpoint constraints. Every one
of the 133 *non-center* pointed cases has a literal solution of
size 20 with the claimed matching leave. The remaining ten are
the designated balancing vertices from the regular spectrum's
ten exact half-integral dual certificates. Deleting the center
leaves respectively 18 or 19 from the regular pack, and deletes
the twelve half-weight edges of its upper certificate, leaving
the exact sharp upper \(24-6=18\) or \(25-6=19\). The center roots
come from distinct regular isomorphism classes, hence give ten
distinct semi-regular classes. No other exceptional low value is
inferred merely from a search failure.

Finally the total number of pointed regular 13-vertex isomorphism
classes is independently counted by Burnside. Let a permutation
cycle type \(\lambda\) on 13 vertices have class size \(C_\lambda\),
\(m_1(\lambda)\) fixed points, and exact count \(F_\lambda\) of
fixed regular tournaments as in the regular-spectrum audit. The
number of permutations of type \(\lambda\) fixing one given vertex
is \(C_\lambda m_1(\lambda)/13\) by symmetry; applying Burnside to
the group on the other twelve vertices therefore gives
\[
     \frac1{13!}\sum_\lambda C_\lambda m_1(\lambda) F_\lambda
     =19{,}434{,}757 .
\]
This independently agrees with the primary
[McKay catalogue count](https://users.cecs.anu.edu.au/~bdm/data/digraphs.html).
The independent literal checker verifies all 143 pointed outputs,
including the matching leave or exact weight certificate, and
checks this rooted Burnside integer. Actual verifier exits 0.

See the separate replay instructions, compact/raw receipts and
immutable manifests in this folder. No priority claim is made.
