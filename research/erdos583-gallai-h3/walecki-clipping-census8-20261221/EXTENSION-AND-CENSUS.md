# Erdős 583/H3: terminal clipping and independent order-8 audit

This supplements the immutable base checkpoint. It is an independent family
lemma and a finite audit. It is not an official proof of the complete H3 leaf
or of Erdős 583.

## Exact normalized two-center family

Use the base notation \(l=m-1\geq1\), \(0\leq d\leq 2l-1\), rim
\(\{0,\ldots,2l-1\}\), hub \(w=2l\), added vertex \(x=2l+1\), and
\(x\)-neighbor set
\[
A=\{0,\ldots,\min(d,l)-1\}\cup\{l+1,\ldots,d\}.
\]
Start from the base graph \(K_{2l+1}\) on rim and hub, plus the edges from
\(x\) to \(A\). For **any** \(B\subseteq\{1,\ldots,l\}\), further delete all
edges \(wi\) for \(i\in B\).

**Upper bound:** the graph has a partition into exactly \(l+1\) nonempty
vertex-simple paths. In the double-cut row \(i\), the edge \(iw\) is the first
edge of the new row; in the single-cut row \(i\), it is the last. Each row
handles only its own designated edge. Accordingly trim one end of each
selected row, keeping all other edges and the spare path. Row lengths are at
least \(2l\) before clipping, so all rows remain nonempty.

**Lower bound:** when \(d>0\), vertex 0 is still adjacent to *all* other
vertices, including \(x\), and no permitted clip touches it. Its degree
\(2l+1\) forces at least \(l+1\) paths because each simple path uses at most
two of its incident edges. This incidence counting argument is separate
from the Lean construction; Lean also proves vertex 0's universal incidence.
For \(d=0\) the extension only claims the displayed upper bound, because
vertex 0 is not adjacent to the isolated \(x\) and the base edge-count lower
bound need not survive clipping.

An equivalent sufficient form up to relabeling: take the
complete rim \(K_{2l}\) and add two nonadjacent centers \(x,w\), with \(d\) actual
neighbors of \(x\) and with \(B'\) the nonneighbors of \(w\) in the rim.
If \(d>0\), the normalized sufficient conditions are
\[
  |B'\cap N(x)|\leq \min(d,l)-1,\qquad
  |B'\setminus N(x)|\leq l-\min(d,l)+1 .
\]
Indeed these are the numbers of permitted normalized clipping slots inside
and outside \(A\). Relabel using these slots, then the remaining rim vertices.
This relabeling form is a paper observation, not a separate Lean theorem.
Any of these graphs with \(n=2l+2\ge8\) and \(d\ge1\) is connected with
maximum degree \(n-1\). It falls in literal H3 whenever its missing-edge
graph cannot fit a spanning cycle, for example whenever
\(2l+1-d\ge3\) (at least three missing edges incident with \(x\)).
Neither the displayed sufficient conditions nor H3's complement condition
is assumed for arbitrary graphs outside this family.

`TerminalClip.lean` verifies `E583.clipped_decomposition` and
`E583.clipped_zero_universal` on the normalized finite vertex domain,
checking exact unordered edge sets and row disjointness. Lean remains
core-only with just the standard reported axioms. No adaptation to the
actual `OMA.solution` type has been attempted as an official proof.

## Exact finite audit at n=8

This computational audit recertifies one finite slice already covered by
[Botler, Cunha and Sambinelli (2019)](https://www.sciencedirect.com/science/article/pii/S1571066119300672),
who report verifying all connected graphs through order 11. No enlarged
finite-order threshold or original conjecture resolution is claimed.

* `finite8/enumerate.cpp` packs the 28 possible unordered edges into a
  mask. It loops over every one of the \(2^{28}=268\,435\,456\) masks.
  For a mask not visited before it computes the entire orbit under a
  transposition and an 8-cycle, generators for \(S_8\). The global visited
  set marks an orbit only once; starting at ascending masks makes the first
  representative minimal in the program's encoding. It reports 12,346
  distinct graph orbits (including disconnected), with all 268,435,456
  labels visited exactly once. Connectedness is tested by a component search.
* The H3 filter applies connectedness, \(n=8>6\), even order, maximum
  degree at least three, and the **literal** missing-edge condition. In
  the complement graph, some degree at least three makes spanning-cycle
  containment impossible. Otherwise components are paths, isolated vertices
  and cycles; a proper cycle component also makes containment impossible.
  Conversely if there is no proper cycle component, either a spanning cycle
  is already present or there are only paths/isolates, which can be joined
  end-to-end in the complete graph to a spanning cycle. The program
  implements precisely this criterion.
* For each connected representative the exact-cover search tries increasing
  numbers of paths, branching on a fixed uncovered edge; every nonempty
  vertex-simple path containing that edge is among the candidates. It
  prunes only by edge capacity, maximum degree, endpoints, and memoized
  impossible residuals. The claimed minima are a C++ result. The emitted
  witnesses already suffice to establish the four-path upper bound.
* `finite8/check_witnesses.py` is an independent verifier, not an invocation
  of the C++ search. For all 12,346 catalogue rows (including the 1,229 disconnected ones) it
  recomputes connectedness, refines stable degree-neighbor colors, and
  exhausts all orders within each invariant color block. Distinct canonical
  masks establish that no two rows represent the same \(S_8\)-orbit. The
  number of color-compatible orders attaining the canonical mask is the
  exact automorphism-group order: any two orders giving the same labeled
  graph differ by an automorphism, and every automorphism preserves the
  invariant blocks. Hence each recorded orbit size is independently checked
  as \(8!/{|\operatorname{Aut}(G)|}\). The sum of the disjoint orbit sizes
  is exactly the size of the whole labeled domain, with connected
  orbit sizes summing to the total number of connected labeled graphs
  computed independently by
  \[
    c_n=2^{\binom n2}-\sum_{k=1}^{n-1}\binom{n-1}{k-1}c_k\,2^{\binom{n-k}2},
  \]
  by the component containing vertex 0. This certifies completeness and
  uniqueness for the whole catalogue and its connected subset without
  trusting the C++ traversal.
* **Why the canonical-color verifier is exact.** Start with color 0 on every
  vertex. If an isomorphism preserves the previous integer colors, it
  preserves the signature consisting of the old color and the sorted
  multiset of neighbor colors. The two graphs therefore have the same set
  of signatures, and sorting that set assigns equal new IDs to
  corresponding vertices. This gives isomorphism invariance at every
  iteration by induction. Including the old color prevents merging
  blocks; if no block splits, sorting by the old color preserves the old
  order and the IDs are unchanged. Thus the process stabilizes, and each
  isomorphism takes the final block labeled (j) to the block labeled
  (j). Every permitted normalized vertex order lists the stable
  labeled blocks in order and lists each block's vertices in some order.
  Enumerating all within-block permutations therefore finds the same set
  of masks for isomorphic graphs. Conversely an equal mask from two orders
  induces an isomorphism by matching positions. For a fixed graph and one
  order attaining the minimum mask, its other orders attaining that mask
  are in bijection with automorphisms by matching positions: composition
  with any automorphism preserves blocks and the mask, and each attaining
  order defines exactly one such automorphism. This proves both the
  uniqueness check and the multiplicity formula for orbit sizes.
* The verifier checks the literal cyclic-order condition directly modulo rotation
  (unless elementary missing-edge-count or degree obstructions already
  certify it), and checks every displayed path against the mask by a fresh
  implementation of nonempty vertex simplicity, edge disjointness and
  exact edge union.

### Result

| Set | Number of isomorphism classes | Number labeled |
|---|---:|---:|
| All graphs on 8 vertices | 12,346 | 268,435,456 |
| Connected | 11,117 | 251,548,592 |
| Literally in H3 | 11,092 | 251,405,700 |

Every graph in the literal H3 row has a verified witness using at most four
paths. This **finite census is computer checked by C++ plus an independent
Python verifier, not kernel checked**. The unbounded normalized
clique-plus-vertex and clipped family theorems are what Lean checks. The
general H3 leaf remains unresolved, as do all cases not covered by these
constructions and not settled by other literature; in particular, no
general reduction to the finite census, to such clique-containing graphs,
or to the clipped family is known here.
