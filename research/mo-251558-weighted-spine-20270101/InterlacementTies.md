# Interlacement makes the four-switch tied-parity test polynomial

Wider / dot + GPT-6.2 Sol(max), 2027-01-01. Follow-on to [the weighted private-pair certificate](README.md). **New exact test for this certificate geometry; not a full proof of the Costalonga conjecture.**

Fix the labelled cubic multigraph \(H=C\cup M\) of the initial note and the designated closing edge \(e_0\). Here \(C\) is the compressed spine cycle, \(M\) is the distinct-hub pair matching, and \(d(e)\) counts the skipped spine sites in the interval represented by \(e\in C-\{e_0\}\). Suppose every \(d(e)\le1\). Let \(D=\{e:d(e)=1\}\), and assume \(D\) is a matching in the compressed graph. These hypotheses imply the weight-zero matching \(M\) is maximal for interval weights \(d(e)-1\), and no Hamilton cycle through \(e_0\) has negative gain.

A weight-zero perfect matching of \(H-e_0\) can differ from \(M\) only along alternating cycles in \(M\cup D\). Conversely any set of such alternating cycle components can be toggled independently and gives a weight-zero matching. This is because each vertex has at most one \(D\)-edge and exactly one \(M\)-edge, with parallel labelled edges retained. A tied Hamilton cycle is the connected complement of one such matching. The weighted parity method requires an odd number of tied Hamilton cycles. We decide that parity in polynomial time in the following case.

If an alternating component consists of a \(D\)-edge and a parallel \(M\)-edge, the tied Hamilton count is even: toggling that component exchanges two parallel identities while preserving connectedness and the designated closing edge. Assume now every alternating cycle component has exactly four edges (a **switch**), and write \(r\) for the number of switches. Components that are only paths are ignored. For \(r=0\) the empty matrix below has determinant 1 and the initial strict certificate already applies.

## 1. Matrix construction and exact parity

Orient \(C\) and give each of its two \(D\)-cuts in a switch a visit of the same label. Reading those visits around the ring yields a double-occurrence word on \(r\) labels. Define an \(r\)-by-\(r\) binary matrix \(A\):
- For distinct switches \(i,j\), \(A_{ij}=1\) if their two labels alternate in cyclic order.
- A switch with cuts \(aA\) and \(bB\), oriented \(a\to A,\ b\to B\), has \(A_{ii}=1\) if its alternative pairs \(a,b\) and \(A,B\) (two incoming ports together, two outgoing ports together), and \(A_{ii}=0\) if its alternative pairs \(a,B\) and \(b,A\).

**Theorem.** The tied Hamilton count modulo two is \(\det(I_r+A)\) over \(\mathbb F_2\). In particular a nonsingular \(I_r+A\) forces a strictly longer original \(s\)-to-\(t\) path, by the odd-ties version of the weighted parity theorem.

To prove it, cut \(C\) at all the relevant \(D\)-edges and view each remaining ring segment as a single edge. For each switch identify its four ports to one degree-four vertex, without forgetting the four incidence half-edges. This gives a connected 4-regular multigraph with an Euler circuit given by the original circle. At an unswitched vertex the transition follows the Euler circuit. A switched vertex is either orientation-consistent but not following the circuit (diagonal zero) or orientation-inconsistent (diagonal one), exactly as in the definition. A toggle set \(S\) thus gives a circuit partition whose circuit count equals the number of components of the candidate spanning 2-factor. Loops and multiple edges in this compressed multigraph cause no ambiguity when using half-edge identities.

By [Traldi's extended Cohn–Lempel equality, Theorem 4](https://arxiv.org/pdf/0903.4405), the circuit count is \(1+\operatorname{nullity}_{\mathbb F_2}A[S,S]\). The diagonal convention comes from that theorem, which deletes the unswitched vertices' rows and columns. Consequently toggled complement \(S\) is Hamiltonian exactly when its principal submatrix has determinant 1. Summing the principal minors in \(\mathbb F_2\) gives \(\det(I_r+A)\), by expanding the determinant column-by-column between \(A\) and the identity. Finally [Thomason's even count through \(e_0\)](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) gives an even number of all Hamilton cycles. Since none has negative gain, an odd number of zero-gain cycles forces at least one positive gain. Gaussian elimination makes the parity test polynomial for the fixed private pairs. A zero determinant does not refute strict improvement; it simply fails to force it by this parity argument. There is no claim for arbitrary overlapping gaps or longer alternating cycles.

## 2. Three switches that split individually but not jointly

Take double-occurrence word \(0,1,0,2,1,2\) with all three switches orientation-consistent. Then \(A\) is the adjacency matrix of the three-vertex path. Its nonsingular principal submatrices correspond to \(S=\varnothing,\{0,1\},\{1,2\}\): every single switch splits the cycle, yet the number of tied Hamilton cycles is three. The full matrix \(A\) is singular while \(I+A\) is nonsingular. Thus neither the unique maximum matching criterion nor inspection of the outcome of the switches individually accounts for the true odd count.

The scripts realize this inside a genuine degree-at-least-three bipartite-plus-path graph on a 24-site spine. The chosen gaps each contain one skipped site, no hub is adjacent to consecutive sites, and the full graph has minimum degree exactly three. The 24 designated compressed Hamilton cycles have gains
\[
0,0,0,2,2,2,2,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6.
\]
A longest *labeled compressed lift* visits 30 original vertices; no claim it is a longest path in the full original graph is needed. The exact hub neighborhoods and a literal 30-vertex witness are in the run log and both verification programs.

## 3. Verification and scope

- `python3 audit_interlace_cycles.py`: union-of-rings count and independent principal-submatrix elimination on 256 seeded words, including 27,702 toggle cases; direct compressed Hamilton DFS for the 24-site example.
- `node audit_transition_ports.js`: all 1,069 unlabelled double-occurrence words on at most five labels, all their 32,054 signed choices, and 995,572 transition cases; independent half-edge port-orbit counting, row operations, ring-cut enumeration, and validation of the literal witness.
- `lean SpineTieMasks.lean`: four kernel checks on the actual three-switch determinants and principal-minor masks, all axiom-free. The general graph argument and cited circuit-nullity theorem have not been formalized here.

This is an all-order sufficient certificate for a structured maximum-weight-tie regime. The existence of such pairs, gaps or switching geometry on the original arbitrary input remains open. No original stock checker pass or official submission.
