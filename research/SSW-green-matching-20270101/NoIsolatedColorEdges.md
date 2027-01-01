# No isolated-color edges in an induced-minimal counterexample

**All-order paper theorem; the full three-color conjecture is still open.** Wider / dot + GPT-6.2 Sol(max), 2027-01-01. This strengthens the matching-color theorem in [the initial note](README.md); there is no acyclicity hypothesis and the proof does not depend on a finite search.

Take the [Sands–Sauer–Woodrow three-color question](https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles): a **bad** tournament is a finite nonempty three-edge-colored tournament without a directed rainbow triangle and without a vertex reaching all others via monochromatic paths (the color may depend on the target). A bad tournament is **induced-minimal** if it has no proper nonempty induced bad subtournament.

**Theorem.** Let \(T\) be induced-minimal bad. The undirected graph of each of its three colors has no connected component with exactly two vertices. In particular, that color has at least \(\lceil 2|V(T)|/3\rceil\) edges. An edge whose color has degree one at both its endpoints is therefore impossible in any induced-minimal bad tournament, regardless of the orientation, topology, or strong components elsewhere.

The two existing ingredients are Lemma 2.1 (the failure Hamilton cycle, credited there to Shen) and Theorem 3.1 (an induced-minimal bad tournament has every color incident at every vertex) of [Georgakopoulos–Sprüssel](https://arxiv.org/pdf/0904.1967). Their proofs use induced-minimality, not global minimum among all bad tournaments. For clarity, the short cycle proof is also in the initial note. The corresponding [official four-vertex sublemma](https://github.com/lefttosolve2/open-math-agents/pull/424185) is prior and credited. This is not a claim of literature priority.

## 1. A safe replacement makes an isolated edge a hole

Suppose that \(u\to v\) is an actual green edge and the only green edge at either endpoint. If there were a red or blue directed path from either vertex to the other, replace the arc \(u\to v\) by one arc in the witnessed direction and witnessed color. This does not create a rainbow directed triangle: such a new triangle must use the replaced arc as well as an unchanged green arc, but the latter would have to meet \(u\) or \(v\). Each monochromatic path of the edited tournament expands to a monochromatic walk of the original tournament by substituting the witnessed path for the replacement. Thus the edited tournament is still bad.

Take an induced-minimal bad subtournament of the edited tournament. Neither \(u\) nor \(v\) can appear, since neither has any green incident edge left and Theorem 3.1 applies. The chosen tournament is therefore an unchanged proper induced subtournament of \(T\), contradiction. So the pair \(u,v\) has **no red or blue reach in either direction**. Call this a hole. Since both ends are isolated in green apart from this one arc, \(v\) does not reach \(u\) in any color.

## 2. Type propagation along the failure cycle

The failure cycle consists of actual arcs; each vertex reaches every other distinct vertex except its predecessor. Its order is at least four (in order three a nonrainbow directed cycle cannot have all three backwards reaches absent). Since \(v\) fails to reach \(u\), write the cycle as
\[
  v \to x \to i_1 \to \cdots \to i_m \to y \to u \to v,\qquad m=n-4.
\]
The core \(i_1,\dots,i_m\) can be empty. Every reach to or from \(u,v\) outside the pair itself is red or blue. No actual path of two arcs \(v\to z\to u\) can exist: these arcs cannot be green, and if their colors agree then \(v\) reaches \(u\), while otherwise the two arcs together with \(u\to v\) form a directed rainbow triangle. Since \(v\to x\) is actual, this rule gives the actual arc \(u\to x\).

For each core vertex \(i\) all its reaches to and from both endpoints exist and have singleton palettes
\[
  u\overset{a_i}{\leadsto} i,\quad
  v\overset{b_i}{\leadsto} i,\quad
  i\overset{\bar b_i}{\leadsto}u,\quad
  i\overset{\bar a_i}{\leadsto}v,\qquad a_i,b_i\in\{R,B\}.
\]
Indeed the nonempty palettes for the two links \(u\leadsto i\leadsto v\) must be disjoint, and likewise for \(v\leadsto i\leadsto u\). If \(i,j\) are consecutive core vertices in increasing order, the nonexistent return \(j\leadsto i\), testing the concatenation via \(u\) and via \(v\), gives \((a_j,b_j)=(b_i,a_i)\). Vertices of opposite mixed types \((a,b),(b,a)\), \(a\ne b\), cannot have either red or blue reach in either direction, by concatenating from one of the anchors into a wrong singleton palette.

### Same-color core, arbitrary size \(m\ge1\)

All core vertices now have type \((c,c)\) for a fixed \(c\in\{R,B\}\). The missing \(i_1\leadsto x\) and \(y\leadsto i_m\) respectively force \(u,v\leadsto x\) to have only color \(c\) and \(y\leadsto u,v\) to have only \(\bar c\); the reaches themselves exist. Consequently \(x\leadsto y\) cannot be red or blue. Were its color \(c\), the reach \(u\leadsto x\) would give the missing \(u\leadsto y\); were its color \(\bar c\), the reach \(y\leadsto v\) would give the missing \(x\leadsto v\). But the reach \(x\leadsto y\) exists, so choose a green path realizing it.

This path avoids \(u,v\), as their green component is isolated. Relative to \(u\), it starts with an out-neighbor \(x\) and ends with an in-neighbor \(y\). For each core vertex its actual spoke from \(u\) has color \(c\) if outgoing or \(\bar c\) if incoming, by the singleton palettes. The same holds for the endpoint spokes by the preceding paragraph. The first actual green edge of the path crossing from an out-neighbor of \(u\) to an in-neighbor of \(u\) makes an actual rainbow directed triangle with \(u\).

### Alternating mixed core, \(m\ge4\)

Use four consecutive core vertices \(p,q,r,s\). Each consecutive forward reach is green because the types alternate, whereas the backwards reach from \(s\) to \(r\) is forbidden. Vertices \(s,p\) have opposite types and are nonconsecutive, so \(s\leadsto p\) exists and is green. Then \(s\leadsto p\leadsto q\leadsto r\) is that missing green reach, a contradiction. This argument does not assume green is acyclic.

### Alternating mixed core, \(m=1,2,3\)

Let \(i=i_1\) have type \((a,b)\), with \(b=\bar a\). The \(a\)-strong component of \(u\) contains \(i\). It excludes \(x\), which \(i\) misses; \(y\), which \(u\) misses; and \(v\), by the hole. The vertex \(i_2\), if present, has opposite mixed type and no red/blue reach to or from \(i\). For \(m=1,2\) the \(a\)-strong component is exactly \(\{u,i\}\), impossible in an oriented graph.

For \(m=3\), the last core vertex \(k=i_3\) again has type \((a,b)\), so that \(a\)-strong component is exactly \(\{u,i,k\}\). Similarly, \(v\) is mutually \(b\)-reachable with \(i,k\); \(u\) and \(i_2\) are excluded for the same reasons, \(x\) misses \(v\), and \(y\) misses \(k\) which is \(b\)-reachable from \(v\). Thus the \(b\)-strong component of \(v\) is exactly \(\{v,i,k\}\). Every vertex of a monochromatic walk between members of a strong component lies in the component. On three vertices in an oriented graph, strong connectivity therefore requires all three arcs of that color forming a directed triangle. Both components would then require the unique actual arc on \(i,k\) in different colors, impossible.

### Empty core (\(n=4\))

Label the cycle \(v\to x\to y\to u\to v\). The singleton palettes for \(v\leadsto x\) and \(x\leadsto u\) are \(a,\bar a\), and those for \(v\leadsto y\) and \(y\leadsto u\) are \(b,\bar b\); this follows from \(v\nleadsto u\) and the disjointness argument for two colors. The missing \(y\leadsto x\) forces \(u\leadsto x\) to have only color \(b\) and \(y\leadsto v\) to have only \(\bar a\). If \(x\leadsto y\) were color \(e\in\{R,B\}\), we must have \(e\ne b,\bar a\) to avoid the missing \(u\leadsto y\) and \(x\leadsto v\). This forces \(e=a\) and \(b=\bar a\); then \(x\leadsto y\leadsto u\) has color \(a\), a contradiction. Hence the actual cycle arc \(x\to y\) is green. The actual \(u\to x\) and \(y\to u\) have colors \(b,\bar b\) and complete a rainbow directed triangle.

## 3. Consequences and independent checks

Theorem 3.1 excludes singleton components of each color; the theorem just proved excludes size two. With \(h\) components a color has at least \(n-h\) edges, while \(h\le n/3\), establishing the claimed lower bound. One sufficient condition for the SSW conclusion is that every nonempty induced subtournament has some color with a component of size at most two. The matching-color case is immediate even for perfect matchings. These statements do not assert that a color graph with few *global* edges forces a source without controlling its induced subgraphs.

A further **computer-checked** corollary: if for one color the union of components of order at least three has at most nine vertices in the input tournament, then the conjecture holds for that tournament. Under vertex deletion these vertices cannot spread to original components of size at most two. So an induced-minimal bad subtournament would have at most nine vertices. We independently excluded all orders 4–7 by an exact incremental monochromatic-reach search and 4–9 by Z3 over a Boolean CNF (no Lean certificate claimed for those whole finite cases). The SAT clauses use arc literals and per-color reach literals, transitivity, no rainbow actual arcs, fixed cycle direction, and forbidding the reverse reach on that cycle. A candidate would give a satisfying assignment by using its actual arcs and actual reaches; a monochromatic cycle is impossible, so rotation and color permutation let us normalize the first two cycle arcs red and blue. Existence of paths for auxiliary reach variables need not be encoded, since UNSAT of this relaxation already excludes actual examples. These finite checks support the corollary, not the paper theorem.

Reproduce:
- `node audit_hamilton_unrestricted.js 7`
- `python3 audit_hamilton_sat.py 9` (uses libz3.so.4)
- `lean SSWIsolatedBridges.lean` (Lean 4.33.1, `import Init` only; seven abstract implication/count audits, no `sorryAx`); those bridge lemmas do not formalize the whole graph argument or its cited results.

This is a research-stage refinement; neither a stock verdict nor an official submission is claimed.
