# Sands–Sauer–Woodrow: the case of a matching color

**Complete paper proof for this restricted class; the original three-color conjecture remains open.** Wider / dot + GPT-6.2 Sol(max), January 1, 2027.

**Theorem.** Let \(T\) be a finite nonempty tournament colored red, blue, and green. Suppose the edges colored green form a matching when directions are forgotten. If \(T\) has no directed rainbow triangle, some vertex has a monochromatic directed path to every other vertex. The matching has no restriction on its size or orientation, and may cover the entire vertex set.

The parent is the [Open Problem Garden problem](https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles), also encoded by [Left to Solve](https://lefttosolve.com/p/opg-monochromatic-reachability-vs-rainbow-triangles). We use the original finite two-color theorem of [Sands–Sauer–Woodrow](https://doi.org/10.1016/0095-8956(82)90047-8) (also reviewed in [Georgakopoulos–Sprüssel, §1](https://arxiv.org/abs/0904.1967)) and the known Shen failure-cycle reduction; see the latter paper, Lemma 2.1. The [corresponding LTS reduction](https://github.com/lefttosolve2/open-math-agents/blob/6b62f2ff60cc4f2309795f1b9526f97677a15fd0/reductions/opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R1.lean) and [already accepted four-vertex proof](https://github.com/lefttosolve2/open-math-agents/pull/424185) are prior. The new argument here excludes every size in the matching class by typing the two remaining colors around a green edge. No claim of priority over all prior literature is made.

## 1. Failure cycle and an isolated green edge

Choose a counterexample of minimum order **within the matching-color class**, which is closed under taking induced subtournaments. For each vertex \(v\), choose a monochromatic source \(s(v)\) of \(T-v\). In \(T\), this vertex reaches every vertex other than \(v\) and itself, and does not reach \(v\). Therefore \(v\to s(v)\) is an actual arc. The map \(s\) is injective because a source missed by this test cannot miss two vertices. It is a permutation. Any proper orbit would be a counterexample on its own induced vertices, since every vertex in that orbit would miss its predecessor even in \(T\). Hence the permutation is one directed Hamilton cycle, with each vertex reaching every distinct vertex except its predecessor. Its length is at least four: a directed three-cycle without a rainbow triangle has two successive arcs of one color, giving a forbidden reach to a predecessor.

Use \(P_c(i,j)\) to mean reachability of \(j\) from \(i\) in a nonempty path of the color \(c\), for \(c\in\{R,B\}\). These relations are transitive. Green monochromatic reaches between distinct vertices are exactly the actual green arcs, because these arcs form a matching.

If each unordered pair has a reach in at least one direction in \(R\) or \(B\), choose one such direction and color on every pair to form a two-colored tournament. A monochromatic path there expands to a monochromatic walk in \(T\), so SSW would yield a source in \(T\). Consequently choose a pair with neither red nor blue reach in either direction. Its original arc is green; call it \(u\to v\). Since \(v\) does not reach \(u\) in any color, this arc is a step of the failure cycle. Relabel the cycle as
\[
   v=0\ \to\ 1\ \to\ 2\ \to\ \dots\ \to\ n-2\ \to\ u=n-1\ \to\ v.
\]
In particular \(1\) does not reach \(v\), and \(u\) does not reach \(n-2\). Every allowed reach incident to \(u\) or \(v\), other than the green arc between them, uses \(R\) or \(B\), since these vertices meet no other green arc.

We will use the actual-arc rule
\[
  \text{there is no }v\to z\to u\quad(z\ne u,v).
\]
Both arcs of such a path would be red or blue; if equal they give a forbidden reach \(v\leadsto u\), and if unequal they give a directed rainbow triangle with \(u\to v\).

## 2. Color types on the core (\(n\ge5\))

Put \(x=1\), \(y=n-2\); call vertices \(2,\ldots,n-3\) the core. Core vertices have reaches both ways to both \(u\) and \(v\), in red or blue. For a core vertex \(i\) there are colors \(a_i,b_i\in\{R,B\}\) with the four singleton reach-color sets
\[
 u\overset{a_i}{\leadsto} i,\qquad
 v\overset{b_i}{\leadsto} i,\qquad
 i\overset{\overline b_i}{\leadsto}u,\qquad
 i\overset{\overline a_i}{\leadsto}v.
\]
Indeed, for each of \(u\leadsto i\leadsto v\) and \(v\leadsto i\leadsto u\), the two nonempty palettes must be disjoint, since \(u,v\) have no red/blue reach in either direction. Here an overbar switches red and blue.

For consecutive core vertices \(i,j=i+1\), the absent return \(j\nleadsto i\) gives
\[
 (a_j,b_j)=(b_i,a_i):
\]
if \(a_i\ne b_j\) the path via \(u\) has one color, and if \(b_i\ne a_j\) the path via \(v\) does. If a mixed type \((R,B)\) meets its opposite \((B,R)\), there is **no red/blue reach between them in either direction**. In the \(i\to j\) direction, a color \(a_i\) would add that color to the singleton palette of \(u\leadsto j\); a color \(b_i\) would add it to \(v\leadsto j\). Reverse the roles for the other direction. Therefore a consecutive mixed pair has a green failure-cycle arc. Three consecutive mixed core vertices would require two incident green arcs, impossible. Thus either all core vertices have the same type \((c,c)\), or there are just one or two core vertices of mixed type.

### Nonmixed core

Write \(i=2\), \(j=n-3\), permitting \(i=j\) when \(n=5\). The missing \(i\leadsto x\) forces **both** \(u\leadsto x\) and \(v\leadsto x\) to be singly colored \(c\), using \(i\leadsto u,v\) in \(\bar c\). Similarly the missing \(y\leadsto j\) forces **both** \(y\leadsto u\) and \(y\leadsto v\) to be singly colored \(\bar c\), using \(u,v\leadsto j\) in \(c\).

There can be no red/blue reach \(x\leadsto y\): in color \(c\) it would concatenate with \(u\leadsto x\), while in \(\bar c\) it would concatenate with \(y\leadsto v\), giving one of the missing predecessor reaches \(u\leadsto y,\ x\leadsto v\). The pair \(x,y\) is nonconsecutive and \(x\) must reach \(y\) in \(T\). Thus \(x\to y\) is actual green. Since \(v\to x\) is actual, the rule from §1 forces \(u\to x\) to be actual, hence colored \(c\); \(y\to u\) is actual as a cycle step, hence colored \(\bar c\). Now \(x\to y\to u\to x\) is a directed rainbow triangle.

### Mixed core

There are one or two core vertices, \(n=5\) or 6. Let \(i=2\), set \(a=a_i\), and \(b_i=\bar a\). Then \(u,i\) are mutually reachable in \(a\), i.e., they lie in the same strongly connected component of the color-\(a\) digraph. This component cannot contain \(x\), since \(i\nleadsto x\); cannot contain \(y\), since \(u\nleadsto y\); and cannot contain \(v\), since neither of \(u,v\) red/blue-reaches the other. In the two-core-vertex case, the other core vertex has the opposite mixed type and has no red/blue reach to or from \(i\), so is not in this component either. Consequently the color-\(a\) component is exactly the two vertices \(u,i\). This is impossible in an oriented graph: every vertex of a path between members of a strong component lies inside it, but one arc on two vertices cannot give reach both ways.

## 3. Four vertices (standalone matching argument)

The cycle is \(v\to x\to y\to u\to v\). The reaches \(v\leadsto x\) and \(x\leadsto u\) exist in red/blue and have singleton opposite colors \(a,\bar a\) because \(v\nleadsto u\) there. Similarly \(v\leadsto y\) and \(y\leadsto u\) have singleton opposite colors \(b,\bar b\). The missing reach \(y\nleadsto x\) forces \(u\leadsto x\) to have only \(b\) (using \(y\leadsto u\)) and \(y\leadsto v\) to have only \(\bar a\) (using \(v\leadsto x\)).
  
If \(x\leadsto y\) had an \(R/B\) color \(e\), it cannot be \(b\) (would give \(u\leadsto y\)) or \(\bar a\) (would give \(x\leadsto v\)). With only two colors this forces \(b=\bar a\) and \(e=a\). But then \(x\leadsto y\leadsto u\) has color \(a\), contradicting the singleton \(\bar a\) for \(x\leadsto u\). So the actual cycle arc \(x\to y\) must be green. As before \(v\to x\) forces the actual \(u\to x\), now with color \(b\), while the actual \(y\to u\) has color \(\bar b\). The resulting \(x\to y\to u\to x\) is rainbow. This finishes the theorem.

## 4. Boundary of the proof for asymmetric reach cycles

The same argument yields a useful conditional constraint without assuming that the original tournament is a minimum counterexample. Call an arc of the full monochromatic closure *asymmetric* when its reverse is absent. If the asymmetric closure has a directed cycle, choose a shortest such cycle. Any chord between nonconsecutive cycle vertices is now symmetric in the **full** closure, since an asymmetric chord would shorten the cycle. Each cycle arc is also an actual tournament arc: if the original orientation were opposite, the reverse reach would exist. Thus the reach constraints used in §§1–3 hold on these cycle vertices, but monochromatic paths can leave the cycle. Two-color completion still applies to the cycle vertices if there is no red/blue hole, by expanding the abstract arcs in the full tournament.

It follows that this shortest asymmetric cycle cannot have length 4 or at least 7, and if its length is 5 or 6 its core must have mixed types. The two indicated vertices \(u,i\) are in a monochromatic strong component containing no further cycle vertex, so that component must contain a vertex outside the cycle. This explains why the argument proves a source in the matching class by induced minimality, but does not yet prove that its entire monochromatic closure has no asymmetric cycle.

## 5. Checks and scope

The finite checks do **not** supply the all-order proof. They enumerate the directed Hamilton cycle with at least one green arc (fixed at \(n-1\to0\)) and actual colored chords, requiring only the weaker conditions of no directed rainbow triangle, a green matching, and no monochromatic reach along any backward cycle edge. They do **not** impose complete reachability of nonconsecutive pairs, yet no assignment survives through \(n=8\) in the JS enumeration. The Python fresh-Warshall search, with a different ordering of chords, independently excludes \(n\le7\). The paper proof uses the stronger minimum-counterexample reach conditions for arbitrary \(n\).

This proves the whole matching-color subcase, including perfect matching color classes and all genuinely three-colored orientations allowed by it. It does not settle the unrestricted LTS conjecture or an entire currently targeted official leaf. This archive is not marked as a Lean proof, a stock-check pass, or an official submission.

**Follow-on:** [a full paper proof of the stronger no-isolated-color-edge theorem](NoIsolatedColorEdges.md), without any acyclicity assumption.
