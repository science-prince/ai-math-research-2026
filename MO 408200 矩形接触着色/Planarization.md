# A conditional planarization route, and why the planar coloring must be chosen

Scope: axis-aligned positive-area rectangles with disjoint interiors. This supplement gives a sufficient condition for five colors, an exact obstruction to using an arbitrary planar four-coloring, and a counterexample to a degeneracy shortcut. It leaves the general and axis-aligned five-color upper bounds open.

## 1. Natural 1-planar drawing and the stable junction transversal

For a pair sharing a segment, take a distinct representative in the relative interior of the common segment away from the finitely many corners. No other rectangle contains such a point (the two rectangles occupy the two surrounding open half-neighborhoods). For a pair sharing only a point, use its common corner as port. Connect a rectangle's center to all its distinct boundary ports by radial segments. Their interiors lie in that rectangle; different rays meet only at the center. Thus different ports do not create crossings.

A common corner of exactly two or three rectangles hosts at most one point-only pair: it must occupy opposite local quadrants, and at most one opposite pair exists with fewer than four occupied quadrants. At a four-fold corner the four rectangles occupy the four open quadrants. Consecutive quadrants share a short positive-length segment, so those edges use their separate segment ports. The two point-only edges join opposite quadrants and, in a small port disk, are drawn to cross each other once transversely. Because there are only finitely many ports, the local disks can be chosen disjoint and to avoid unrelated arcs. The result is a 1-planar drawing with one crossing at each four-fold corner and no other crossings.

If an independent set of rectangles meets every four-fold corner, deleting those vertices deletes at least one edge of each crossing in this drawing. The rest is planar, so the Four Color Theorem colors it with four colors. Give the independent set a fifth color. This is a sufficient condition, not a statement that all layouts meet it or that a five-coloring must arise this way. Albertson/Wenger studied the analogous “good set” for independent crossings in abstract drawings; see the [RIT bibliography for Wenger](https://www.rit.edu/science/paul-wenger-legacy) and [Luiz–Richter, section 5 and Figure 8](https://www.researchgate.net/publication/264196059_Colorings_and_Crossings). A graph with five independent crossings can lack a good set; such a general graph example is not automatically representable by these rectangles. [Král'–Stacho](https://arxiv.org/abs/0811.2702) already proves five colors for independent-crossing graphs even when no such transversal is known. In particular, the three crossings of the [13-box construction](ThirteenRectangles.md) are vertex-disjoint, so their independent-crossing theorem applies there.

A bounded exact integer-grid pilot checked 12,000 generated rectangular-board dissections, of which 10,071 had at least one four-fold corner. All those tested had a stable junction transversal; so did the archived 13- and 16-box witnesses. This is exploratory only: the search was neither exhaustive over a whole grid size nor a proof of universal existence. [Reproduction script](GoodSetPilot.js) and [observed output](GoodSetPilot.log).

## 2. Delete the same diagonal orientation; fixed-color repairs become 2-SAT

Use Cartesian axes in this section (x east, y north). At every four-fold corner delete the edge from the SW rectangle to the NE rectangle. The graph \(P\) left over is planar by the preceding drawing.

The deleted graph is a disjoint union of directed paths and isolated vertices. A rectangle has at most one outgoing deleted edge (at its top-right corner, where it is the SW rectangle) and at most one incoming deleted edge (at its bottom-left corner, where it is NE). No directed cycle exists: the lower-left-corner value \(x+y\) strictly increases at every edge by the positive width plus height of the starting rectangle. An undirected cycle in a graph with in- and outdegree at most one would be directed; hence there are no undirected cycles either.

Fix a proper four-coloring \(c\) of \(P\). An edge of the full graph \(G\) is a *conflict* if its endpoints receive the same color under \(c\). Conflicts are a subset of the deleted edges, and their nontrivial components are monochromatic subpaths. If a set \(S\) is recolored with a single new fifth color, the resulting coloring is proper exactly when \(S\) is independent in \(G\) and contains an endpoint of every conflict edge. One may discard from \(S\) any vertex not incident with a conflict edge.

On a conflict subpath every edge needs an endpoint in \(S\), and at most one endpoint can lie in \(S\). Thus selected vertices alternate and exactly one of the two parity classes of the path must be picked. Introduce a Boolean variable \(X_i\) whose value is the chosen parity on each nontrivial conflict path \(i\). Any \(G\)-edge from a vertex of parity \(p\) on path \(i\) to a vertex of parity \(q\) on a distinct path \(j\) gives the 2-SAT clause
\[
(X_i\ne p)\ \lor\ (X_j\ne q).
\]
Within a path no additional clause is needed: the vertices all have the same original color, so no retained edge can join them, and a deleted edge joining them is itself a conflict and therefore joins consecutive (opposite-parity) vertices. Edges to vertices outside the conflict paths introduce no clause because such vertices retain old colors. Consequently this 2-SAT system is **equivalent** to existence of an independent fifth-color repaint that repairs the chosen coloring \(c\). It is not claimed to be satisfiable for an arbitrary \(c\), or to be an equivalent formulation of all possible five-colorings.

## 3. An exact obstruction to repainting an arbitrary planar four-coloring

Take the ordinary \(4\times4\) unit grid, rectangles \(R_{i,j}=[i,i+1]\times[j,j+1]\) for \(0\le i,j<4\). Delete the SW–NE diagonals as above. The coloring \(c(R_{i,j})=i-j\bmod3\) is proper on \(P\): a side step changes \(i-j\) by \(\pm1\), and a retained NW–SE diagonal changes it by \(\pm2\). Every deleted SW–NE diagonal is monochromatic.

At any four-fold corner where a deleted diagonal conflicts, each of the two side-corner rectangles touches both endpoints of that diagonal. A side-corner rectangle therefore cannot be in any independent conflict-edge cover: choosing it would prevent choosing either endpoint of the conflict edge. The interior rectangles \(R_{1,1}\) and \(R_{2,2}\) each occupy the **NW** side corner at a different four-fold corner, respectively \((2,1)\) and \((3,2)\). They are both forbidden in such a cover, yet they are the two endpoints of the deleted SW–NE diagonal at \((2,2)\). Hence no independent repair exists, even without presupposing the parity formulation.

The same full grid of course has a proper four-coloring \(2(i\bmod2)+(j\bmod2)\); the obstruction concerns the particular planar coloring \(i-j\bmod3\), not the applicability of five colors to the grid and not the possible existence of another repairable planar coloring for a general layout. The open step in this approach is to choose a suitable planar four-coloring, or to construct a geometric stable transversal by a different argument.

## 4. A 32-rectangle counterexample to 5-degeneracy

Use an outer \(8\times8\) board. Frame the inner \([1,7]\times[1,7]\) square with the four rectangles \([0,8]\times[0,1]\), \([0,8]\times[7,8]\), \([0,1]\times[1,7]\), and \([7,8]\times[1,7]\). Partition the inner square into four \(3\times3\) corner panels, taking reflected copies of this seven-rectangle tile pattern, with the displayed corner adjacent to the two exterior frame strips:
\[
\begin{matrix}
A&B&B\\
A&C&D\\
E&F&G
\end{matrix}
\]
Equivalently in local closed-box coordinates \((x_0,y_0,x_1,y_1)\), the panel is
\[
(0,0,1,2),\ (1,0,3,1),\ (1,1,2,2),\ (2,1,3,2),\
(0,2,1,3),\ (1,2,2,3),\ (2,2,3,3).
\]
Each outer strip has degree 6. In each panel the degrees in this box order are \(6,6,6,7,6,8,8\); reflection gives the same sequence in all four panels. Thus the entire contact graph has minimum degree six, disproving 5-degeneracy for axis-aligned rectangle contact graphs. It does not support a six-color lower bound: there is an explicit four-coloring in the audit. Continuous interval intersection and independent lattice-cell geometry give the same 106 edges. All 32 closed boxes, all degrees and the four-coloring are in [PlanarizationAudit.log](PlanarizationAudit.log).

The [exact audit](PlanarizationAudit.js) also checks the planar-repair condition independently on the grid (including exhaustive independent-cover rejection) and exhibits valid parity repairs for one chosen planar coloring on each of the 13- and 16-box constructions. These are checks of the conditions and obstruction, not evidence that the unrestricted official target has been solved.
