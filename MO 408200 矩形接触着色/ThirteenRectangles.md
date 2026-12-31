# Thirteen rectangles requiring five colors

**Improved finite construction.** Thirteen axis-aligned rectangles tile the whole 4-by-6 board with integer coordinates. Its exact rectangle-contact graph has 32 edges, is not 4-colorable, has an explicit 5-coloring, and becomes 4-colorable after deleting any one vertex. This supersedes the size of our [16-rectangle witness](SixteenRectangles.md), not the unresolved upper bound or minimum-size question.

## Coordinates and graph
Each row represents a closed rectangle [x0,x1] × [y0,y1]. Indices are 0-based and y increases downward.

| i | x0, y0, x1, y1 |
|---:|:---|
| 0 | 0, 0, 2, 1 |
| 1 | 2, 0, 3, 1 |
| 2 | 3, 0, 4, 6 |
| 3 | 0, 1, 1, 3 |
| 4 | 1, 1, 2, 2 |
| 5 | 2, 1, 3, 2 |
| 6 | 1, 2, 3, 3 |
| 7 | 0, 3, 1, 5 |
| 8 | 1, 3, 3, 4 |
| 9 | 1, 4, 2, 5 |
| 10 | 2, 4, 3, 5 |
| 11 | 0, 5, 2, 6 |
| 12 | 2, 5, 3, 6 |

The same dissection by unit cells (each label fills precisely the coordinate rectangle):
```text
 0  0  1  2
 3  4  5  2
 3  6  6  2
 7  8  8  2
 7  9 10  2
11 11 12  2
```
The exact edge list, independently checked by continuous interval overlap and by unit-grid edge/corner contacts:
```text
0-1, 0-3, 0-4, 0-5, 1-2, 1-4, 1-5, 2-5, 2-6, 2-8, 2-10, 2-12, 3-4, 3-6, 3-7, 3-8, 4-5, 4-6, 5-6, 6-7, 6-8, 7-8, 7-9, 7-11, 8-9, 8-10, 9-10, 9-11, 9-12, 10-11, 10-12, 11-12
```
The three 4-cliques are **{0,1,4,5}**, **{3,6,7,8}**, **{9,10,11,12}**. They are pairwise vertex-disjoint; vertex 2 is the tall strip.

## Two-case impossibility proof
Assume a proper 4-coloring. Fix the colors of vertices 3,6,7,8 respectively to 0,1,2,3. Vertex 2 touches 6 and 8, so its color is either 0 or 2.

- If vertex 2 has color **0**, then the four top-clique vertices 0,1,4,5 all see a neighbor of color 0: vertices 0 and 4 touch vertex 3, and vertices 1 and 5 touch vertex 2. This 4-clique cannot avoid one of the four colors.
- If vertex 2 has color **2**, vertices 9 and 10 both avoid colors 2 and 3: vertex 9 touches 7 and 8, and vertex 10 touches 2 and 8. They are adjacent, so they take colors 0 and 1 in some order. Vertex 11 touches them both and also vertex 7, so it must have color 3. The bottom 4-clique now forces vertex 12 to have color 2, but vertex 12 touches the strip, vertex 2.

Both possibilities are impossible. This proof is independent of the computational checks.

## Five colors and deletion witnesses
A valid 5-coloring in slots 0–12 is **`1400231320123`**. All 13 one-vertex deletions have these explicit 4-colorings (the deleted slot is “-”):

| Deleted i | Colors |
|---:|:---|
| 0 | `-100231320123` |
| 1 | `0-22130310321` |
| 2 | `20-0132130123` |
| 3 | `020-312310213` |
| 4 | `2300-12310213` |
| 5 | `23110-2301203` |
| 6 | `020313-210213` |
| 7 | `2303012-10213` |
| 8 | `23010123-0213` |
| 9 | `130202103-123` |
| 10 | `0312120130-23` |
| 11 | `12030310213-2` |
| 12 | `202313021031-` |

The [exact machine-readable witness](Witness13.json) and [audit](Audit13.log) preserve the two independent geometry tests, exact DSATUR rejection, independent exact-cover rejection, the standalone unit-propagation certificate, and direct checks of all listed colorings. Use `node Audit.js ./Witness13.json` to reproduce the checks. In the exact-cover route the options for the four anchored color classes number 8, 12, 4, 8; disjoint pair unions number 29 and 13, with no complementary pair. The checked proof tree has eight contradiction leaves.

## Derivation, earlier examples, and scope
This 13-piece layout is a separate contact graph, not a claim that an induced subgraph of one of the known 17- or 18-piece layouts remains 5-chromatic. Starting from the archived 16 tiled boxes, a new 10-box partition of the sub-board [0,4] × [1,5] replaces the 11 old boxes inside it while leaving the other five unchanged. The replacement boxes are:
```text
[0,1,1,2] [1,1,2,3] [2,1,3,2] [3,1,4,2] [0,2,1,3]
[2,2,4,3] [0,3,2,5] [2,3,4,4] [2,4,3,5] [3,4,4,5]
```
Collapse the leftmost column by \(x\mapsto\max(0,x-1)\) on integer coordinate endpoints. Exactly two listed boxes collapse to zero width, [0,1,1,2] and [0,2,1,3], and are deleted; every displayed final box has positive dimensions. This coordinate map can create new adjacencies, so the final 32 contacts and coloring are recomputed directly, rather than inferred by a graph operation. The unit-cell witness independently proves coverage and disjoint interiors of the final board.

The [original MathOverflow question](https://mathoverflow.net/questions/408200/chromatic-number-of-rectangle-tilings) exhibits two 18-piece examples, and [Rod Fletcher's prior diagram](https://mail.pleacher.com/mp/puzzles/mathpuz/map4.html) exhibits a 17-piece one. Targeted public searches did not locate a 13-or-fewer example; there is no claim of global priority or minimality. The three crossing cliques are vertex-disjoint, so the example even has independent crossings in the natural contact drawing. It does not require six colors, does not prove the universal five-color upper bound, and does not close official `mo-408200.R1.H4.R1.H2`. No Lean, official checker, or official submission.
