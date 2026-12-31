# Sixteen rectangles that require five colors

**Scope.** This is an explicit finite lower-bound construction for [MO 408200](https://mathoverflow.net/questions/408200/chromatic-number-of-rectangle-tilings), not an answer to whether all rectangle-contact graphs admit five colors or there is one requiring six. The rectangles tile a single 5-by-6 rectangular board. The adjacency convention is a closed common positive-length segment or a common corner, exactly as in the formal problem. All coordinates are integers; axis-aligned positive-area rectangles have no interior overlap.

## 1. Coordinates and contacts

Number vertices 0 through 15; each row means the closed box [x0,x1] × [y0,y1]. The y-coordinate increases downward in the drawing.

| i | x0, y0, x1, y1 |
|---:|:---|
| 0 | 0, 0, 3, 1 |
| 1 | 3, 0, 4, 1 |
| 2 | 4, 0, 5, 6 |
| 3 | 0, 1, 1, 3 |
| 4 | 1, 1, 3, 2 |
| 5 | 3, 1, 4, 2 |
| 6 | 1, 2, 2, 3 |
| 7 | 2, 2, 3, 4 |
| 8 | 3, 2, 4, 3 |
| 9 | 0, 3, 1, 5 |
| 10 | 1, 3, 2, 4 |
| 11 | 3, 3, 4, 4 |
| 12 | 1, 4, 3, 5 |
| 13 | 3, 4, 4, 5 |
| 14 | 0, 5, 3, 6 |
| 15 | 3, 5, 4, 6 |

For a second view, each entry below is the box occupying a unit cell. The 30 cells are covered exactly once; the occurrences of each label form exactly the box in the table.

```text
 0  0  0  1  2
 3  4  4  5  2
 3  6  7  8  2
 9 10  7 11  2
 9 12 12 13  2
14 14 14 15  2
```

There are exactly 43 edges:
```text
0-1, 0-3, 0-4, 0-5, 1-2, 1-4, 1-5, 2-5, 2-8, 2-11, 2-13, 2-15, 3-4, 3-6, 3-9, 3-10, 4-5, 4-6, 4-7, 4-8, 5-7, 5-8, 6-7, 6-9, 6-10, 7-8, 7-10, 7-11, 7-12, 7-13, 8-11, 9-10, 9-12, 9-14, 10-12, 11-12, 11-13, 12-13, 12-14, 12-15, 13-14, 13-15, 14-15
```

All five 4-cliques are {0,1,4,5}, {3,6,9,10}, {4,5,7,8}, {7,11,12,13}, {12,13,14,15}. The proof below only needs three of them. The [witness JSON](Witness.json) preserves all exact data and a separately checkable 4-coloring obstruction. The [audit](Audit.js) reconstructs the entire adjacency both from closed coordinate intervals and independently from edge/corner adjacency of occupied unit cells.

## 2. Short 4-color impossibility proof

Suppose there is a proper coloring with colors 0,1,2,3. Normalize the 4-clique {4,5,7,8} to colors 0,1,2,3 in that order. Write c_i for the color of vertex i. Since 2 touches 5 and 8, its color is 0 or 2.

- **Case c_2 = 0.** Vertex 11 touches 2,7,8, hence c_11 = 1. Vertex 13 touches 2,7,11, hence c_13 = 3. Vertex 12 touches 7,11,13, hence c_12 = 0. Vertex 6 touches 4 and 7, so c_6 is 1 or 3. Vertex 10 touches 6,7,12, so the pair (c_6,c_10) uses exactly colors 1 and 3. Vertex 3 touches 4,6,10, hence c_3 = 2. But vertex 9 touches 3,6,10,12, which already exhibit all four colors.
- **Case c_2 = 2.** Vertex 1 touches 2,4,5, hence c_1 = 3; vertex 0 touches 1,4,5, hence c_0 = 2. Vertex 3 touches 0 and 4, so c_3 is 1 or 3. Vertex 6 touches 3,4,7, so c_6 is the opposite choice in {1,3}. Vertex 10 touches 3,6,7, hence c_10 = 0; vertex 9 touches 3,6,10, hence c_9 = 2. Now vertex 12 touches 7,9,10, so c_12 is 1 or 3, and vertex 11 touches 7 and 8, so c_11 is 0 or 1.
  - If c_12 = 1, use clique {7,11,12,13}: c_11 = 0 and c_13 = 3. Vertex 14 touches 9,12,13, hence c_14 = 0. Vertex 15 touches 2,12,13,14, all four colors.
  - If c_12 = 3, clique {7,11,12,13} makes the pair (c_11,c_13) use 0 and 1. Vertex 14 touches 9,12,13, so c_14 is the member of {0,1} other than c_13. Vertex 15 again touches 2,12,13,14, all four colors.

This proves impossibility without a search program.

## 3. Five colors and deletion witnesses

In order 0 through 15, this is a valid 5-coloring: **`0302123030112314`**. Each row below gives a valid 4-coloring after deleting the stated rectangle; the absent position is marked “-”. This proves vertex-criticality of this particular graph. It is not a statement that no smaller geometric arrangement can be 5-chromatic.

| Deleted i | Colors in the original 16 slots |
|---:|:---|
| 0 | `-100231012331203` |
| 1 | `1-00231012331203` |
| 2 | `30-0122031312301` |
| 3 | `010-231012331203` |
| 4 | `1300-21012331203` |
| 5 | `13002-1012331203` |
| 6 | `010123-012331203` |
| 7 | `3201012-23031203` |
| 8 | `10103210-2331203` |
| 9 | `030212303-112301` |
| 10 | `1302023131-20321` |
| 11 | `31010221330-2301` |
| 12 | `310102213032-312` |
| 13 | `1303022131023-01` |
| 14 | `03021230301123-1` |
| 15 | `030212303011231-` |

Three computation paths support, but are not premises of, the paper contradiction: exact DSATUR search (44 nodes), an independent normalized exact cover of possible independent color classes meeting every 4-clique (options 5/9/5/13, pair-union counts 12/20, no complementary pair), and a separate unit-propagation proof ledger (8 checked conflict leaves). All 16 deletion strings and the explicit 5-coloring are verified directly on the exact 43 edges. Reproduce with `node Audit.js`; observed output is in [Audit.log](Audit.log).

## 4. Provenance and limits

The [original MathOverflow post](https://mathoverflow.net/questions/408200/chromatic-number-of-rectangle-tilings) gives two 18-rectangle examples and a general upper bound of six (via 4-map graphs). A separate prior [17-rectangle diagram by Rod Fletcher, hosted by David Pleacher](https://mail.pleacher.com/mp/puzzles/mathpuz/map4.html) is smaller than those two. Its [final diagram](https://mail.pleacher.com/mp/mgifs/gifs24/fig4.png) has the four central squares, eight pieces in the first surround, four more pieces added on the sides, and the final fifth-color rectangle. One intermediate 17-rectangle merge of the original Fig. 2 is isomorphic to Fletcher's graph; that intermediate merge is **not** claimed as new. The 16-piece configuration here was found by replacing nine pieces inside the top-left 3-by-5 rectangle of the other intermediate merge with eight pieces, keeping the exterior eight pieces. It is smaller than the 17- and 18-piece reference constructions examined. A targeted source search did not locate a published configuration of size at most 16, but this is not a priority or global smallest-size claim.

Official main already proves the other R1 branches and the n≤6 branch of R1.H4.R1. The exact remaining target `mo-408200.R1.H4.R1.H2` asks for five colors in all relevant configurations with n≥7. The present lower-bound example is consistent with that statement. It is neither a sixth-color counterexample nor a complete upper bound for the axis-aligned or general case. No Lean, original stock run, or official submission.
