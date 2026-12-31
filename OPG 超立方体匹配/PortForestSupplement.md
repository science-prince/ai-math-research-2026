# Port forests: replacing one real compensator by cubical blocks

**Supplement to the one-sided theorem.** Research-stage paper proof and an exact Q_7 witness. This strictly enlarges the class detected by the earlier whole-half condition even if that condition is tested over every coordinate cut and both orientations. It is not a proof of the official >5-direction leaf.

## Span A by port paths, not necessarily by one path

Write A,B for opposite half-cubes, M_A,M_B for the restrictions of the prescribed real matching, X for its crossing labels in A, and Y for the mirror image of the vertices missed by M_B. Assume Y is nonempty.

**Forest transfer lemma.** If A contains a spanning collection of pairwise vertex-disjoint nontrivial real cube paths, whose endpoint set is exactly Y and whose union contains M_A, then M extends to a Hamilton cycle, using precisely the seam crossings indexed by Y.

For each path with ends a,b, pair a* with b* in the complete graph on B. All these ends are distinct because path vertex sets are disjoint. Each point of Y is used once, so the virtual matching saturates exactly the unmatched vertices of M_B and shares no endpoint with M_B. Fink's complete-graph pairing theorem makes the resulting perfect pairing a Hamilton cycle together with real B edges disjoint from the pairing. Replace every virtual edge a*b* by the path from a* across the side reflection, along the corresponding A path, and across again into b*. The virtual edges were distinct; the replacement interiors are disjoint and cover A; thus the resulting tour is one simple cube Hamilton cycle. It retains all M_A and M_B edges, and all original seam edges because X⊂Y. This is the same expansion as the base theorem, but it only uses its final path-forest data.

**Block criterion.** Partition A into cubical blocks A_i, each of dimension at least five, and assume every edge of M_A lies wholly within a block. Require that each Y_i=Y∩A_i has at least two vertices, is parity balanced, and has a real matching J_i leaving exactly two Y_i vertices s_i,t_i. The matching J_i must be vertex-disjoint from the M_A edges of its block, at least one of s_i,t_i must be uncovered by those edges, and their union with J_i must use at most five directions within the block. Different blocks may use different direction sets. Then the forest transfer lemma applies.

Indeed, on each block the two unpaired sites have opposite parity. Start the Fink–Hotmar Thm. 8 Hamilton path at the uncovered one; C1–C3 are all excluded, even if the other end is covered. Cut the J_i edges; neither end was matched by J_i, and no interior site loses two path edges. This leaves nontrivial paths partitioning the block, containing all its prescribed edges and using exactly the ports Y_i as endpoints. Taking the union across the disjoint blocks covers A and does not omit any M_A edge. No block with empty Y_i is allowed in this criterion. When each block has exactly two opposite-color ports with at least one unused by its prescribed matching, every J_i can be empty. A global real J need not exist at all.

## A strict Q_7 example against all fourteen oriented whole-half cuts

Use binary integer labels 0 through 127; a direction is its one-hot XOR mask. The exact 63-edge matching, two 32-vertex A paths, and the full Hamilton cycle are in the accompanying log. Its only two holes are **3 and 28**, at distance 5 since their XOR is 31. Since all other 126 vertices are already matched, any perfect matching extending this matching would need the nonexistent edge between those two holes. All seven directions occur, in the multiplicities (5,7,7,7,29,4,4) for masks (1,2,4,8,16,32,64).

Use outer split mask 64, A=[0,63]. Its prescribed seam endpoints, and also its full set of B-free reflected ports, are **Y={0,14,33,55}**. Split A into [0,31] and [32,63] along mask 32. These are Q_5 blocks and no M_A edge crosses between them. The respective port pairs are (0,14) and (33,55). They are opposite-color and each lies at distance three inside its block; both endpoints of each pair are uncovered by the respective internal M_A. Thus each block has the theorem with J_i empty. The logged two A paths, completing the B pairing by Fink's recursion and expanding, give a direct full certificate using all four seam edges.

In contrast, the previous one-whole-half sufficient condition fails for **every** one of the fourteen oriented choices. Here is the complete classification from the literal edge table (label each oriented half by the fixed bit value 0 or 1):

| Cut XOR mask | Tested orientations | Obstruction to previous one-whole-half criterion |
|---:|:---:|:---|
| 1 | 0,1 | Each proposed A uses all six inner directions {2,4,8,16,32,64}. |
| 2 | 0,1 | Each uses {1,4,8,16,32,64}. |
| 4 | 0,1 | Each uses {1,2,8,16,32,64}. |
| 8 | 0,1 | Each uses {1,2,4,16,32,64}. |
| 16 | 0,1 | Each uses {1,2,4,8,32,64}. |
| 32 | 0,1 | Each uses {1,2,4,8,16,64}. |
| 64 | 0 | Its four Y vertices induce no cube edge. Pairing all but two would require one real J edge. |
| 64 | 1 | The six port labels reflected from the low half are {0,3,14,28,33,55}, in low-label notation. The ports labelled 3 and 28 are both already used by the internal matching of the high half, so they would have to be the two leftover ports and neither would be a free endpoint. |

The support check uses internal matching edges only. The empty-port clause cannot rescue any of these cases: the recorded port counts in all fourteen orientations are positive. This rules out all whole-half oriented choices, not the existence of other Hamilton extensions. A direct V8 verifier rebuilt the cube distances, matching incidence, both local paths, inner direction supports per split, four port crossings, and full cycle from the literal logged lists, independent of the Python search and its Fink recursion.

The logged Python replay constructs the matching by small alternating paths and safe square flips, supplies the two local paths by search with prescribed-edge checks, and independently checks the final cycle. The paper block criterion is general; the exact replay is just its strict separating example. No new official proof, stock Lean pass, or universal claim is made.
