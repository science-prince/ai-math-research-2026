# Three complete ordinary five-star families in the order-27 Steiner branch

This is a partial 6-packing, not a solution of the registered S(6,9,45) existence question. Use the Heisenberg action on a regular orbit R of 27 points and two nine-point shores X and Y in normalized center case (1,0). The 899-block pinned earlier fixture consists of 413 short-orbit blocks, six free (R, X, Y) occupation (1,4,4) orbits, and twelve free stabilized-five-star orbits. Release the six double-duty orbits and six stabilized X orbits but keep all 575 other blocks. The original 413 and 162 retained Y blocks are fully reconstructed by the verifier.

Starting with an 8+8 simultaneous partial pair on the two non-sparse X anchors and refilling the uncovered exterior points after removing selected seed orbits yielded 9+9. This is a positive witness, not an exhaustive claim about the 575-block base. The balanced complete Y family is taken from a compatible earlier single-family choice, and each of its blocks meets every new X-occupation block in at most five points by the cross-shore bound. The replayer also checks literal overlaps through the complete six-set incidence inventory; it does not need to trust the heuristic or the bound.

| Fixed literal witness | blocks | distinct sixes | invariant sixes | stabilized X | stabilized Y | completely covered ordinary families |
|---|---:|---:|---:|---:|---:|---|
| triple | 1304 | 109536 | 1347 | 0/648 | 648/648 | X1, X2, Y2 |
| triple plus five restored lifts | 1439 | 120876 | 1347 | 540/648 | 648/648 | X1, X2, Y2 |

The zero-based ordinary anchor family masks are regenerated and sorted; the respective complete anchors are (12213813248,12482248704,6390911336448). Each complete family covers exactly 972 six-sets. The other five ordinary families have no coverage in these particular checkpoints. The restored witness preserves the entire first-stage triple packing. Both results have fewer total blocks than the older 1979-block two-family witness; the advance is **simultaneous full coverage of three ordinary families**, not total size.

## Exact test for restoring both remaining stabilized five-stars into the fixed triple

There are two X anchor representatives of orbit length nine. Each anchor stabilizer H has order three and partitions the 36 exterior points into twelve three-cycles. This restoration search is specifically over nine-blocks with exactly five points in X, so a block with that anchor is the anchor plus a four-set off X. It is free under H, since a four-set on free three-cycles cannot be setwise stabilized. If the four-set meets one cycle at least twice, a nonidentity image intersects it, so the corresponding two distinct blocks share at least six points. Conversely taking four different exterior cycles is enough for self-compatibility under H; self-compatibility under all of P is tested explicitly. Each resulting orbit covers four distinct cycle obligations for that anchor, i.e. 9 × 12 = 108 point-labelled stabilized six-set obligations (nine anchor translates, and three exterior points in each of four cycles).

The 1304-block fixture is invariant. Compatibility of one candidate representative with each literal base block is therefore equivalent to compatibility of the whole developed candidate with the base. The program enumerates all exterior four-sets for each pinned anchor; each admissible orbit has exactly three representatives at that anchor, from which the smallest is kept. It checks all group moves and all needed comparisons with the fixed base. This yields 74 and 91 candidates. Compatibility of two orbits is tested by comparing a representative with every translate of the other. Two such new orbits are compatible exactly when their sets are distinct and all such intersections are at most five (a repeated fixed nine-block would violate the same test). Thus any jointly usable family is a clique. The increasing-index clique recursion discards only nodes that have too few remaining vertices to improve the incumbent. There is no time/node cap in the exact verifier. Its 6,316 visited nodes prove that at most five such exact-five-X orbits can be jointly added to **this fixed 1304-block packing**. A literal five-orbit witness is checked independently; a different earlier choice of ordinary blocks may allow more.

## Replay

Run `python3 verify.py`. To reproduce the full finite restoration check, run:
```sh
g++ -O3 -std=c++17 stable.cpp -o stable
python3 verify.py --emit-stable | sed -n '3,32p' | ./stable
```
The section of lines 3 through 32 is the emitted numeric input (base cardinality, masks, two stable anchors, and 27 permutations), isolated from both replay summaries. Source and logs are hashed. Python regenerates the action, independently develops every block and checks uniqueness of each covered six-set. Both packings and the numerical obstruction are computation-verified, not full formal proof of the original theorem.

Provenance: the pinned R37 `verify.py` (SHA-256 `6488e7e2876092eed195aa525065b2a62a3a3d720cdd11712425111c5641d23c`) and `verify_lifts.py` (SHA-256 `8e023a4c7ded1844a6a5f2274120d4c553f3bd73b64bc49b911b24d7c1224b89`) supply the stored case coordinates and 899-block coefficients. The ordinary masks themselves are literals in `witness.json`.
