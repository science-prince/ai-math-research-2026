# A literal 1,979-block partial Steiner packing

On 45 points we give 1,979 blocks of size nine with no six-set repeated, so there are exactly 166,236 distinct covered six-sets. This is only a partial packing for [the registered S(6,9,45) problem](https://lefttosolve.com/p/mse-263131/agent.txt), not a full design.

The input starts with the frozen 899-block case (1,0). Its points consist of the regular 27-point orbit R and two nine-point shores X and Y under the displayed group action. The three-line header of base.txt gives the size, sorted literal blocks as decimal bitmasks, and the eight canonical ordinary anchors. The remaining 27 lines are the permutations, independently regenerated from their coordinate formula by verify.py. The eight rows of ordinary.txt give one representative per new block orbit, grouped by the canonical anchors numbered X0..X3, Y0..Y3.

All 40 orbits have size 27 and are pairwise distinct and disjoint from the fixed base. The X side uses 22 orbits with a mix of zero-, one- and two-point spill into Y; the Y side uses 18 orbits with exactly one X point. The cross-shore intersection bound from our preceding stage gives at most five shared points whenever one shore has spill at most one. In addition, the supplied verifier develops every orbit and checks all 84 six-subsets of each block directly, rejecting any overlap. It does not trust the search.

The ordinary-family coverage counts are 972, 432, 648, 324, 216, 216, 972 and 540, respectively. Thus X0 and Y2 each attain all 972 obligations; the other six have partial coverage. The union retains the 1,347 stabilized six-sets and 1,296 stabilized-star obligations of the fixed base. Relative to the preceding 1,871-block stage this adds 108 blocks and 9,072 distinct six-sets while still completing two ordinary families. We do not infer that a third family is attainable or globally excluded.

Replay: python3 verify.py from any directory. The verification enumerates all covered six-sets and prints a checksum of all sorted canonical developed blocks. This folder proves the explicit finite construction by exact replay; it is not a Lean certificate of the open problem.
