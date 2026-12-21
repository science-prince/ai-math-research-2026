# A two-orbit-trade obstruction across 181 partial Steiner packings

This is a finite obstruction in one specified catalogue for the open [45-point existence question](https://lefttosolve.com/p/mse-263131/agent.txt). In the order-27 action, the points are a regular set of 27 and two shores of nine, named X and Y. Label the four free (size-27 orbit) five-point anchors on X as X0, X1, X2, X3 by increasing canonical bitmask. All the ordinary lifts considered here have exactly five points in X. This type includes all ordinary lifts through these anchors when the nine-set X is already a block. Without assuming any other blocks, no fixed X1/X2 pair in the supplied catalogue admits a full X0 or X3 family, even after replacing up to two of the eighteen old orbit representatives while retaining completed X1 and X2. In particular, completing a third family while retaining the form of these pairs requires broader redesign; this is not an exclusion of different pairs or a full design.

## Inputs and exact orbit gluing

The frozen literal input has the normalized 413-block core representatives, eight free anchors, the 27 permutations of the coordinate group, and 181 distinct two-family base pairs. The first 180 pairs are the literal eighteen-mask witnesses from the R42 destroy/repair run (its recorded output rows starting 's '), and the last is the previously archived three-family witness's original X1/X2 pair. Neither the generation of that catalogue nor the discovery order is part of the exact theorem. The verifier independently checks that the permutations regenerate the three coordinate charts, form a group, preserve both shores, give the supplied complete anchor list, and that the 181 paired bases give the stated covers without any repeated six-set and are compatible with the pinned core. In particular each canonical anchor has trivial stabilizer, so every candidate orbit has exactly one block with that anchor. Its four exterior points specify the orbit and the nine exterior four-sets of a complete family must partition the 36 exterior points.

A candidate lists all its 84 six-subsets. Two candidate orbits overlap in a six-subset if and only if one listed six-set in either representative is in the same group orbit as one listed on the other representative. To implement this without a precomputed group-equivalence file, assign each six-set its colex index, the sum of the binomial coefficients on its six increasing point labels. When the next six-set's assigned class is blank, transport it through all 27 permutations and mark every visited index by the same fresh class. The correspondence is exact: distinct group orbits are disjoint and every element of the group appears. This is an integer device for checking finite set intersections. Self-compatibility also explicitly checks all nonidentity images of each nine-block; that check is needed even when representative six-set labels are distinct.

For each additional anchor X0 or X3, enumerate all 58,905 exterior four-sets, with no condition on whether a particular exterior point is on Y or the regular orbit. Retain candidates disjoint in six-orbit labels from the literal pair, and optionally from the 413-block core. The remaining exact-cover search chooses an uncovered exterior point of minimum current multiplicity, and tries each candidate containing it. After selecting a candidate, keep only those with disjoint exterior four-set and no repeated six-set (checked directly against all translated blocks). This recursively covers all legal choices. A fixed candidate catalogue of size zero or whose exterior points omit even one point fails immediately. The code's 250,000 node guard is never triggered; all reported negative instances are exact.

| Condition (181 pair sources) | Anchor | Total candidate occurrences | All 36 points initially reachable | DFS nodes | Complete |
|---|---:|---:|---:|---:|---:|
| Keep 413 core | X0 | 7,167 | 54 | 124 | 0 |
| Keep 413 core | X3 | 1,847 | 0 | 0 | 0 |
| Release entire core | X0 | 11,465 | 127 | 454 | 0 |
| Release entire core | X3 | 2,443 | 0 | 0 | 0 |

For the no-core run, X0 candidate counts range from 31 to 132, X3 from 2 to 47. The result already holds with both Y ordinary families, both stabilized families, and all core/double-duty lifts absent. Therefore the same fixed X1/X2 choices cannot gain a third merely by removing those other constraints.

## Replace two representatives

If one lift in X1 or X2 is released, the eight retained lifts of that anchor leave just four exterior points, forcing the same lift in any complete filling. This also applies if one is released on each anchor. The only genuine change of at most two lifts therefore releases two in the same anchor, leaving exactly eight exterior points. Fix the smallest point in one new part; there are 35 different unordered partitions into fours, including the original split. Enumerate these alternatives for each of the 36 possible pairs in each of the two families. Keep only self-compatible replacements mutually compatible with the 16 retained orbits. We do this with no core, stabilized lifts or Y family fixed. The bound from the parameter is still the same two releases.

A candidate X0 or X3 has a precise conflict mask in the old eighteen choices from the six-orbit labels. In any tested change its conflict mask must be contained in the two released slots. It is then also tested against the two added blocks. The search is exactly the same 36-point covering search. The enumeration finds 44 legal source/repartition rows at 37 pair sources; rows from different sources need not be distinct final pair designs. Both missing anchors are tested (88 tests). Of those, 31 X0 and zero X3 have every exterior point available initially; the exact searches use 104 nodes for X0 and zero for X3. None give a third complete family. This is stricter than a negative result from one fixed four-family design, but only for changing up to two lifts in these exact starting pairs.

## Replay

    g++ -O3 -std=c++17 scan.cpp -o /tmp/r44scan
    g++ -O3 -std=c++17 trade.cpp -o /tmp/r44trade
    /tmp/r44scan 1 4 < input.txt > /tmp/core.log
    /tmp/r44scan 0 4 < input.txt > /tmp/nocore.log
    /tmp/r44trade 0 4 < input.txt > /tmp/trade.log
    python3 validate.py /tmp/core.log /tmp/nocore.log /tmp/trade.log

The first argument selects whether the 413-core is frozen. The second argument is an upper bound of 4 on opposite-shore occupation, i.e. no restriction on the four exterior points. The validation log records transcript checksums. The Lean file checks only the generic shared-six intersection criterion and the scalar count of four/four partitions, not the large exact computation or the original existence question.

The repository stores the literal input in deterministic gzip/base64 form. Before replay, run `base64 -d input-gzip-base64.txt | gzip -d > input.txt`. The decoded file SHA-256 is `33a6c3d3067fac443e51fa47e692652f564f90ca050fbac37062a634cc5be7d3`.
