# Restoring the stabilized X-stars requires at least three ordinary-orbit changes locally

This is a restricted redesign obstruction for the pinned Heisenberg case (1,0) of the open Steiner S(6,9,45) problem, not nonexistence of the design or even of the order-27 branch. Reconstruct the fixed **818-block** base: 413 short-orbit blocks, 162 original Y-stabilized lifts, and 243 lifts of the full ordinary Y2 family. The two nine-point shores are in this base. The 18 ordinary X representatives (nine X1 and nine X2) from the original 1304-block triple are proposed parts of a construction, **not** held fixed here. No (4,4) trace orbits are required. A packing retaining the 818 blocks, completing the same X1 and X2 families, and covering both stabilized X-star families cannot retain 16 or more of these 18 original orbit representatives.

## Minimum changed set before ordinary completion

Every block covering a six-set comprising five X points and one exterior point meets X in exactly those five (any distinct block sharing six with the already present X is forbidden). For either canonical stabilized X anchor, the order-three stabilizer H acts with twelve three-cycles outside X. Each admissible four-point exterior trace uses four distinct H-cycles: if it used two points in a cycle, the translate would share one such point and all five anchor points. The block has a free P orbit and offers exactly the four associated cycle obligations. Covering all stabilized X six-sets is exactly choosing six jointly compatible new orbits, three from each anchor, to partition its twelve cycles into fours. The count and uniqueness concern only those obligations; literal compatibility ensures no other six-set is repeated.

The search enumerates all four-sets off X through each canonical stabilized anchor, requiring compatibility with the invariant 818-block base and its own translates under the 27 group elements. Distinct H-translates through that anchor represent the same orbit, so the minimum mask is retained. This yields 9,664 and 9,650 candidate orbits. For each candidate, the set of old ordinary lifts it would displace is exactly the mask of old representatives intersecting some candidate translate in at least six points. Test the compatibility between the whole orbits by comparing a representative with every translate of the other. A feasible six-choice packing displaces the union of its six masks.

For each budget 0, 1 and 2 the search enumerates every compatible joint cycle cover under that union budget: select a missing cycle with the smallest still possible candidate domain, and branch over every candidate covering it. The tested domains are updated only by required cycle disjointness, compatibility and the union budget. Distinct six-choice packings may yield the same mask; the log records just the first six-orbit witness for each mask, but the search continues into all other admissible branches. The recorded stopping thresholds are 200,000 visits and 40 distinct masks per budget, neither reached. The exact totals are:

| union budget | candidates initially meeting individual budget | visited nodes | distinct displacement masks |
|---:|---:|---:|---:|
| 0 | 165 | 45 | 0 |
| 1 | 1,393 | 813 | 0 |
| 2 | 4,992 | 9,223 | 11 |

## None of the two-orbit changes can be repaired

Fix one of these eleven masks and retain the 16 ordinary X lifts not in it. A canonical ordinary X5 anchor has trivial stabilizer; the exterior four-sets through it must partition all 36 points independently of the other anchor. In five cases the mask hits the two anchors separately. Each then lacks exactly one four-set, so the partition forces back both removed blocks, in conflict with the chosen stabilized cover. In the other six cases both removed lifts belong to one anchor. Exactly eight exterior points remain uncovered. Partition them into two four-sets, requiring the first to contain the lowest point: there are 35 partitions, including the original. The supplied Python enumerator tests every alternative against the fixed base, the retained ordinary orbits and all relevant P-translates of the new blocks. No alternative is compatible in **any** of the six cases, even before testing it against the new stabilized orbits. The original repeats the two displaced choices and cannot accompany the stabilized cover.

The exact criterion is therefore at least three changed original X-ordinary orbits. It neither proves a three-change reconstruction exists nor excludes one. It does not use the 1304 packing as fixed base and does not imply that other original triples need at least three changes.

## Replay

Run from this directory:

    g++ -O3 -std=c++17 cycle_trade.cpp -o cycle_trade
    python3 gen_cycles.py | ./cycle_trade 2 200000 | diff - cycle-trades.log
    python3 few_repairs.py | diff - few-repairs.log

The Python replay acts on literal block masks and finite group permutations. The separate verify.py and witness.json reconstruct and audit both the original 1304-block triple and the 1439-block five-lift extension, which are the sources for the pinned base and ordinary choices. This computation is not a full Lean proof of the release criterion or official theorem.
