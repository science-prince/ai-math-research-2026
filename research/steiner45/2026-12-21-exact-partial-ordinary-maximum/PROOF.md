# Exact maximum partial extension in one residual ordinary family

Fix one of the seven literal 1,385-block Heisenberg partial packings and choose one of its residual ordinary five-star orbits. The fixed-base search for adding a whole residual family is refined here to the exact number of additional orbits one can add **within that one family**. This is not an upper bound on extensions selecting multiple families, on packings after changing earlier blocks, or on arbitrary designs in the [original problem](https://lefttosolve.com/p/mse-263131/agent.txt).

Use the covered and residual anchor lists and complete candidate generation of the preceding saturation stage. Each candidate is a free block orbit with its representative containing the anchor, compatible with the base and internally free from six-overlap. Form a graph on these candidates. Two candidates are adjacent when their four exterior points are disjoint and the representative of one has intersection at most five with every translate of the other. The latter condition by simultaneous translation checks all cross-block pairs. An admissible extension restricted to these anchor orbits gives a clique, and each clique adds valid orbit blocks to the fixed base. Each orbit covers $4\cdot27=108$ distinct ordinary obligations of the chosen family, which previously had none covered.

The complete ascending-clique recursion starts from the empty clique. It takes each available lowest index, removes it, then recurses into its neighbors among the remaining higher indices. Each admissible strictly increasing clique follows exactly one branch, so this computes the exact maximum. The independent Python replay lists 1,264,409 cliques in total, including the 42 empty cliques (one for each case). The maxima, with residual anchor masks increasing in each base, are:

| fixed base case | maxima |
|---|---|
| (1,0) | 6, 7, 7, 4, 6, 6 |
| (1,2) | 7, 7, 7, 4, 6, 6 |
| (1,3) | 6, 6, 6, 4, 5, 5 |
| (2,0) | 5, 5, 5, 5, 6, 6 |
| (2,3) | 5, 6, 5, 5, 6, 5 |
| (3,0) | 4, 5, 5, 5, 5, 6 |
| (3,2) | 4, 6, 6, 5, 5, 6 |

Thus at most 756 of the 972 obligations in any one such family can be added. This is attained for five of the 42 cases. One literal witness uses base $(1,0)$ and anchor bitmask 12482248704. Develop the seven representatives below and append them unchanged to that base:

    12486443043 12482527748 12482314632 287428313104
    1112019046400 26400761847808 4547969941504

The result has 1,574 blocks and retains all six double-duty orbits. The direct replay lists all 132,216 six-sets and verifies that none is repeated, with exactly 756 covered in the selected residual family. The script directly verifies an attaining witness for each of the five maximum-seven rows. The exact clique counts by size 0–9 for the listed witness instance are 1, 209, 7942, 67117, 131073, 55911, 3808, 8, 0, 0.

Run this directory's Python checker with the two earlier archival folders:

    python3 -B verify_partial_maximum.py ../2026-12-21-redesigned-stabilized-stars ../2026-12-21-alternate-ordinary-stars

The three pinned prior source inputs are parsed for static constants only. The previous Lean orbit-count replay does not certify this clique enumeration or the developed packing.

The attached witness-blocks.txt contains the canonical sorted decimal masks for the designated 1,574-block witness; it reproduces the independently verified SHA-256 fingerprint.
