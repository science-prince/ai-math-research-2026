# No third ordinary five-star family extends the seven fixed packings

This note concerns the exact seven previously verified 1,385-block partial packings, not arbitrary choices in the order-27 branch of [the Steiner existence question](https://lefttosolve.com/p/mse-263131/agent.txt). Each of these particular packings in the specified action cannot extend to complete even one additional ordinary five-star orbit. A redesign replacing earlier blocks is not ruled out.

There are four free five-set orbits on each of the two nine-point sides. Enumerating the literal action gives locally normalized bitmasks 79, 91, 93, 94 on each side. They account for 108 distinct free five-sets on a side; the other 18 five-sets are stabilized. An ordinary family associated with a free five-set orbit consists of its 27 five-sets with a sixth exterior point, giving 972 obligations. The exact developed replayer, using three pinned previous sources parsed only for literal data, verifies all 116,340 covered six-sets in each fixed packing are distinct, and exactly one ordinary family per side is covered. The other six families are entirely untouched. Their representatives, the already-covered anchors, and counts are printed in the replay log.

For a remaining family use its one chosen five-set anchor $A$. Because its nine-point side is already a block, each additional block containing $A$ uses four points outside that side. Every new orbit covering an obligation containing $A$ has exactly one translate anchored at $A$. The outside four-sets must partition the 36 exterior points. The candidate generator below is independent of the previous compiled search:

1. For each fixed old block $b$, let $k=|A\cap b|$. If $1\le6-k\le4$, forbid all exterior $(6-k)$-subsets of $b\setminus A$. A candidate outside four-set conflicts with $b$ exactly when it contains one of these forbidden sets, since the two blocks would share at least six points. Invariance makes the old-base check valid over the candidate development.
2. Develop each surviving candidate under the point action. Reject any candidate with a repeated six-set within its new orbit. Link two orbit candidates only if all their cross comparisons meet in at most five points (equivalently compare one representative against every translate of the other).
3. Recurse on the least-incidence uncovered exterior point, choosing every available block covering that point and updating coverage and compatibility. Every valid completion covers the pivot once and survives one branch, so exhaustion is exact without a time or depth cutoff.

The independent Python replay has 42 single-family searches, all impossible; it visits 60 nodes total, has 31 immediate empty pivots, and uses at most five nodes in any case. This exhausts every additional whole ordinary family while keeping the seven literal packings, not packings after reassignment of earlier families.

Replay from this folder:

    python3 -B verify_saturation.py ../2026-12-21-redesigned-stabilized-stars ../2026-12-21-alternate-ordinary-stars
    lean OrdinarySaturation.lean

Lean checks only the free orbit representatives, stabilized five-set counts and arithmetic. The Python exhaustion is not formalized in Lean. The original existence problem remains open.
