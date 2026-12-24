# Radius-six disk packing: a forbidden central disk and distinct outer slots

For 28 points in the closed radius-5 disk, separated by at least 2, we prove:

1. No center lies within **distance 1/4 of the container center, including equality**. This part makes no symmetry assumption and covers every possible saturated-center count.
2. If there are 15 saturated outer centers (original radius at least 4.2, moved outward to 5), all inner centers with radius at least **1.685** lie in distinct gaps between successive outer directions. There are at least **nine** such inner centers, so at least nine of the 15 outer gaps each contain a distinct one. This is a necessary restriction, not a proof that the m=15 case is impossible.

These are scoped computer-assisted research results, not full A023393 or official H2 answers. Restore the authenticated v1 lower-angle table T.txt (SHA-256 af84c6ba29ee7f429630c2d1fc55f0c512e908552138455e85a03b403d4b4808) and its exact audit. For the first result restore v3's Intervals.py and hull.py; they establish the high-radius cells for m=8..13. Relevant previous proof: monge/PROOF.md and n28/PROFILES.md for reverse and cycle bounds, Fodor radius theorem, and v3 PROOF-V3.md for the weighted-Oler cascade and the gap-budget dual.

## 1. No center of radius at most 1/4

If the smallest radius r_0 is at most 0.25, then each other radius is at least 2-r_0 ≥1.75 by the triangle inequality. This holds before and after saturation; the low center is never moved. Use cells c_i=min(99,floor(20 r_i)): L_0=0, H_0=6 covers the closed radius bound, L_i≥35 for all other centers, and there may be m saturated cells at 99 for any m from 0 through 15. Their upper limit follows by the angle budget since 16 saturated angles exceed 2pi. Apply the existing radial forward/order and reverse-diagonal pruning, clipped weight propagation and the safe positive-coefficient single-cycle strengthening. Keep the global root lower cells certified in v3 where they are applicable (m=8..13). For each k=28-m use the same 13-point shifted Fodor checks/inequalities as v3, now with the axis-independent low-radius bounds. The optional in-node triangle tightening adds L_1≥40-H_0 and L_0≥40-H_1 (Q=20 integer units); this is a conservative lower bound whenever the cited upper endpoints majorize the actual radii.

Retain the v3 gap-budget dual. Two traversals split opposite ties of the widest remaining radial cell, differing in which half-open cell constraints are visited where; both have the gap dual enabled. Any node budget or surviving unit cell returns failure. Neither traversal needs angular enumeration. For m=0..15 the first radial-node counts are
  27,27,27,27,27,27,33,131,559,5979,71247,113033,35511,6499,1541,369
(total 235,064).
The second counts are
  17,17,17,19,19,19,21,83,907,10355,98785,170569,48611,8343,2609,1355
(total 341,746).
Neither had a cap or a survivor. A coarser variant without the gap dual leaves symbolic cells in one of these strata and is not used as the alternate certificate.

## 2. At least nine distinct marked gaps when m=15

Let d=2 asin(1/5). After saturation every gap from one outer point to the next is ≥d, so no one gap is longer than 2pi-14d; in ticks of pi/10^6 the conservative integer upper bound is 205368 from the audited lower d_tick=128188. The established budget for m=15 gives radius at most rho(.602032)<3.523 for the 13 other points, using the increasing inverse weight formula.

For inner radii x≤y located in the same outer gap in either order, there are three ordered angular increments: from the first outer endpoint to one inner point, between the two inner points, and from the other inner point to the final outer endpoint. Their sum is the whole outer gap, which must be at least
  theta(x,5) + theta(x,y) + theta(y,5).
For x,y in [1.685,3.523], a grid with rational endpoints of spacing 2/1000 covers the ordered radius triangle. On each box evaluate the conservative lower bound for theta(x,y) using the upper endpoint of the larger radius and both endpoints for the smaller radius truncated to that larger endpoint, as in v1/v3. The two outer angles are lower bounded using each box's lower endpoint: theta(r,5) is nondecreasing here (zero for r≤3, then the law of cosines is monotone up through 3.523). Both uses of the ordinary cosine bound are checked exactly by alternating rational Taylor and BigInt after guessing integer ticks. The minimum certified sum is 206047 ticks, exceeding 205368. No such pair can share a gap; if an inner lies on an outer ray it can be assigned to either incident gap, because the zero increment is covered by the same bound.

There cannot be five centers with radii all below 1.685. For radii at most this bound the minimum required pair angle occurs at (1.685,1.685), since the clipped law of cosines is nonincreasing in each radius in this range, and a point at the origin would itself exclude any other such point. The five directed cyclic gaps would sum to more than 2pi; the code directly asserts 5 theta_lower(1685,1685)>2·10^6. Thus at least 9 of 13 inner centers are marked. No conclusion about how many empty gaps or the exact remaining radial distribution beyond these facts is being made.

## Repeat verification

Run `bash verify-v5.sh` in a directory containing the designated dependencies from v1 and v3. Node.js with BigInt and ordinary Python 3 with assertions are needed. The script audits the v3 hull cells again. This does not claim Lean formalization of the geometry or official submission.
