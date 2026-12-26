# A023393 radius six: stronger finite slot restrictions for 15 outer centers

Scope: a hypothetical packing of 28 unit disks in a radius-6 container, under the sole additional assumption that precisely 15 centers are saturated (original center radius at least 4.2). Move these to center radius 5, as in v1. Other centers have radius below 3.523 by the audited weight inversion. There is no rotation or reflection assumption.

For instance, **if the largest inner radius is at most 3.25 and at least seven inner radii are at least 3.15, then at most eight inner radii are at least 2.10**. Independently no such packing at largest inner radius 3.25 can contain six distinct designated inner centers in [3.15,3.25], three other centers in [3.00,3.15], and one further center in [1.85,3.00]. These do not settle all m=15 arrangements, the radius-six case, or official R1.H2.

## 1. Geometric rules

In the outer angular order take one “slot” to be the closed gap from one consecutive outer ray to the next. One can assign a point on an outer ray to either adjacent slot. Bounds remain valid with that choice. All outer gaps have length in angle ticks at least d=128188, and the sum is 2·10^6. Thus any collection of b distinct gap closures has total angular length at most 2·10^6−(15−b)d; sharing just an endpoint does not share length. By v5 any inner centers of radius ≥1.685 use distinct slots. There are at least nine such centers.

Take thresholds (R,h,t) with 1.685≤t≤h≤R≤3.523. Suppose every inner radius is at most R. Call r≥h high and t≤r<h middle. Write A for a lower angle high-to-outer, B for high-to-high, J for high-to-middle, and M for middle-to-middle, all in exact lower ticks. The v5 exact cosine test and endpoint minima in the bigger-radius ordering give the certified lower bounds with A=theta_lower(h,5), B=theta_lower(R,R), J=min(theta_lower(t,R),theta_lower(h,R)) and M=min(theta_lower(t,h),theta_lower(h,h)), on the stated audit range. For B the minimum is at equal radii R: for the angular upper cosine argument x≤y, the derivative with respect to x is nonnegative for high r here since h²≥R²−4; monotonicity in y also holds. For J and M the two endpoints are kept. The lower angles require no floating accuracy beyond the explicit rational verification.

For the tested triples the exact integer audit verifies these six strict comparisons, writing C=2·10^6:

  2A+2B > C−12d,
  4A+2B > C−11d,
  2A+2J > C−12d,
  2A+2J+M > C−10d,
  4A+B+2J > C−9d,
  2A+4J+B > C−7d.

Interpretations, in order:
1. Three consecutive high slots: the segment from the outer before the first high to the outer after the third spans three slots. Its path from outer through the three highs requires at least 2A+2B.
2. Two disjoint adjacent high pairs: the two segments span four distinct slots total. They require at least 4A+2B (overlap of high slots was handled by item 1).
3. One middle in a gap of slot distance two between successive highs: the segment spans three slots and requires at least 2A+2J.
4. Two middles inside a high-to-high gap of slot distance at most four: the segment spans at most five slots, requiring 2A+2J+M.
5. A middle in a distance-three high gap disjoint in slots from a short adjacent high-high pair: the two segments span six distinct slots and require 4A+B+2J.
6. Two middles in distance-three gaps flanking the two different ends of the short high-high adjacency: the joined segment spans eight slots and requires 2A+4J+B.

All arguments may omit any intervening point not under discussion: direct directed angular increments between selected physical points still lower bound the actual span.

There is at most one adjacent pair of high slots. Thus nine high slots would require more than 15 slots. Eight highs require exactly one adjacency (distance one between slots) and seven distance-two gaps and leave no middle positions by item 3. For seven highs, no adjacency means six distance-two gaps and one distance-three gap; two middles cannot both use that one gap by item 4. With exactly one adjacency the other six gaps have total length 14 and are each at least two. The only possibilities are one gap of four and five of two, or two gaps of three and four of two. The gap of four cannot hold both middles, by item 4. In the two-gap case, if either distance-three middle segment is disjoint in slots from the short adjacency, use item 5. If both meet it, they must directly flank it at the two respective ends; use item 6. Thus seven highs allow at most one additional middle, and eight highs none. The accepted triples are exactly those printed by patterns.js; in particular (3.25, 3.15, 2.10).

## 2. Exact independent enumeration of selected marker patterns

A second certificate directly fixes the 15 outer labels in cyclic order and inserts the selected markers into their distinct slots. Types are independent real radial intervals, not positions fixed to a lattice. The pair lower angle for any two intervals is the minimum of the four radial-corner lower angles: squared separation at a fixed angular gap is separately convex in each radius. All positive comparisons use the exact cosine polynomial from v5. One of the highest selected markers is placed in slot zero by relabeling the outer circle. Markers of each identical interval may then be named in increasing slot order; every actual assignment of that type is covered. The closed angle graph has two bounds per pair as in v4. An extension is destroyed only by an exact positive cycle. Incremental closure and independently rerunning full Floyd from the augmented matrix give matching complete traversals.

For six high [3.15,3.25], three middle [3.00,3.15], one lower [1.85,3.00], both methods close through 3,829 graph states, 14,279 candidate insertions and 10,451 positive-cycle rejections. For seven high [3.15,3.25] and two middle [2.10,3.15], both close through 1,168 graph states, 3,451 candidate insertions and 2,284 rejections. No capped searches or survivors are called a proof.

## 3. Radial-search strengthening

For any selected set of distinct-slot marked centers, consider successive marked centers i,j. Let q be the number of outer rays strictly between them, a_i the lower angle to the outer ring and M_ij a lower pair angle. Every other selected marker h spends at least tau_h=max(0,2a_h−d) slack in its own distinct slot. All those other slots lie outside this arc's enclosing (q+1) outer slots. The arc from the outer before i to the outer after j therefore requires
  M_ij+a_i+a_j ≤ (q+1)d + (C−15d) − sum_(h not in {i,j}) tau_h.
In addition q≥1 for distinct slots. These give an independent exact lower integer q_min for radial tests. The ordinary directed marker gap costs at least max(M_ij,a_i+a_j+(q−1)d); one may subtract lambda q, minimize over q_min≤q≤15, then add lambda·15 to the cycle cost. The degree-two bound by the two cheapest incident adjusted values at each vertex still applies. This criterion rejects additional radial cells but by itself does not exhaust all remaining radial cases.

## Replay

Run `bash verify-v7.sh` with Node.js and BigInt. Geometric inputs are v1/v4/v5, with the same exact proof distinction: neither these computer-assisted slot exclusions nor the analytic inequalities are official Lean submissions.
