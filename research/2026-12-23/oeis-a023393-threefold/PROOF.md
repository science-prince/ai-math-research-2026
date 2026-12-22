# Exact threefold-symmetric unit-disk packing near radius six

**Theorem.** For every circular container radius R in [5.91, 6.10], the maximum number of unit disks in a packing invariant under a rotation of order 3 is **27**. The rotation center need not be the container center. If a disk centered at the rotation center is required, the maximum is **25** on the same interval. Moreover, a threefold-symmetric packing with no disk at the rotation center cannot have 30 disks even at R=6.20.

In particular, no 28-disk packing at R=6 has order-3 rotation. Together with the earlier order-4, order-7 and order-9 obstructions in [science-prince #297](https://github.com/science-prince/ai-math-research-2026/pull/297), any hypothetical 28-disk packing at R=6 has either no nontrivial rotation or only a half-turn. No assertion about reflections is implied. The unrestricted upper bound 27 and the registered seven-radius H2 remain open here. There is no official acceptance or priority claim.

## 1. Reduction to a sector, including an offset axis

Unit disks are specified by their centers. The container bounds their center radii by R-1 and distinct centers are at least 2 apart. Let O be the container center and A the center of the order-3 rotation. An off-axis center yields one orbit A+v, A+Tv, A+T²v, where T is rotation through 2π/3. Since v+Tv+T²v=0, the mean of the three squared distances from O is |A−O|²+|v|². Thus each orbit representative has radius |v|≤R−1 from A, whether or not A=O. Translation taking A to O preserves separation and puts all members within the same radius bound. The one possible fixed center A then becomes 0. Allowing an offset axis does not enlarge the maxima.

Each nonzero orbit has three centers at mutual distance sqrt(3)r, so r≥2/sqrt(3). If the fixed disk is present, r≥2 as well. Any two orbits have a pair of members whose angle is at most π/3, by choosing the nearest phases modulo Γ=2π/3. If both orbit radii are below 2, write 0<x≤y<2. That pair's squared distance is at most x²+y²−xy≤y²<4, impossible. Thus at most one orbit can have radius below 2, even without a fixed center.

We exclude nine orbits with a fixed center and radii ≤5.10, and ten orbits without a fixed center and radii ≤5.20. Any larger number of orbits would leave a forbidden smaller configuration after deleting whole orbits. Total counts are 1 modulo 3 with a fixed disk and 0 modulo 3 without one. The respective upper bounds are therefore 25 and 27.

## 2. The angular budget for a sorted radius sublist

For positive radii x,y with x+y>2, set θ(x,y)=0 if |x−y|≥2, and otherwise θ(x,y)=acos((x²+y²−4)/(2xy)). If two centers are separated by at least 2, their smaller angle at the origin is at least θ(x,y). All orbit radii and interval endpoints below exceed 1. Sort the orbit radii r_0≤...≤r_(n−1), independently of their phases. For every contiguous sublist a,...,b of these ordered radii,
    sum_{i=a}^{b} θ(r_i,r_(a+b−i)) ≤ Γ.                         (1)

First remove both endpoints whenever the spread is at least 2. Their two anti-diagonal contributions are zero and the sum is unchanged. The empty list has sum zero. A single point has θ(r,r)=2 asin(1/r)≤2π/3 since r≥2/sqrt(3), even in the no-center case. Otherwise all the remaining phases are distinct: same phase at radii whose difference is below 2 violates separation. Order these phases cyclically modulo Γ. For a directed gap g to the next phase, suitable members of the orbits make the full-plane angle g, with 0<g<Γ<π; this includes the wrap by rotating a representative. Each gap is therefore at least θ. The cyclic successor permutation has cost sum θ(r_i,r_successor(i))≤Γ.

On the open rectangle spanned by the surviving radii put D²=4x²y²−(x²+y²−4)², so D>0. Direct differentiation gives θ_x=−(x²−y²+4)/(xD) and θ_xy=32xy/D³>0, using D²+(x²−y²+4)²=16x². Integrating this mixed derivative proves
    θ(x,y)+θ(x',y') ≥ θ(x,y')+θ(x',y)
when x≤x' and y≤y' in the list's range. Equality of endpoints follows by continuity. Exchanging increasing pairs of assigned columns never raises the cost. Sorting those columns into reverse order transforms the successor permutation into the anti-diagonal, proving (1). Exchanged permutations need not be actual cyclic orders. We never apply the mixed derivative over the clipped region: the endpoint pairs were removed first, then the angular order was formed on the surviving subset. The general reverse-angle method is credited to the previous A023393 radius-six archive.

## 3. Closed radius cells and exact lower endpoint bounds

Use denominator q=20 and encode r by the integer cell min(Hmax−1, floor(qr)), with Hmax=102 or 104. This is nondecreasing in r and covers the exact largest endpoint. If the cell lies in [L_i,H_i), then L_i/q≤r_i≤H_i/q. Boxes always have nondecreasing H_i. The fixed-center case starts with L_i=40. The no-center case starts with L_0=23 and all later L_i=40, since 23/20<2/sqrt(3) and at most one radius can be below 2. All initial H_i equal Hmax.

For i<j, θ(r_i,r_j)≥θ(r_i,H_j/q) because θ(x,y) decreases for y≥x in its unclipped domain (θ_y=−(y²−x²+4)/(yD)), and continues as zero when y−x≥2. For fixed Y≥x the cosine formula is (x+(Y²−4)/x)/(2Y). For Y≥2 it is convex in x>0 and maximized on an interval at an endpoint. For Y<2 it is increasing and the same conclusion holds. Clipping the cosine above by 1 preserves the endpoint comparison. Since H_i≤H_j and x∈[L_i/q,H_i/q], we take the lesser of the angles at (L_i,H_j) and (H_i,H_j), scaled radii understood. For i=j, θ(r_i,r_i) decreases with r_i and the bound uses (H_i,H_i).

The integer routine uses S=100,000 and B=209,440. Machin's identity gives π<3.1416 and hence ΓS<B; the rational alternating arctangent check is included. For explicit endpoint radii u/q,v/q, zero is always a valid lower bound. For positive t≤209,441 and z=t/S, the alternating cosine expansion gives cos z≥1−z²/2+z⁴/24−z⁶/720, since the omitted tail starts positive with decreasing magnitude at z≤2.09441. The exact integer cross-multiplication in angleOK requires that polynomial to be at least (u²+v²−4q²)/(2uv). Since z<π, cos is decreasing there, so t≤Sθ. The clipped case gives zero without evaluating the polynomial. Lean proves that bisection only returns numbers satisfying angleOK; maximality of an output is unnecessary. The sum of the lower endpoint bounds in (1) cannot exceed B.

## 4. Fully checked integer cover

Each leaf identifies a sublist whose sum of exact integer lower bounds is strictly above B, or has inconsistent cell bounds. Split at coordinate i and integer m. If x_i<m then every coordinate j≤i also has x_j<m and its upper bound can be replaced by min(H_j,m). If x_i≥m the lower bound at j≥i can be raised to max(L_j,m). The children cover every sorted profile, without losing boundaries. Nondecreasing H is preserved.

Core.lean proves these cover rules for arbitrary sorted profiles, proves the checker sound for the precise necessary angle budgets, executes both full certificates in the kernel, and proves centeredProfileImpossible and noncenterProfileImpossible. The centered cover has 577 nodes and 289 angle leaves, and the no-center cover 859 nodes and 430 angle leaves. Minimum winning angle slack is 47 and 31 respectively, in units of 1/100,000 radians. There are no empty leaves. replay.py parses and checks every Lean tree node and rebuilds the full exclusions via a different widest midpoint search and degree-ten lower cosine bound, with 2,853 and 13,821 nodes. Computations are integer-only. The derivative, cosine comparison and orbit-to-angle bridge are the paper proof above, not claims about what Lean checked.

## 5. Verified witnesses

Read each integer point (X,Y) as the actual center (X,√3Y)/2,000,000. For every pair (x,y) in the representative lists in Core.lean take the orbit
    (2x,2y), (-x−3y,x−y), (-x+3y,−x−y).
Rotation through 2π/3 takes each to the next exactly. Lean verifies the algebra after clearing the factor 2; the independent replay uses rational iterated rotation. Weighted squared distance numerators are (X−U)²+3(Y−V)². Both witnesses have strict center radius below 4.91 and separation strictly greater than 2. The 27-point witness uses nine orbits, and the 25-point witness uses eight plus (0,0).

    witness  max squared radius numerator  min squared distance numerator  pairs
     27          96,377,653,400,176            16,014,389,979,196            351
     25          95,432,046,949,696            16,224,774,333,424            300

The thresholds are 9,820,000² and 4,000,000². The kernel computes all checks and Python independently repeats every pair comparison. The known [Packomania C3 arrangement for 27 disks](https://www.packomania.com/cci/) has reported container radius about 5.90639785; the strict rational witness here only certifies the stated interval and is not asserted to improve it.

## 6. Remaining scope

For 28 centers a rotation's order divides 28 or 27, according to absence or presence of a fixed center. Orders divisible by 3, 4, 7 or 9 give a forbidden subgroup in the cited symmetry results at R=6. This leaves only order 2 among nontrivial rotations. A half-turn packing and a packing without nontrivial rotations remain possible under these results. There is no H2 submission.
