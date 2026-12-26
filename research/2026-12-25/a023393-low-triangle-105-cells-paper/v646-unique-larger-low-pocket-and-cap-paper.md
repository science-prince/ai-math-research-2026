# Unique larger-low high pocket and second-low radius cap

Continuation of V640 and V644 (same paper line). Under the same seven-ray projection caps b<=1.960, four middles <=3.195, highest <=3.796, any feasible configuration has **a<1.420, b<1.850, and the highest ray can occupy only the medium gap across larger low b**. The result excludes three of four cyclic medium gaps; it does not exclude the last pocket, or close an original/official problem.

By V640 one has a<1.420. V644 gives exactly two middles in each low-to-low arc, no ties at their endpoints, uniform medium mutual phase gap t>=.6365, and excludes the medium gap across smaller low a. It also refined the two a-adjacent middle radii to >2.690, thereby giving required highest-to-a-adjacent-middle clearance u_A>=.526 under greatest cap 3.796.

## Upper bound on b

The medium gap across larger low b has length at least 2B where B is its lower contact margin to any middle in the V644 rectangle containing a,b. The other three cyclic medium gaps each have length at least t. For b>=1.850 both V644 rows covering b>=1.850 give B>=.617, so total circumference would have to be >=2(.617)+3(.6365)=3.1435>pi (using pi<3.142). This proves b<1.850.

## Ruling out the two interior pockets

For either interior medium gap (both endpoints belonging to one low-to-low arc), the other three gaps consist of the other interior gap, one gap across a, one across b. The first two of these have lengths >=t and the last has length >=2B; hence the interior gap length is <=pi-2t-2B. Its neighbors are one a-adjacent middle and one b-adjacent middle. The highest ray needs clearance at least u_A+u_B to fit in that gap.

If b>=1.550, use B>=.515 from V644. Every middle radius exceeds 2. Against any b-adjacent middle, the greatest radius cap K=3.796 and the endpoint maximum over [2,3.195] give Q<cos(.320), checked by the exact degree-six Taylor lower bound. Thus u_B>=.320 and the required .526+.320=.846 exceeds the interior upper bound 3.142-2(.6365)-2(.515)=.839.

If b<=1.550, low-pair acute feasibility forces a^2+b^2>=4 and hence a>1.263, since 1.263^2+1.550^2=3.997669<4. It follows that the smaller-low-to-medium margin is at least A_star=.256: its Q is at most Q(1.263,3.195), by raising the greater radius and the decreasing-in-small-radius elementary condition on this interval. The lower Taylor cosine at .256 exceeds that cap. The V644 small-b row also gives C>=1.475, B>=.428. Each b-adjacent middle is within directed distance pi-C-A_star-t<.775 of b, so its radius exceeds 2.740: if it were <=2.740, raise it to 2.740 and maximize Q over b in [1.414,1.550]. Both endpoint caps are below the certified lower cosine at .775. The greatest-to-these-b-adjacent cap over medium radii [2.740,3.195] now gives u_B>=.532 by exact comparisons at both endpoints. Hence the required .526+.532=1.058 exceeds the interior upper bound 3.142-2(.6365)-2(.428)=1.013.

Thus the two interior pockets are excluded uniformly, with respective conservative slacks .007 and .045 in the two b ranges. Together with V644 across-a exclusion, precisely the across-b gap is the sole remaining possible pocket. The arithmetic controls V647 are exact rational computations (no numerical trig); no assertion is made that a configuration exists in the remaining pocket.

## Relation to actual chart cases

In the canonical A023393 chart rotated so highest phase is 0, the high-label list is the highest label followed by four chronological medium rays. Gap 0 (after highest and before first middle) and gap 4 (after last middle to the seam) are the two halves of the cyclic medium gap containing the highest ray. Since the larger low b must be in that same medium gap and the smaller a is between two middles, its gap pair must satisfy g(a) in {1,2,3}, g(b) in {0,4}. Intersecting with the existing 12-entry lowAtlas [(0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,4),(3,0),(3,1),(3,4),(4,1),(4,2)] leaves exactly indices 2,4,5,6,7,9 (zero-based). This is potential pruning after the physical frame and formal adapter are verified; no lookup count, running-time improvement, or checker result has yet been measured for that modified atlas.
