# Sharp four-antipodal-pair prefix rail for second radius ≤ 1.960

Paper result for four pairs, no Lean verification or external novelty claim. Given four antipodal pairs with sorted radii 1≤a≤b≤c≤d and b≤B=49/25, the exact minimum d is

D_* = √(4+√(16−T−16/(T+1))),  T=B²=2401/625.

In particular D_*>66/25=2.640, improving the prior r₃≥2.635 conditional prefix bound and not requiring any prior r₂ bound. Numeric D_*≈2.641120594. The larger packing theorem is not solved or inferred.

## Bounding the two possible cycle types

Use the exact cyclic perimeter necessity from V581. The two low radii (a,b) and two high radii (c,d) appear either alternating or grouped. For fixed lower radius r and h≥r,
q(r,D)−q(r,h)=(D−h)(Dh−r²+4)/(2rDh) ≥0 for D≥h, strict if D>h. Define
F_D(x)=(x+D²−4)²/(4x D²)=q(√x,D)².
It is convex in x>0 since the non-linear term is a nonnegative coefficient times 1/x. At the radii ranges used here all endpoint q are nonnegative (D>2).

For an alternating cycle each low radius occurs on two cross edges. A necessary condition is q(a,D)²+q(b,D)²≥1, since two copies each of arccos(q(a,D)) and arccos(q(b,D)) fit only when the sum of these two angles is at most π/2. Actual edges are stricter if d<D. To bound F_D(x)+F_D(t) for x=a², t=b², observe x+t≥4, so t∈[2,T] and x∈[max(1,4−t),t]. Convexity in x leaves only its interval endpoints. On x=t, convexity in t leaves (2,2) and (T,T). On x=4−t with 2≤t≤3 the sum equals [4+4(D²−4)+4(D²−4)²/(t(4−t))]/(4D²), increasing in t, so the maximum is at (1,3). On x=1 with 3≤t≤T, convexity leaves (1,3) and (1,T). These four endpoint pairs suffice.

For grouped cycles, use the larger rational cutoff D_hi=529/200 and the upper edge caps (1/2,3/4,19/25,7/10), corresponding to the low-low, high-high, a-cross and b-cross edges. For low-low, q(a,b)≤q(a,B)≤q(B,B)=1−2/T<1/2; the middle inequality follows from q(a,B)=[a+(B²−4)/a]/(2B) increasing in a because B²<4. For high-high use F_D_hi on squared lower-radius range [2,D_hi²]; for a-cross use [1,T]; for b-cross use [2,T]. At each range the two F endpoints are below the squares of the stated caps (exact fixed controls V585). A perimeter cannot fit even with these enlarged caps: V581 rational first margin is 2791/10000 and second margin −20484719/100000000. Thus only the alternating case could reach an optimum below D_hi.

## Exact optimum

Write u=D². Multiplication by the positive denominator reduces F_D(1)+F_D(T)=1 to
(T+1)u²−8(T+1)u+T²+T+16=0.
The upper root is D_*² as stated. Substitution at D_lo=66/25 and D_hi=529/200 has exact strict opposite signs −41587614/244140625 and 296447450153/500000000000. Since u>4 throughout, the polynomial is strictly increasing, so D_lo<D_*<D_hi. The other three alternating endpoint sums are strictly less than 1 even at D_hi (all verified exact controls), hence also at D_* by monotonicity in the larger radius. Therefore all permitted low radii have F_D_*(x)+F_D_*(t)≤1. If d<D_*, every actual cross angle is strictly larger than the comparison angle at D_*, so its alternating perimeter strictly exceeds π. Together with the grouped argument this proves d≥D_*. If b<B then the (1,T) endpoint cannot attain equality; convexity on the x=1 edge and strict margins at all other endpoints sharpen this to d>D_*.

For sharpness use (a,b,c,d)=(1,B,D_*,D_*). Let A=arccos(q(1,D_*)) and E=arccos(q(B,D_*)). The endpoint equation gives A+E=π/2. Use chronological labels a,c,b,d and phases 0,A,π/2,π/2+E. The four cross gaps are A,E,E,A and attain their allowed bounds. The low-low direction difference is π/2 with a²+b²=1+T≥4. The high-high direction difference is 2E, whose cosine is 2q(B,D_*)²−1. Exact endpoint controls imply 1/2≤q(B,D_*)≤7/10 (monotonicity brackets it between D_lo and D_hi), so |cos(2E)|≤1/2≤q(D_*,D_*), since D_*>2. Thus both diagonals also satisfy signed separation. This realizes equality for the four-pair problem; it is not an embedding into the 14-ray A023393 packing.

Exact arithmetic sources/outputs: V584 fixed D=2.640 controls and V585 rational D_lo/D_hi brackets, stored adjacent in the research notes.