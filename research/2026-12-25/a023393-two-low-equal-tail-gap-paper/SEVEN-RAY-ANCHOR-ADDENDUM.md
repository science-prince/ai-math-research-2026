# A fixed high anchor: exact asymmetric gap budget and a sharp seven-ray boundary

This is a continuation of the V608 two-low paper. The angular budget theorem is exact for its declared host-constraint model. The geometric cap adapter only gives a necessary relaxation for general radial boxes. The explicit sharp boundary at the end is an iff for its stated special radii. None is a whole A023393 proof, Lean verdict, or novelty claim.

## Arbitrary host minima and one/two low phases

Take k>=2 distinct host phases in given cyclic order on a circle of circumference P. Their k consecutive gaps have respective lower bounds g_i^0>=0. Let two labeled low phases have required geodesic clearance C<=P/2 from one another. For a low assigned to an individual host gap, prescribe left/right margins from its two endpoints, allowing these margins to depend on the low and on the type of the endpoint. Treat just the declared host endpoint and host-gap constraints for now; nonlocal constraints need not be imposed in this relaxation.

If the lows share gap i, take left-to-right order a,b with respective endpoint margin pairs (a_L,a_R) and (b_L,b_R). For fixed length g the two coordinate intervals are [a_L,g-a_R] and [b_L,g-b_R]. Their directed difference y-x fills the whole interval [b_L+a_R-g,g-b_R-a_L]. Thus feasibility is equivalent to the sum of the other minima plus
  max(g_i^0, a_L+a_R, b_L+b_R, a_L+b_R+C, b_L+a_R+C-P)
being <=P. This encodes both nonempty coordinate intervals and intersection of the difference interval with [C,P-C]. Test both low orders.

If the lows occupy distinct gaps i,j, let H_1,H_2 sum the minima of the empty gaps on the two directed low-to-low routes. Put
  D_1^0 = a_R + H_1 + b_L,
  D_2^0 = b_R + H_2 + a_L,
  H = (g_i^0-a_L-a_R)_+ + (g_j^0-b_L-b_R)_+,
  D = (C-D_1^0)_+ + (C-D_2^0)_+.
The exact minimum total length satisfying the relaxation is
  D_1^0 + D_2^0 + max(H,D).
Proof: the total of all initial low sides and empty-gap minima is D_1^0+D_2^0. Extra lengths must pay all two host shortfalls (total H) and all two arc shortfalls (total D). Each low host can split its required repair arbitrarily between one side in each of the two directed routes, so the H units can be distributed between routes in any division. If H<=D, place these increments within the arc shortfalls, then add the remainder to any low side on the respective route; otherwise fill both arc deficits with host allocations and place leftover host increment arbitrarily. The remaining slack up to P can be added to a low side or an empty gap. This keeps both routes >=C and automatically <=P-C, since their sum is P. Conversely a valid assignment must pay both sorts of deficit. There is no dependence on equal g_i^0 or equal left/right margins.

## Seven-ray necessary projection with one distinguished high ray

Consider sorted radii a<=b<=r_2<=r_3<=r_4<=r_5<=r_6, all >=1. Bounds r_2,...,r_5 in [c,E], r_6<=K with E<=K. By the q formula in V608 every moderate pair needs an angle at least
  t = acos(min(1,max(q(c,c),q(c,E),q(E,E)))),
and every moderate/high pair needs an angle at least
  u = acos(min(1,max(q(c,K),q(E,K)))).
If a convenient upper q is negative, the corresponding actual cap is negative and no packing is possible; alternatively clip conservatively to [0,1] for a nonnegative tick bound. Justification: coordinatewise maximum of q on the moderate rectangle is at a corner (convex for fixed radius>=2, increasing for fixed radius<2). For the second cap, first increase the larger radius r_6 to K, which increases q against the fixed moderate radius; then take the max over the moderate interval endpoints. If c>=E-4/E, simplify t=delta(E,E), exactly as in V608. Do not mechanically set u=delta(E,K): q(c,K) can be larger, and replacing the moderate radius by E can then make its high-anchored contact harder, not easier.

For a fixed low radius a, any moderate endpoint requires margin A=delta(a,E), and the high endpoint A'=delta(a,K); low b analogously has B,B'. Each is a lower bound by monotonicity in the greater radius. Low mutual clearance is C=delta(a,b). Over a radial box they can be replaced by any proven conservative lower bounds, e.g. endpoint max q in the lower radius interval and upper bound in the larger sorted radius. With generic phase ties, host rays are distinct whenever t,u>0; if either conservative lower bound is zero, a real coincident host pair is represented by a zero-length gap after tie-breaking the fixed cyclic order, assigning an on-boundary low to any incident gap. No artificial strict separation is needed.

Up to rotation the type order of the five hosts is (high, moderate, moderate, moderate, moderate). Its minima are (u,t,t,t,u), with endpoint margins (A or A', B or B') by host type. The previous formulas cover the 10 same-gap directed assignments and the 20 distinct-gap assignments. Every actual seven-ray packing induces one such assignment. Consequently if all 30 lower budgets exceed pi, the radial box is impossible. Checking all host endpoint constraints is merely necessary here. Nonlocal gaps between two moderate hosts across the high need not be inferred when 2u<t; low-to-nonendpoint contacts need not be inferred when A'+u<A or B'+u<B. Ignoring these constraints leaves a superset and is safe for exclusion. If 2u>=t and also A'+u>=A and B'+u>=B with high margins no larger than the moderate margins, then they follow by summing adjacent arc minima in each direction, so the simplified contact model is itself exact for the given constant pair margins.

For exact finite arithmetic, choose integer lower angle ticks whose full half-turn is T and use all 30 integer formulas. Each tick m is safe if a rigorously certified upper pi^+ gives a lower Taylor cosine polynomial at m pi^+/T still >= the rational q cap; use 0 when q>=1. On [0,pi/2] (and the tiny positive enlargement used for the rational pi bound), 1-x^2/2+x^4/24-x^6/720 is a lower bound for cosine from the alternating tail. Validate the pi enclosure independently. Monotonicity of the **feasible constraint set** makes this safe even for the formulas with positive-parts and subtractions. A strict budget >T proves obstruction; equality is not an obstruction. This is a route for measured pruning, not an assertion of benchmark gains yet.

## Exact sharp seventh-radius corollary at the six-ray equality boundary

Let the two smallest antipodal radii both be sqrt(2), and suppose four further radii are <=sqrt(10). By V608, their minimum possible maximum is E=sqrt(10). In fact all four must equal E and their phases are rigid relative to the low phases. To see this, the two low phases are at 0 and pi/2. Every further radius is >=1+sqrt(3), and equalization to E weakens the bounds among the four medium rays. The two semicircuit intervals between the lows each hold at most two of the four: after reserving endpoint margins A and A, remaining width is exactly t=delta(E,E)>0. Therefore each arc holds two. The two medium rays in that arc consume at least A+t+A=pi/2. In the original configuration any medium radius smaller than E has strictly greater endpoint clearance against its associated sqrt(2) low, since q(sqrt(2),r) increases in r and q(sqrt(2),E)=2/sqrt(5)<1. This would overfill its arc. Accordingly all four are E with respective phases A, pi/2-A, pi/2+A, pi-A, where 2A=pi/2-t>=t.

Now any seventh ray of radius h>=E is within distance A in phase of some medium ray, because their consecutive gaps are t,2A,t,2A. Nonoverlap forces
  q(E,h) >= cos A = 2/sqrt(5),
or h^2+6 >= 4 sqrt(2) h. Since h>=sqrt(10), this is equivalent to h>=3 sqrt(2): square the nonnegative quantities and use (h^2-2)(h^2-18)>=0. Equality is achieved with h=3 sqrt(2) at the phase of either low. Its radial difference from that low is 2 sqrt(2)>2. The other low is at phase distance pi/2, so it is safe. All medium contacts have phase difference >=A and the minimal ones meet q(E,h)=cos A. This is a true sharp jump from sqrt(10) to 3 sqrt(2) for the stated boundary subfamily, not a universal r_6>=3 sqrt(2) claim. Exact squared controls at h^2=16,18,20 give margins -28,0,+36.
