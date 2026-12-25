# Exact 105-cell obstruction for two lows in [1.420,1.960]

**Claim.** Seven sorted antipodal unit-disk pairs cannot have both low radii a<=b in [1.420,1.960], four medium radii r_2,...,r_5 at most 3.195, and greatest radius r_6 at most 3.796. This is a completed real mathematical subfamily via exact arithmetic certificate, not a Lean proof, official verdict, or whole A023393 solution. Applied only after the separately verified physical r_1<=1.960, r_5<=3.195, and r_6<=3.796 caps, it forces r_0<1.420.

## Geometric model and fundamental radial reductions

Phase is on a circle of circumference pi since each center has an antipodal mate. For radii x,y>0, a nonoverlapping pair has
  |cos(theta_y-theta_x)| <= Q(x,y)=(x^2+y^2-4)/(2xy).
Equivalently the two directed complementary phase lengths must both be at least acos(min(1,Q)) when Q>=0. Negative Q excludes the contact entirely. Increasing the greater radius while keeping the smaller fixed increases Q (the derivative with respect to the greater radius y is (y^2-x^2+4)/(2xy^2)>0). For a fixed y, the maximum of Q(x,y) on any compact positive interval in x occurs at an endpoint: the dependence on x is x/(2y)+(y^2-4)/(2yx), convex when y>=2 and increasing otherwise.

For a<=b<=1.960, Q(a,b)<=Q(b,b)<1/2 since b<2, so the two low phases are separated by at least pi/3. Some low phase is within pi/3 of any given phase, by the two arcs of lengths <=2pi/3. Any other radius r<=2 would have Q(x,r)<=Q(x,2)=x/4<1/2 against that low, since r is the greater radius. Thus all four middle radii exceed 2. On [2,E]^2 with E=3.195, Q is bounded above by Q(E,E): the maximum occurs at a corner, Q(2,2)<=Q(E,E), and
  4E (Q(E,E)-Q(2,E))=(E-2)(4/E-(E-2))>=0
because E-4/E<=2. This gives a uniform middle-to-middle lower angle t. The seventh's upper cap is K=3.796 throughout.

## Continuous bounds checked on each closed low-radius rectangle

On one rectangle, take lower phase lengths A (low a to any middle), B (low b to any middle), C (the two lows), t (a pair of middles). These bounds are computed from upper Q caps, using the larger radial cap E or the upper endpoint for the larger low b, as above. Every arc from one low to the other has length at most pi-C. Three middle phases in one low-to-low arc would require length at least A+B+2t. The certificate establishes strictly A+B+2t>pi-C for every cell, so each of the two arcs has exactly two middles. All A,B,t are positive in the certificate, so no boundary assignment or repeated phase is problematic.

A middle adjacent to low a in its own low-to-low arc is within directed phase pi-C-B-t of a: the other middle and opposite low require t and B. Similarly a b-adjacent middle is within pi-C-A-t of b. For each a-adjacent middle, refine its radius lower bound to c_A: if its radius were at most c_A, replacing that radius by c_A and maximizing Q over the a-interval gives a cap which the certificate makes strictly smaller than cosine of this directed upper angle. That contradicts nonoverlap. The b-adjacent case gives c_B analogously. All four middles retain their upper cap E. For the seventh, increasing its radius to K only weakens nonoverlap constraints against middles. Thus its required clearances from a-adjacent and b-adjacent middles respectively have conservative lower angles u_A and u_B using max Q at endpoints (c_A,K),(E,K) or (c_B,K),(E,K).

The four cyclic consecutive medium gaps consist of two interior gaps in low-to-low arcs and one gap across each low phase. An interior gap is at most pi-C-A-B and its two adjacent middles are of opposite types a and b. Across low a, sum the flanks in the two arcs, whose lengths total pi; the sum is at most pi-2B-2t. The two bordering middles are both a-adjacent. Across low b the analogous bound is pi-2A-2t with both bordering middles b-adjacent. To place a seventh phase in any of these gaps, its directed clearances to the two endpoint middles must fit in the gap. Hence all placements are excluded if all three of
  u_A+u_B > pi-C-A-B,
  2u_A > pi-2B-2t,
  2u_B > pi-2A-2t
hold. These inequalities use no assumed high/outer cuts or extra radial relationships. All three hold strictly in each recorded cell.

## Certified exact arithmetic, scope, and reproducibility

All radii in the checker are expressed as integer thousandths. The grid uses points 1420,1460,...,1940,1960. The 14 intervals and their 105 sorted ordered pairs (i<=j) cover the *whole continuous sorted triangle* 1.420<=a<=b<=1.960, including boundaries: choose intervals via any fixed monotone tie-breaking rule, then their indices are ordered. All bounds are valid on each rectangle intersected with sorted radii, not merely at sampled points.

The checker uses integer angle ticks with T=1,000,000 per half turn. Machin's identity pi=16 atan(1/5)-4 atan(1/239) and rational consecutive alternating partial sums give 3141592653/10^9<pi<pi^+=3141592654/10^9. The identity follows from the tangent addition formula, since tan(4 atan(1/5)-atan(1/239))=1 and the angle is in (0,pi/2). For 0<=m<=T/2 the degree-six Taylor polynomial P6 at x=pi^+ m/T is a rigorous lower bound for cos(x), by the alternating tail; therefore it is also a lower bound for cos(pi m/T). If P6>=Qcap, m ticks is a safe lower angle. For the two refined radius gates the same P6 lower bound is used for the appropriate directed upper angle ticks d_A=T-C-B-t or d_B=T-C-A-t; the endpoint Q test is strictly smaller than P6. Lower and upper angle uses therefore have the required opposite inequality directions. No approximate transcendental calls, random samples, parallel shards or floating comparisons appear in the proof.

V633 exact run EXIT0, 105/105 covered, 262 tick argument evaluations, no unresolved. All 105 cells use the gap-budget route. The smallest 3-middle contradiction margin is 134,554 ticks. The minimum inside-gap margin is 69,796 ticks, across a 34,684, and across b 15,422 ticks. The limiting rectangle for the last is [1420,1460] x [1940,1960], with (A,B,t,C,u_A,u_B)=(138824,202495,202660,387915,174335,166227) and refined radii c_A=2936,c_B=2646. Positive strict margins exclude equality issues. The immutable serialized certificate contains every cell and every checked obligation. V643 is a certificate-only logic/number replay (no adaptive search or bisection), to be run independently; its status is tracked separately.

Source SHA c3ba20e9a4ec11b5d4c165f60c68ef20db48fcbdc5168f7df3299c53f40cb8e0. Serialized full-certificate SHA ecdb82537aa0ef6179f70e7f4520bebc12479d0803b9e3f60e256e26908a259b, observed-result metadata SHA 80486c4ff811ea1fe06b009b822421c5958ddb792720faa1f5e34f75bc64c758. Scope of remaining physical cases: r_0<1.420 under the caps, and all other original subbands still require their own arguments.
