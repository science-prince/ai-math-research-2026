# Exact two-low / equal-outer projective-ray packing criterion

This is a paper result for a projection of A023393, not a proof of its original packing statement or of any official leaf. Any omitted rays and the saturated outer rays are ignored in this necessary projection. The exactly equal-tail support is characterized completely; the equality witnesses are for that support only.

## Setup and a rigorous cap simplification

A phase is on a circle of circumference pi because each unit-disk center has an antipodal mate. Two radial pairs of lengths x,y>0 are nonoverlapping iff their projective angular distance is at least delta(x,y)=acos(min(1,q(x,y))), where q(x,y)=(x^2+y^2-4)/(2xy), provided q>=0. If q<0, no pair phase is possible: the projective distance is at most pi/2. A single antipodal pair also requires radius >=1.

Fix two low radii 1<=a<=b<=E and k>=2 further radii in [c,E], where b<=c<=E and c>=E-4/E. If this support is feasible, replacing all k further radii by E at the same phases preserves every separation among these selected pairs. Conversely the equal-E packing belongs to the cap class. Indeed for fixed y, q(x,y)=x/(2y)+(y^2-4)/(2yx) is convex in x when y>=2 and is strictly increasing for y<2, so its maximum on an interval is at an endpoint. Apply this in both variables on [c,E]^2. Of the three corner values, q(c,c)<=q(E,E), and
  2cE (q(E,E)-q(c,E)) = (E-c)(4/E-(E-c)).
Thus q(x,y)<=q(E,E) for any two tail radii. Against a fixed low a or b, q(r,a) increases for r>=a because the derivative is (r^2-a^2+4)/(2ar^2)>0; likewise for b. This replacement does not assert preservation of separations to omitted rays.

Set A=delta(a,E), B=delta(b,E), C=delta(a,b), t=delta(E,E)=2 asin(1/E), and L_A=max(t,2A), L_B=max(t,2B). Require the four q values nonnegative. The k tail phases split the circle into gaps; all tail pair constraints are equivalent to each consecutive tail gap having length >=t. Within a gap of length g, a low phase of type A can be placed exactly at positions [A,g-A] measured from one endpoint. These two directed endpoint distances are necessary and sufficient against all tail rays, because the endpoints are the first tail rays in their respective directions.

## Exact same-gap alternative

The two low phases can occupy one tail gap iff
  max(t,2A,2B,A+B+C)+(k-1)t <= pi.                    (S)
Necessity: feasibility requires a tail gap g>=t and a nonempty interval for each low total margin; orient the gap so that a precedes b. Then their directed gap is at most g-A-B and at least C. The other k-1 gaps consume >=(k-1)t. Sufficiency: take g large enough with the other gaps >=t. The allowed positions of both low phases contain g/2. An ordered pair can realize all directed separations between 0 and g-A-B by continuity inside the product of the two intervals, starting at (g/2,g/2) and ending at (A,g-B). Set their distance to C. The complementary arc is pi-C>=C. Thus no omitted upper constraint remains.

## Exact distinct-gap alternative

Suppose j of the k-2 empty gaps lie on the directed arc from a to b, with 0<=j<=k-2. The minimum total consumed length is
  2A+2B+(k-2)t + max(H,D_j),                         (D_j)
  H=(t-2A)_+ + (t-2B)_+,
  D_j=(C-A-B-jt)_+ + (C-A-B-(k-2-j)t)_+.
Necessity: the four low-to-host endpoints start at A,A,B,B and empty gaps at t. Extra lengths must pay both host shortfalls H and both directed arc shortfalls D_j. Sufficiency: pay exactly each host shortfall by distributing it between the two sides of that host. Each side is on a different low-to-low arc, so the total H can be distributed between arcs in any nonnegative amounts totaling H. If H<=D_j, allocate these host increments within the two arc shortfalls, then put remaining required increments on any low endpoint on the affected arc. If H>D_j, cover both arc shortfalls by host increments, then assign leftover host increments to arbitrary sides. Both directed distances are now >=C. Assign any remaining room to an arbitrary gap or side; the lower bounds are preserved, and the upper directed distance bounds are exactly the lower bounds on the complementary arcs. This constructs a packing whenever (D_j)<=pi.

An optimal j is floor((k-2)/2) (or its reflection): the two equal-shape positive-part functions are convex in j, symmetric about (k-2)/2, and their sum is nonincreasing toward that midpoint. Put r=A+B+j t and s=A+B+(k-2-j)t, with r<=s. Then exact distinct-gap feasibility is equivalent to both
  L_A+L_B+(k-2)t <= pi,
  max(C,r)+max(C,s) <= pi.
The first inequality implies r+s<=pi, and 2C<=pi. The only additional cross requirement is C+s<=pi, since the second inequality is the maximum of 2C,C+r,C+s,r+s. For even k the balanced r=s, so C+s<=pi is automatic. For odd k it is C+A+B+((k-1)/2)t<=pi.

## Same gap is unnecessary in a useful cap range

Assume also C>=t and (k+2)t>=pi. Then (S) always implies the balanced distinct-gap alternative. If both L_A and L_B equal t, the claimed budget k t<=pi already follows from (S). If just one equals t, the budget is 2A+(k-1)t<=pi or its B variant, both built into (S). If both are their doubled low margins, (S) and C>=t imply A+B+k t<=pi, so
  2(A+B)+(k-2)t <= 2pi-(k+2)t <= pi.
For odd k the extra C+A+B+((k-1)/2)t<=pi follows directly from (S). Hence under these explicit assumptions the single balanced-gap criterion is an iff.

One simple sufficient condition for C>=t is b<=(1+sqrt(17))/2: for x in [1,b], q(x,b)<=q(b,b) because the corner comparison above (with c=1,E=b) applies and b-4/b<=1. Then delta(a,b)>=delta(b,b)>=delta(E,E). This condition may be replaced by a sharper direct check; it is not implicit in the general exact criterion.

## Pure rational six-pair test usable for radial boxes

Take k=4, E>=sqrt(2), C>=t, and t>=pi/6 (equivalently E<=sqrt(6)+sqrt(2)). Exact equal-tail feasibility is
  4t<=pi, 2A+3t<=pi, 2B+3t<=pi, A+B+t<=pi/2.          (6)
The maximum of the four equivalent doubled checks is L_A+L_B+2t. Write G=E^2, U=cos(A)^2, V=cos(B)^2, S=sin(t)^2=4(G-1)/G^2. With squared rational inputs, U,V are rational, clipping q to 1 after checking it is nonnegative. Evaluate (6) by these rational gates, in this order:
  2(G-2)^2 >= G^2;
  U and V each >= (3G-4)^2/G^3;
  UV >= S;
  P=U+V+S-1 >= 0 and P^2 >= 4 S U V.
For the axis gates, sin(3t/2)=(3G-4)/G^(3/2), and 4t<=pi gives a nonnegative allowable A,B interval. For the sum gate, cos(A+B)=sqrt(UV)-sqrt((1-U)(1-V)) must be >=sqrt(S). First check sqrt(UV)>=sqrt(S), then square the nonnegative difference; this gives P>=2sqrt(SUV), equivalent to the final two rational comparisons. These checks use only ordinary exact arithmetic and preserve equality. If only a lower bound on A,B is wanted over a low-radius interval and a prescribed upper cap E, the endpoint-maximum property in q gives conservative U,V by taking the largest endpoint q, clamped to [0,1]. Failure using these relaxed margins excludes every box point for which the equalization and balanced-gap assumptions hold. No broad atlas benchmark has yet been performed.

## Sharp explicit geometric corollary

If the two low radii are both sqrt(2), and there are either three or four additional rays, the least possible maximum of the additional radii is exactly sqrt(10). The low phases are at 0 and pi/2, since their projective requirement is C=pi/2. Every other ray has radius >=1+sqrt(3): some low phase is within pi/4, hence q(sqrt(2),r)>=1/sqrt(2), i.e. r^2-2>=2r. If E<=sqrt(10), this lower bound c=1+sqrt(3) is greater than E-4/E. Equalize the tail to E as proved above. At least two tail phases are in one of the two arcs between consecutive low phases. Their required clearance from the low endpoints and from one another forces 2A+t<=pi/2. With G=E^2,
  cos A=(G-2)/(2 sqrt(2G)),
  cos(pi/4-t/2)=(sqrt(G-1)+1)/sqrt(2G).
Because 2A+t<=pi/2 has a nonnegative right angle bound, it gives G-4>=2 sqrt(G-1), hence (G-2)(G-10)>=0 and G>=10, using G>=4. At equality E=sqrt(10), cos t=4/5 and 2A=pi/2-t>=t. Place four tail phases at A, pi/2-A, pi/2+A, pi-A. Their successive gaps are t,2A,t,2A, so every tail separation is valid; each low-to-tail separation is also valid by the endpoints of the two low arcs. Remove any one tail to get exactly three. This is sharp in the stated symmetric low subfamily only; it does not lower-bound r_5 of an arbitrary configuration without its assumptions.

## Exact controls and status

V609 uses three squared caps G=9,10,11 at a=b=sqrt(2) and one abstract 70-tick control verifying that for five tail gaps, unbalanced j=0 or 3 can fail when balanced j=1 or 2 works. These are independent exact arithmetic controls, not Lean or an official checker. No claim of novelty over the literature, no completed first/middle shell and no new original solved count.
