
# Sharp centrally symmetric 14-disk projection

Let V be the radius available to antipodal centers (container radius V+1 for unit disks). The claimed restricted optimum is
V* = 3.332752951093…,
the unique root in [3.332, 3.334] of
F(V) = (V−1)V^5 − 4(4−V)(V+1)(V²−2)².
The corresponding enclosing radius is 4.332752951093…. This is a restricted paper/computer-assisted projection theorem, not a claim about the unrestricted 14-disk optimum, literature priority, or the 28-disk H1.

Use the signed squared-chord/radial-push normalization from the small antipodal paper. On V in [3.332,3.334], push any remaining radius ≥J=2.135 to V; J≥(V²−4)/V uniformly. Uniform Taylor rows at V=3.334 and J=2.135 give 193932 ticks for outer adjacent gaps and 310319 ticks for angular gaps between any two of the remaining inner rays. Thus six outer or four inner are impossible. Seven total rays force five outer and two inner, or four outer and three inner.

## Rule out four outer and three inner

It is enough to check V=3.334 with all four outer at 3.334, all inner in [1,2.135]. Any smaller-radius such case maps to this one by increasing all four outer radii together to 3.334, leaving the three inner unchanged: outer-outer signed chords scale up by the square of the common factor; any outer-inner squared chord is nondecreasing as the larger radius increases. Sort the three inner radii a≤b≤c. If a≤1.567, then b,c≥1.242 from a²+b²≥4. For the two a-to-other pairs, exact checked lower angular weight is 351259 ticks. For b–c it is 310319. Thus the three-inner cyclic turn costs at least 2·351259+310319=1,012,837 ticks, impossible. In the other box a≥1.567, every inner–outer angle has lower bound u=131399, and every inner–inner angle has lower bound e=310319. The outer–outer bound is d=193932. No one outer gap can contain two inner, because it would cost ≥2u+e and the other three gaps cost ≥3d. Three inner occupy three distinct gaps among four, so two occupied gaps are adjacent. The two adjacent gaps together cost ≥2u+e by the directed path from their first outer through both inner rays to their far outer. Of the remaining gaps one contains the third inner and costs ≥2u, and the other costs ≥d. Their total is ≥4u+e+d=1,029,847. The exact endpoint Taylor rows and all alternative angular orders for both boxes are independently checked in the V96 certificate. This removes the four-outer case throughout the interval, not just at one radius without an extension argument.

## Necessary inequality in the five-outer case

Define a=arcsin(1/V), d=2a, b=pi/2−2d, and let r≤s be the two inner radii. Put α(x)=0 for x≤V−2 and otherwise α(x)=arccos((x²+V²−4)/(2Vx)) on the feasible radial range up to J; this is the inner–outer lower angle. The two inner are in different gaps: if one gap contained both it would cost at least 310319 ticks even before accounting for its two outer sides, and the other four gaps supply ≥4·193932 ticks. If any inner radius were ≥1.500, then its gap plus the other four would consume ≥2α_V(1.500)+4d, which uniformly exceeds one turn (already at the worst endpoints V=3.334 the exact lower is 1,004,054 ticks). Here α increases with the inner radius for x≤J, and α_V(1.500) decreases as V increases. Thus both inner radii are at most 1.500; r²+s²≥4 then implies each is ≥sqrt(7)/2. In particular s≥sqrt(2).

Write w(r,s)=arccos((r²+s²−4)/(2rs)), their inner–inner angle requirement. The clockwise and anticlockwise routes between the two inner points share the three remaining complete outer gaps: at least one route contains ≥2 such full gaps, as well as both outer-endpoint stubs at its beginning and end. That route costs ≥2d+α(r)+α(s). The other route costs ≥w(r,s). Therefore
w(r,s)+α(r)+α(s)+2d ≤ pi.

We show the minimum possible first three terms over r≤s≤1.500 with r²+s²≥4 is π/2+α(s*), for r*=V−2 and s*=sqrt(4−(r*)²)=sqrt(V(4−V)). For any x in (V−2,1.500] with the other inner y in [sqrt(7)/2,1.500] and x²+y²≥4, the derivative of α exceeds 6/7 while the magnitude of the partial derivative of w is less than 4/5. Indeed
α'(x)=(V²−4−x²)/(2Vx² sqrt(1−q_V²)),
q_V=(x²+V²−4)/(2Vx).
Its numerator >4.8 and denominator <5.6, since q_V≥q_{3.332}(1.5)>0.93, so sqrt(1−q_V²)<0.37. For q=(x²+y²−4)/(2xy), one has 0≤q≤1/7, and
|partial_x w|=(x²+4−y²)/(2x² y sqrt(1−q²))≤1/(y sqrt(1−q²))<4/5,
because y>1.32 and sqrt(48/49)>0.98. The derivative comparison is uniform wherever a radius exceeds V−2; continuity covers that boundary. If x≤V−2, α(x)=0 and w decreases with x for the fixed other radius. These strict statements use only rational endpoint bounds, verified in the companion script.

In particular for fixed r the objective is increasing in s≥sqrt(2)>V−2, so lower s to max(r,sqrt(4−r²)). If r≥sqrt(2), minimize along the diagonal at its smallest endpoint (both partial derivatives are positive). For r≤sqrt(2) the second radius can therefore be sqrt(4−r²), making w=π/2. If r≤V−2, α(r)=0 and α(s) decreases as r increases, so its minimum on this part is at r*=V−2. If r≥V−2 and r≤sqrt(2), then g(t)=α(sqrt(t)) is increasing and concave on [(V−2)²,J²]: the cosine input q_V written in t is positive, decreasing and convex (first derivative (t−K)/(4V t^(3/2)), second (3K−t)/(8V t^(5/2)), K=V²−4); arccos is decreasing concave on [0,1]. The endpoints t=r*²,4−r*² are in the interval. By the two complementary convex combinations around t=2, g(r²)+g(4−r²) ≥ g(r*²)+g(s*²)=α(s*). Thus the claimed minimum follows. The candidate lies inside r,s≤1.500 for the whole V interval.

The necessary inequality is now α(s*)≤b. Since cos b=sin(4a)=4√(V²−1)(V²−2)/V⁴ and (s*)²+V²=4V, this is equivalent to
4(V−1)≥8 s* √(V²−1)(V²−2)/V³.
Every term is positive in this interval, so square and divide the positive factor V(V−1); the result is exactly F(V)≥0. The ratio of the positive terms L=(V−1)V^5 and R=4(4−V)(V+1)(V²−2)² is strictly increasing here: its logarithmic derivative is 1/(V−1)+5/V+1/(4−V)−1/(V+1)−4V/(V²−2), strictly positive by rational endpoint comparison. F(3.332)<0<F(3.334) exactly. Thus the unique threshold is V*, with no possible V below V* in this interval. Any hypothetical V<3.332 already fits inside V=3.332, which the preceding argument (and independently the V96 complete exclusion at that radius) rules out.

## Exact equality configuration

At V* use five outer projective rays at angles 0, ±d, ±2d, and the two perpendicular inner rays at angles 0 and pi/2 at radii r*,s*. The five outer gaps are d,d,d,d,π−4d, all at least d because 5d≤π; here sin(π/10)=(√5−1)/4>1/3.332. Therefore all outer signed distances are good. The smaller inner is automatically at distance ≥2 from every outer because the radial difference V*−r*=2. The larger inner is closest in projective angle to the outers at ±2d, whose separation angle is b; there is exact contact at radius V* by F(V*)=0. No other outer is closer in projective angular distance. The two inner rays are perpendicular and (r*)²+(s*)²=4; both radii exceed one, also ensuring their own antipodes are separated. This checks all signed pairs (no untested cross-distances). Taking positives and negatives gives 14 actual disk centers.

In a hypothetical 28-disk antipodal pack, restricting to the seven smallest radii proves r6≥V*>3.332. It is an unconditionally valid improvement of the initial m7 lower bound r6>3.280, separate from the radial-maximal contact assumptions. The simpler integer 3.332 lower threshold is independently certified without the sharp-constant calculus.
