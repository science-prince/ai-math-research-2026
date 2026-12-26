# Sharp four-ray radius envelope through second radius 2

Paper result extending V585; no Lean validation, no novelty claim, and no inference of full 28-disk packing. For four antipodal pairs of unit disk centers with sorted radii 1≤a≤b≤c≤d, and √2≤b≤2, put t=b². For each fixed b the exact minimum possible fourth radius, allowing a,c to vary, is D(t)=√(4+√H(t)), where

H(t) = 3 t(4−t) for 2≤t≤3,
H(t) = 16−t−16/(t+1) for 3≤t≤4.

The formulas agree at t=3, and D(t) decreases strictly across [2,4]. For a bound b≤B≤2, the minimum d is D(B²). At B=1.960 this gives V585's D≈2.641120594.

## Alternating cycles: exact two endpoint argument

Write x=a². Signed separation of the low pair requires x+t≥4, so x∈[x_*,t] with x_* = max(1,4−t). The squared normalized cap to the comparison upper radius D is
F(x)=(x+C)²/(4 x D²), C=D²−4.
It is convex in x>0, hence its maximum on the admissible interval is at x_* or t.

For 2≤t≤3, let D=D(t) so C²=3t(4−t). With x_*=4−t, direct algebra yields F(x_*)+F(t)=1. Moreover
F(t)−F(x_*)=(t−x_*)(1−C²/(t x_*))/(4D²)≤0,
strict when t>2. For 3≤t≤4, x_*=1 and F(1)+F(t)=1 follows from the root equation of V585. F(t)−F(1)=(t−1)(1−C²/t)/(4D²)<0 because C²−t=16−2t−16/(t+1)≥4. In either case F(x)+F(t)≤1.

If d<D, the cap to each high partner is strictly smaller than the corresponding comparison q(a,D) or q(b,D) by monotonicity in the larger radius. An alternating perimeter therefore has angle sum more than 2(arccos(q(a,D))+arccos(q(b,D)))≥π; the comparison follows from the squared-cap sum≤1 and cosine addition. Hence that cyclic order cannot occur below D.

## Grouped cycles: fixed generous bounds

If 2≤t≤3, D(t)≤√(4+√12)<2733/1000. For the low-low, high-high, a-cross, b-cross edges the caps are bounded by (1/3,3/4,5/6,3/4). If 3≤t≤4, D(t)≤√7<1323/500 and the artificial caps (1/2,3/4,19/25,7/10) suffice. For low-low compare q(b,b)=1−2/t, using monotonicity with both low radii at most 2. For the other three edges, move the larger argument to the rational upper endpoint and use convex F on squared intervals [2,D_hi²], [1,t_max], [2,t_max], respectively. Both endpoint margins were checked exactly in V586 fixed rational controls. The rational perimeter first/second residuals for these enlarged caps are (35/144, −343/2304) and (2791/10000, −20484719/100000000). Thus each grouped order is impossible even after enlarging the caps.

## Sharp construction

Take a=√x_*, b=√t and c=d=D(t). Put A=arccos(q(a,D)), E=arccos(q(b,D)). The cap equality gives A+E=π/2. Assign phases 0,A,π/2,π/2+E in cyclic order a,c,b,d. The four cross edges saturate their respective angle bounds; the low-low phase difference is π/2 with x_*+t≥4. The high-high difference is 2E. At either branch, q(b,D)²≥C/D²=1−4/D²>1/4 by (t−C)²≥0 and D²>16/3; the generous b-cross cap above is at most 3/4, so q(b,D)²≤9/16<3/4. Hence |cos(2E)|≤1/2≤q(D,D). Both diagonals therefore fit and the stated minimum is attained.

Monotonicity in t is immediate on the first branch from t(4−t)=4−(t−2)². On the second branch, for t₂>t₁≥3 the difference of H is (t₂−t₁)(−1+16/((t₁+1)(t₂+1)))<0. The bound for b≤B follows. This gives an exact one-parameter outer-prefix rail potentially useful as a first/middle-shell pruning theorem, not an original A023393 completion.
