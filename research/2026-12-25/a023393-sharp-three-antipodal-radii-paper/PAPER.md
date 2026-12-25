# Sharp three-antipodal-pair radial constraint (paper proof)

Local statement, not the A023393 proof and no Lean validation yet. Three distinct antipodal pairs of unit disk centers in the Euclidean plane have signed separations at least 2, and the radii satisfy 1≤a≤b≤c. The possible ordered second/third radii, allowing a to vary, are exactly

- √2 ≤ b ≤ 2 and c ≥ 1+√(5−b²);
- b ≥ 2 and c ≥ b.

Proof of necessity. Write x=a², t=b², z=c². Both signed separations of the two smallest pairs imply x+t≥4, so t≥2. For t≥4 the claimed bound is just ordering. Otherwise let w=√(5−t) and Z=(1+w)². Suppose z<Z. We have t≤z, and x∈[max(1,4−t),t].

Use the exact normalized Gram identity for the three planar directions. With scaled signed dot entries p=2ab cos u, q=2ac cos v, r=2bc cos(v−u), it says
4xtz = x r²+t q²+z p²−pqr.
Pairwise signed separation bounds |p|≤x+t−4, |q|≤x+z−4, |r|≤t+z−4. The resulting necessary polynomial condition is P(x,t,z)≥0, where
P(x,y,z) =
x(y+z−4)²+y(x+z−4)²+z(x+y−4)²
+(x+y−4)(x+z−4)(y+z−4)−4xyz.
As a polynomial in x its quadratic coefficient is 2(t+z)−4≥0, so it suffices to derive P<0 at the two admissible x endpoints.

At x=t, P(t,t,z)=4(t−1)((t+z−4)²−4z). Because 0≤t+z−4 and 1≤√z<1+w, this bracket is strictly negative. At z=Z it is exactly zero.

If t≤3, other x endpoint is 4−t. The polynomial P(4−t,t,z)=4(z−4)²−12t(4−t) is convex in z. At z=t it is 16(4−t)(1−t)<0. At z=Z it is 16u(u−w−1)≤0, where u=t−2∈[0,1]. The interval z∈[t,Z) therefore has strictly negative values.

If t≥3, other x endpoint is 1. P(1,t,z) is convex in z. At z=t it is 4(t−1)((t−3)²−4)<0. At z=Z, exact algebra yields P(t,t,Z)−P(1,t,Z)=4w(t−1)²>0, so P(1,t,Z)<0 too. Hence it is strictly negative throughout [t,Z).

The two x endpoints are negative in all cases, contradicting the necessary Gram condition.

Sharpness. For √2≤ b≤2, let s=arcsin(1/b) and r₀=r₁=b, r₂=c. Use phases 0, 2s, π/2+s. The low pair has cos(2s)=1−2/b², so its lesser signed squared distance is 4. The high pair mixed cosines are ±1/b; their lesser signed squared distance is b²+c²−2c, at least 4 exactly when c≥1+√(5−b²) (in the already ordered range). For b≥2 and c≥b, take phases 0, π/3, 2π/3 with radii (b,b,c); every signed pair distance is at least 2. These constructions realize the entire admissible region.

Consequence for our high shell: near the equal-low corner b≤1.480 one obtains c≥1+√(5−1.480²)≈2.676, independent of the four larger inner and seven outer pairs. This is a strong conditional rail, not a claim about all radii or the full conjecture. The existing b≥√2 rail is consistent. V571/V572 staged Gram and corner formalizations for later isolated verification.