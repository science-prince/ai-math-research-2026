# A256060: exact zonotope cap, optimized closure and three missing slopes

Personal stage for original queue #83. For a real edge radius R, let M(R)
be the maximum **twice** the area of a simple polygon with integer
vertices, each edge of length at most R, and no parallel edges even
with opposite orientations. Treat absent polygons as admitting no
positive area; the results below concern R ≥ 100. The polygon's edges
must sum to zero and one may use **at most one signed integer multiple**
of each primitive unoriented direction. No assumption of a convex
maximizer is needed for the saturation bound.

For each available primitive direction choose its representative
u_i in the angular half-circle [0,π), and let
v_i = floor(R/|u_i|) u_i, ℓ_i = |v_i|, and S = sum ℓ_i. Define the
explicit centered zonotope and its doubled area

    Z_R = sum_i [-v_i/4, v_i/4],
    C_R = 2 area(Z_R) = (1/2) sum_{i<j} |det(v_i,v_j)|.

Then:

1. **Exact discrete cap and effective gap.** M(R) ≤ C_R ≤ S²/(2π).
   With
       λ₀ = (2√10/3)(2/√5 − 1/10),
       λ₁ = 3/√2 − √5/2,
       λ = min(λ₀,λ₁) > 1,
       D_R = (4−2λ)R + 62,
   one has for R ≥ 100
       C_R − M(R) ≤ 2 h_max D_R + (1089/4)π R²,
   where h_max is the maximum support of Z_R in any unit direction.
   In particular the deficit from this explicit cap is O(R⁴).
   The directional signing costs O(R²) in doubled area after
   symmetrization. The O(R⁴) term is from closure adjustments.
   The constructed polygon actually uses **every** available slope;
   only its ten reserve slopes can be shorter than their maxima.
2. **Optimizer saturation.** For every maximizing simple polygon,
   its perimeter P satisfies
       S − P ≤ (4−2λ)R + o(R).
   Therefore every maximizer omits **at most three** primitive
   directions when R is sufficiently large. On at most O(R^(2/3))
   of its used slopes it has a shorter-than-maximum edge.
3. **Parity barrier and shape.** If floor(R) is odd, every admissible
   polygon has S − P ≥ √2. Along such radii,
       C_R − M(R) ≥ (2√2 ζ(3)/π² − o(1))R³.
   For any convex maximizer, a translate of it is within Hausdorff
   distance O(R²) of Z_R, improving the shape rate relative to this
   discrete template. A convex maximizer exists. These results do not
   decide the exact largest area or whether the upper and lower deficit
   orders agree.

Here C_R is a calculable reference, not an assertion that its polygon
is admissible: the zonotope has both signs parallel and may fail the
lattice requirement. This result is separate from the accepted finite
table counterexample and the earlier circular cap and logarithmic
saturation bounds in personal PR #339.

## 1. Weighted perimeter inequality for even the nonconvex competitor

Let P also denote the compact region of a simple polygon, K a convex
body containing the origin, and h_K its support function. If n_e
is the outward normal of boundary edge e, then

    2 sqrt(area(P) area(K)) ≤ sum_e |e| h_K(n_e).                (1)

For a direct use of Brunn–Minkowski here, consider P+εK. Any point in
the difference from P is the terminus of a segment from a point of P
with displacement in εK. The last exit of this segment from P is either
at a vertex or in an edge interior. A vertex accounts for a set of
area O(ε²), since K is bounded. For an edge interior exit, the outside
point is on the outer side of its line, with distance at most εh_K(n_e).
Its tangential coordinate is in the projection of the edge extended
by O(ε) at either end. Summing the areas of these strips gives the
upper derivative bound ∑ |e|h_K(n_e); overlaps only improve it.
Brunn–Minkowski yields the opposite lower derivative bound on
area(P+εK)−area(P), proving (1). A tangent exit can be included in the
strip of zero signed normal depth or the vertex discs. This argument
is for a fixed polygon, so the O(ε²) constants need not be uniform in
the number of edges.

The support of Z_R satisfies

    h_R(w) = (1/4) sum_i |v_i dot w|.

Adding a segment to a convex set increases its area by segment length
times orthogonal width, by integrating lengths of parallel sections.
Induction gives the determinant formula for area(Z_R) in the
statement. Since its two edges at opposite normals to v_i each have
length ℓ_i/2, the polygonal area formula
2 area(Z_R) = ∑ boundary length × support gives
∑ ℓ_i h_R(n_i) = C_R. Equivalently this identity follows by expanding
the double determinant sum, using any unit normal n_i to u_i. The
support is even, so the sign used for any edge does not affect this
calculation. Write ℓ′_i for the edge length used (zero if absent),
δ_i=ℓ_i−ℓ′_i, Δ=∑δ_i and L=∑δ_i h_R(n_i). Thus
0≤L≤C_R, and (1) gives

    2 area(P) ≤ (C_R−L)²/C_R,
    C_R−2 area(P) ≥ 2L−L²/C_R ≥ L.                              (2)

This proves the exact cap, valid without convexification. The perimeter
of Z_R is S, proving the circle-cap inequality by ordinary
isoperimetry.

For later use, let Z′ use the shortened lengths ℓ′_i and let Z_δ use
only the length losses δ_i, oriented along u_i in both cases. Expand
the determinant formula with ℓ_i=ℓ′_i+δ_i to get the exact identity

    area(Z_R) − area(Z′) = L − area(Z_δ) ≤ L.                   (3)

In particular all quantities in (2) and (3) involving chosen integer
multipliers, including L, are exact rationals since
4L = ∑_{i,j} |det((δ_i/|u_i|) u_i, v_j)|.

## 2. Exact angular asymmetry identity

For a convex polygon K let its edge length measure μ on the circle
assign each edge length to its outward normal angle. Its support
h has the distribution identity h+h″=μ: between normal angles h
is the dot product with its supporting vertex, and at a normal angle
the jump in h′ is the edge length. Also
area(K)=(1/2) ∫ h dμ=(1/2)∫(h²−h′²)dθ, either by the
polygonal support formula or piecewise integration by parts.
Write h_+ and h_- for the even and odd parts under angle shift π.
The centered central symmetral K_+=(K+(-K))/2 has support h_+.
The cross terms in the area integral vanish by that same shift.
For a convex polygon using lengths ℓ′_i, K_+ is exactly the
zonotope Z′ above: its two edges perpendicular to the same normal
line have length ℓ′_i/2, the lengths and angles determine the
polygon up to translation, and both bodies are centered.

Let μ_-=(μ−shift_π μ)/2, and let F be its mean-zero periodic
primitive, a step function. Use Fourier coefficients normalized
by 1/(2π). The first harmonics of μ vanish because the closed edge
vectors sum to zero; the integral (mean) of μ_- is also zero.
Translations of K remove the first harmonics of h_- without
altering area. Plancherel in H¹ therefore gives the convergent identity

    area(Z′) − area(K)
      = π ∑_{k odd, |k|≥3} |μ̂_-(k)|²/(k²−1)
      = π ∑_{k odd, |k|≥3} (k²/(k²−1)) |F̂(k)|².                (4)

Indeed (1−k²)ĥ_-(k)=μ̂_-(k) and ik F̂(k)=μ̂_-(k). The coefficients
range between 1 and 9/8, so this area difference is between
(1/2)∫F² and (9/16)∫F². This identity isolates the odd orientation
error completely from the potentially larger error between the
even length measure and the circle. In the following construction
we work with angles of edges instead of normals; this merely
translates the angular variable.

## 3. Optimized reserve correction

Reserve the same ten slopes as #339:

    (1,0), (0,1), (2,1), (2,-1), (3,1), (3,-1),
    (1,2), (-1,2), (1,3), (-1,3).

As in the previous stage, choose one sign for the longest vector on
every nonreserved slope in increasing half-circle order. The
floating-variable argument maintains zero total on the three real
coordinates (v_x,v_y,|v|) for every processed prefix, with at most
three fractional coefficients in [-1,1]. When a fourth remains
unfrozen, move along a nonzero linear dependence to the first endpoint,
freeze that coefficient and preserve all three sums. At the end
use just the two displacement coordinates to reduce from three to
at most two unfrozen coefficients, then round them to the nearest
sign so the absolute displacement on each coordinate is at most 2R.
For any earlier prefix the final signs differ only on its at most
three formerly unfrozen entries, by at most 2 each, so the signed
prefix length sum lies in [-6R,6R]. This is an existence argument
with exact real lengths; the replay uses certified rational
approximations to the lengths and records the negligible extra error.

The new step is to close while keeping most of the reserve lengths.
For either target coordinate d∈Z, |d|≤2R, take the axial correction e
with sign matching d (either sign if d=0), largest magnitude at most
R with parity d. Then |e|≥R−2, and t=(d−e)/2 is an integer with
|t|≤R/2+1. For the corresponding four nonaxial corrections we need

    2a+3b=t,  |a|≤A=floor(R/√5),  |b|≤B=floor(R/√10).

The horizontal pairs are a(2,1),a(2,-1),b(3,1),b(3,-1), with
vertical counterparts above. Their sum in the desired coordinate is
4a+6b. Reverse the signs of a,b if t<0 and work with T=|t|.

- If T≤R/10, choose a∈{A,A−1,A−2} with 2a≡T mod 3 and
  set b=(T−2a)/3. For R≥100, a>0, b<0, and
  |b|≤2R/(3√5)≤B. Also a≥R/√5−3 and
  |b|≥((2/√5−1/10)R−6)/3. The sum of the five lengths is at least
  (3+λ₀)R−(2+6√5+4√10).
- Otherwise choose b∈{B,B−1} with 3b≡T mod 2 and set
  a=(T−3b)/2. For R≥100, b>0, a<0, and
  |a|≤(3/√10−1/10)R/2≤A. Also b≥R/√10−2 and
  |a|≥((3/√10−1/2)R−7)/2. The sum is at least
  (3+λ₁)R−(2+4√10+7√5).

The feasibility comparisons follow directly from the gaps
1/√10−2/(3√5)>1/100 and
1/√5−(3/√10−1/10)/2>1/100, using floors within 1. The two
error constants are both below 31. One has λ₀>1 from
(2√10/3)(2/√5−1/10) > 2(3)/3 (2/(9/4)−1/10) >1.
For λ₁>1 it is enough that 3√2>2+√5, whose square is
equivalent to 9>4√5 and hence 81>80. Thus with both coordinate
corrections the total reserve length kept is at least
2(3+λ)R−62; every reserve length was at most R, so
Δ≤(4−2λ)R+62, as stated. All ten correction multipliers are nonzero by the signs and bounds
above. The vectors meet the length bound and occupy distinct reserved
slopes, so the construction uses every available direction. It never
requires any assumption about parity of the total catalogue.

Sort the closed edge list by directed angles and take partial sums.
It is a strictly convex lattice polygon. Indeed for each edge the
cross products with later edges in cyclic angle order are first
positive then negative, and sum to zero, by closure and nonparallelism.
They are nonzero and include both signs. Every proper nonempty prefix
has positive sum, so all other vertices lie on the strict interior
side of its line. This also proves all vertex and simplicity
conditions. The same sorting procedure forms a convex polygon
from any admissible edge list; applying (1) to the original
and the sorted convex polygon as K shows that sorting cannot reduce
area, since they have the same edge-normal measure and ∑ |e|h_K(n_e)
equals 2 area(K). There are finitely many admissible edge lists
up to translation (finite vector catalogue and no repeated unoriented
slopes), so a convex maximizer exists.

## 4. Deficit and shape consequences

For the constructed polygon, the cumulative centered-antisymmetric
measure starting at angle 0 before the first edge is a signed
length prefix divided by two on [0,π). On the second half it is
half the total signed sum minus half the corresponding first-half
prefix. Nonreserved edges therefore contribute at most 6R
to its absolute value, and reserves at most 5R. The same bound of 11R is valid at either endpoint of an atom.

Subtracting the mean only decreases the L² norm, so
∫F² ≤ 2π(11R)². Hence by (4),

    2(area(Z′)−area(K)) ≤ (9/8) * 2π (11R)²
                        = (1089/4)π R².

Combining this with (3) yields the effective gap
C_R−M(R) ≤ 2h_max D_R + (1089/4)π R².
Only this effective bound, not an exact optimality claim for the
constructed polygon, is required below.

Here we use the elementary angular weighted lattice estimate proved
in prior #339 (Möbius inversion for lattice points in a sector,
partial summation and the integer multiple decomposition).
In the half-circle the cumulative weighted longest-edge length is
uniform up to O(R² log(2R)), and
S=(2ζ(3)/π)R³+O(R² log(2R)). Integrating the bounded-variation
test |cos(θ−φ)|, whose half-circle mean is 2/π and whose total
variation is uniformly bounded, gives uniformly in direction

    h_R(w)=S/(2π)+O(R² log(2R)).

In particular h_min,h_max ~ S/(2π). The perimeter/area construction
above proves C_R−M=O(R⁴); also C_R is of order R⁶. For the last
fact, Z_R contains the centered disk of radius h_min, by the
support characterization of a compact convex set, and is contained
in the disk of radius h_max. If L_* is the weighted loss for an
arbitrary maximizing polygon, (2) first gives L_*=O(R⁴), so
L_*²/C_R=O(R²) and a second application gives

    2 h_min Δ_* ≤ 2 L_* ≤ C_R−M + O(R²)
                 ≤ 2 h_max D_R + O(R²).

Division yields Δ_*≤(4−2λ)R+o(R). Every omitted slope costs
floor(R/|u|)|u|>R/2; since 4−2λ<2 strictly, sufficiently large
R cannot omit four. Every used but shortened slope costs at least
|u|. With cutoff T=R^(1/3), the number shortened is bounded by
O(T²)+O(R/T)=O(R^(2/3)); these are not included in the three
omissions. No exact cutoff for three omissions is asserted.

For a convex maximizer K, (4) gives ∫F²=O(R⁴), as the orientation
loss is bounded by area(Z_R)−area(K). With the first harmonics
removed by translation, Plancherel also gives
∥h′_-∥₂ ≤ (9/8)∥F∥₂. A mean-zero continuous periodic function
has its sup norm bounded by sqrt(2π) times its derivative L²
norm (integrate starting at a zero); thus ∥h_-∥∞=O(R²).
The even part is h_{Z′}, which differs from h_R by at most
Δ_*/4=O(R). The sup support difference of compact convex sets
equals their Hausdorff distance, proving the shape statement.

## 5. Odd-radius parity obstruction

Modulo 2, the vector sum of the unsigned longest representatives
is independent of representative signs. Group the primitive
slopes into orbits of signed coordinate permutations. A generic
orbit with 0<b<a has four positive-half-circle representatives
(a,b),(-a,b),(b,a),(-b,a) with common multiplier m; its coordinate
sum is (0,2m(a+b)), even. The two diagonal representatives
(1,1),(-1,1) also have even sum. The axes contribute (floor R,floor R).
If floor R is odd, both coordinates of the catalogue sum are odd.

For chosen signed edges, the sum of the corresponding unsigned
retained representatives is congruent to their signed closed sum,
hence zero modulo 2. Subtracting this from the full catalogue
sum, the sum of the **deficit vectors** (δ_i/|u_i|)u_i has odd
coordinates. Its Euclidean norm is at least √2, and by the
triangle inequality it is at most Δ. This proves the parity
barrier for every competitor. For any maximizer (2) and
L_*²/C_R=O(R²) give C_R−M ≥ 2h_min√2−O(R²)
= (2√2 ζ(3)/π²−o(1))R³. Even floor(R) has no such
parity obstruction; exact closure using every full vector is
not proved for those radii.

## Verification scope

The Lean core checks determinant expansions including the global
pair-sum identity, twice-symmetric shoelace, signed parity in all
orbit types and under concatenation, arithmetic of (2), the Fourier
multiplier bound and integer missing-length comparison. The support,
geometric, analytic, Möbius-estimate reuse and full closure proof
are paper mathematics. Independent exact replay checks the integer
verification of the reserve choices and cap versus orientation losses,
but does not prove a limit, exact extremum, or official Lean target.
