# Asymptotically optimal lattice polygons with no parallel edges

Source: [OEIS A256060](https://oeis.org/A256060), original research queue
#83. The geometric growth question below is different from the **finite
table refutation** in [official PR #193476](https://github.com/lefttosolve2/open-math-agents/pull/193476)
and from the earlier exact squared-edge table (tested up to index 100).
It does not recompute specific unknown exact maxima.

## Result

For real R >= 40, let M(R) be the maximum **twice** the area of a simple
lattice polygon with Euclidean edge lengths at most R and no parallel
edges (opposite directions count as parallel). Let

    S(R) = sum_{u} floor(R/|u|) |u|,

where u runs over one representative of each primitive unoriented
lattice direction with |u| <= R. Then, with absolute implicit constants,

    0 <= S(R)^2/(2*pi) - M(R) = O(R^4 log^2(2R)),
    S(R) = (2*zeta(3)/pi) R^3 + O(R^2 log(2R)),
    M(R) = (2*zeta(3)^2/pi^3) R^6 + O(R^5 log(2R)).

Moreover **every maximizer uses all but O(log^2(2R)) of the admissible
unoriented slopes**, and on all but O(R^(2/3) log^(4/3)(2R)) slopes it uses
the longest possible edge (counting omitted directions separately).
There is an explicit construction of a convex near-maximizer that
retains the longest possible edge on all but ten directions and has
angular edge-length discrepancy O(R^2 log(2R)).

In the convention suggested by the OEIS examples, the squared length
bound is n and R=sqrt(n), so the leading term is
(2*zeta(3)^2/pi^3) n^3. Under the literal length bound n^2 in the entry
(and squared bound n^4 in the current registered Lean statement), the
leading term is instead (2*zeta(3)^2/pi^3) n^12. Working with R avoids
interpreting these two different conventions as the same sequence.

## 1. The exact perimeter cap and its angular distribution

Write a nonzero lattice edge as an integer multiple of a primitive
direction, with gcd of the absolute primitive coordinates one. On
each unoriented primitive direction, an admissible polygon uses at most
one edge, whose length is at most floor(R/|u|)|u|. Hence its perimeter
P is at most S(R), and the planar isoperimetric inequality gives
twice-area <= P^2/(2*pi) <= S(R)^2/(2*pi). The maximum exists whenever
a polygon exists: after a translation the edge list determines a polygon,
and there are finitely many allowable edges, with a uniform finite
bound on the number of edges. The construction below gives a polygon
for R >= 40.

Consider the sector of angles [0,theta) and radii in (0,T], for
0 <= theta <= 2*pi. Uniformly in theta, the number of nonzero
lattice points is theta*T^2/2 + O(T+1): compare with translates
of the unit square around lattice points. Only cells within a fixed
distance of the sector boundary can cause a discrepancy, and the
boundary consists of at most two radii and one circular arc of total
length O(T). Its fixed-width neighborhood has area O(T+1), uniformly.
The center and half-open endpoint convention contribute at most the
same boundary error. Möbius inversion over common divisors gives the
number of primitive lattice points

    N(T,theta) = theta*T^2/(2*zeta(2)) + O(T log(2T)), T >= 1.

Indeed the error sum is O(sum_{d<=T}(T/d+1)); the omitted tail of
sum mu(d)/d^2 = 1/zeta(2) costs O(T). Partial summation over radii now
gives the sum of their norms

    W(T,theta) = theta*T^3/(3*zeta(2)) + O(T^2 log(2T)).

Multiplying each norm by floor(R/|u|) is equivalently summing W(R/k,theta)
over integers 1 <= k <= R. Thus the **oriented** longest-edge measure
has cumulative sum

    L(R,theta) = theta*zeta(3)*R^3/(3*zeta(2)) + O(R^2 log(2R)).

The errors sum since sum k^(-2) converges and the leading-term tail is
O(R). At theta=2*pi, L(R,2*pi)=2*S(R), proving the perimeter estimate
using zeta(2)=pi^2/6. In particular, uniformly in theta, L(R,theta)
differs from 2*S(R)*theta/(2*pi) by O(R^2 log(2R)). The same estimates
hold for closed endpoints by monotone limits.

## 2. Choose one sign per slope and close exactly

Take representatives in [0,pi) and put them in increasing angle order.
Reserve the ten unoriented directions represented by

    (1,0), (0,1), (2,1), (2,-1), (3,1), (3,-1),
    (1,2), (-1,2), (1,3), (-1,3).

They are mutually nonparallel. For every other direction take its
longest allowable vector v_i, and set ell_i=|v_i|. We choose signs of
these v_i with final displacement at most 2R in each coordinate and
prefix length discrepancy at most 6R:

    |sum_{i<=j} epsilon_i ell_i| <= 6R for every prefix j.

For clarity here is the floating-variable proof, a specialization of
classical vector balancing. Process the vectors in order. Each
coefficient starts at zero, always stays in [-1,1], and is permanently
frozen when it reaches -1 or 1. The weighted sum of the currently
processed triples (v_ix,v_iy,ell_i) is zero. If more than three
coefficients are unfrozen, the corresponding triples are linearly
dependent; move the unfrozen coefficients along a nonzero null vector
until one hits an endpoint. This leaves the triple sum unchanged and
reduces the number unfrozen to at most three. After the final prefix,
use only the first two coordinates in one further nullspace elimination
if needed, leaving at most two coefficients unfrozen. Round the latter
to their nearest endpoints. The resulting first two sums have absolute
values at most 2R. At the moment any earlier prefix was processed, its
length sum was zero and at most three of its coefficients were not yet
frozen. Each of those can change by at most two, proving the displayed
length discrepancy. For exact rational computation it suffices to use
integer floors of lengths in the triples: the true prefix discrepancy
then differs by at most the number of directions, O(R^2), which still
fits the subsequent O(R^2 log(2R)) bound.

Let d=(d_x,d_y) be the integer displacement opposite the sum of chosen
edges; each coordinate has |d_j|<=2R. We express it as a sum of signed
multiples of reserved directions, at most one per direction. For one
coordinate write d_j=e+2t, where e=0 for even d_j and e=sign(d_j)
for odd d_j. Then |e|<=1 and |t|<=floor(R). Put q=floor(t/5)
and r=t-5q in {0,...,4}. With c=r mod 2,

    a=q+(r-3c)/2,   b=q+c,   t=2a+3b.

Both a and b are integers, and |a|,|b| <= floor(R/5)+2 <= R/4
for R >= 40. The horizontal correction is the sum of e*(1,0),
a*(2,1), a*(2,-1), b*(3,1), b*(3,-1): vertical components cancel
and the horizontal one is e+4a+6b. The vertical correction is the
coordinate-swapped version (so b directions are (1,3),(-1,3)).
Omit zero vectors; negative multipliers merely flip their signs. Each
retained correction has length at most R since the primitive
non-axis reserve lengths are at most sqrt(10)<4. This closes exactly
without parallel edges, changing the maximum available perimeter
by at most 10R.

Sort the resulting closed edge list by directed angle and take partial
sums. It is the counterclockwise boundary of a strictly convex polygon.
To see this, fix any edge. Cross products of its vector with the
remaining vectors in cyclic order are first positive, then negative
(no parallel directions), and sum to zero. There must be both signs,
so every nonempty proper prefix of these cross products is strictly
positive. Thus every vertex other than the endpoints lies strictly on
the same side of each oriented edge. This also proves distinctness
of vertices and absence of intersections, and the construction has
more than two retained directions already for R>=40.

## 3. Angular discrepancy and a quadratic area loss

Let P be this constructed perimeter, so S(R)-10R <= P <= S(R).
Let F(theta) be the total length of its edges with angle in [0,theta).
The cumulative measure on [0,pi) differs from half the corresponding
nonreserved oriented measure by one-half the signed prefix length
sum. On [0,theta) for pi<theta<=2*pi, the difference is one-half the
total signed length sum minus one-half the corresponding signed prefix
with cut theta-pi. The finite reserves cost only O(R). Section 1
therefore gives, for both one-sided endpoint values,

    D := sup_theta |F(theta)-P*theta/(2*pi)| = O(R^2 log(2R)).

Here is why this **does not** cost area of order D*P. Parametrize the
constructed polygon by arclength s in [0,P] starting just before angle
0 in cyclic order (equivalently, start at the smallest edge angle).
Along an edge of angle theta, s lies between the two cumulative
values at theta. Thus |theta-2*pi*s/P|<=2*pi*D/P. Compare its
parametrization gamma with the circle Gamma of circumference P with
the same initial position and tangent angle 2*pi*s/P. Put z=gamma-Gamma.
Then |z'|<=2*pi*D/P almost everywhere, sup |z|<=2*pi*D, and
z(0)=z(P)=0. Using the cross product and counterclockwise 90-degree
rotation J, we have Gamma''=(2*pi/P) J Gamma'. The signed area difference
is

    A(gamma)-A(Gamma)
      = integral cross(z,Gamma') ds + (1/2) integral cross(z,z') ds
      = (P/(2*pi)) integral z' dot Gamma' ds + (1/2) integral cross(z,z') ds
      = -(P/(4*pi)) integral |z'|^2 ds + (1/2) integral cross(z,z') ds.

The first equality is integration by parts for absolutely continuous
closed curves. The second uses cross(z,Gamma')=-z dot J Gamma' and
another integration by parts; the third uses |gamma'|=|Gamma'|=1.
The two final terms are each O(D^2). Multiplying by two gives
P^2/(2*pi)-twice-area <= (2*pi+4*pi^2)D^2. In particular, the area loss
from using P rather than S(R) is at most (S(R)-P)(S(R)+P)/(2*pi)=O(R^4).
This proves the sharpened deficit relative to the exact discrete cap.
Expanding S(R)^2 also proves the stated leading constant and error term.

The same parameterization compares the constructed boundary with the
matched circle in Hausdorff distance O(D), hence O(log(2R)/R) after
rescaling by R^3. This last rate is a guarantee for the constructed
polygons, not an additional claim about the shape of every maximizer.

## 4. A necessity for true maximizers

Let P_* be the perimeter of any maximizer, convex or not. Since its
twice-area is M(R) <= P_*^2/(2*pi), and the constructed polygon
matches S(R)^2/(2*pi) up to O(R^4 log^2(2R)),

    S(R)-P_* = O(R log^2(2R)),

by dividing the corresponding squared deficit by S(R)+P_* >= S(R),
which is of order R^3. Every missing slope decreases the perimeter
cap by at least R/2: if u is its primitive vector and
m=floor(R/|u|)>=1, then R<(m+1)|u|<=2*m*|u|. Thus the number
of missing slopes is O(log^2(2R)). A used but shortened slope loses at
least |u|. For any cutoff T>=1, at most O(T^2) primitive slopes have
|u|<=T, and at most O(R log^2(2R)/T) of the longer slopes can be
shortened. Take T=(R log^2(2R))^(1/3). This proves the claimed
O(R^(2/3) log^(4/3)(2R)) bound on shortened used slopes.

## Prior art and validation boundary

- The earlier Dec 13 internal capsule A256060-squared-edge-0-to-100
  computed finite optima and proved finite structural bounds. This
  work is all-R asymptotic theory, not a repeat of those calculations.
- The official [statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a256060.lean)
  and [proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a256060.lean)
  are already on main. The latter credits @zebramaster and refutes the
  finite reported table; the asymptotic problem is not that Lean target.
- [Bárány and Enriquez, Jarník's convex lattice n-gon for non-symmetric norms](https://arxiv.org/abs/0911.4361)
  gives the related minimum-perimeter/limiting-shape theory. Neither
  its objective nor the usual inclusion of antipodal edges matches
  the present maximum-area one-edge-per-unoriented-slope constraints.
- [Bárány and Doerr, Balanced Partitions of Vector Sequences](https://arxiv.org/abs/math/0405335)
  is a primary source for the classical prefix vector-balancing method,
  crediting Bárány and Grinberg (1981). The special use here preserves
  both drift and length discrepancy before the exact lattice closure.
  No priority claim is made over all literature.

Core.lean formally checks the arithmetic of signed completion,
the reserve nonparallelism and lengths, and the finite arithmetic
discrepancy & missing-slope implications; the geometric, lattice-point
and limiting arguments above are paper proofs, not full Lean proofs.
The replay is an independent exact-integer/rational implementation,
with a separate convex hull and shoelace verifier, not an official
stock check or certification of exact maxima.
