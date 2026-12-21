# Midsquare centered-circle local existence

## Scope and geometry

For a fixed **positive rational** radius R, consider the circle
(u²+v²=R²) centered at the center of a unit square, with u=x−1/2 and
v=y−1/2. Write Q_ab=(u−a/2)²+(v−b/2)² for a,b in {−1,+1}.
Call a point p-local if all four Q_ab are squares of **nonzero** Q_p
elements. The tests below determine whether this circle has such a
point at any prime. They are not a rational point construction.

In the orthogonal equal-diagonal model, normalize the diagonal length
to one, give the two pairs of axial endpoints coordinates x,x−1 and
y,y−1, and the four side-length squares are the four Q_ab. The
distance between the two diagonal midpoints is hypot(u,v). Imposing
rational R is an extra hypothesis in the centered-circle theorem; the
official theorem does not assume it. If x,y lie in (0,1), the
quadrilateral is convex, but local places do not impose the real
interior constraint.

This is a new slice considered separately from the prior project
side/affine/parabola stages. [Exact live problem](https://lefttosolve.com/p/mse-4806891)
and [original question](https://math.stackexchange.com/questions/4806891/does-there-exist-a-midsquare-with-natural-sides-and-diagonal).
No stock official proof.

## Small primes, and an extra squared-radius extension

At 2 the exact test is v₂(R)≤−3, and at 3 it is v₃(R)≤−1.
For background, the primitive side-and-coordinate residue test of R15
gives the following exact condition for x,y at p=2,3:
if a≤c are their ordered valuations and k=2 at 2, k=1 at 3, then
a≤−k and c≥a+k. Necessity follows by scaling the side and both
coordinates to an integral primitive triple and checking residues mod
16 and 3 respectively. Sufficiency follows since all normalized
distance squares are 1 mod 8 or 1 mod 3. This includes zero coordinate
by setting its valuation to infinity.

At 2, choose x of valuation a≤−2. The centered u still has valuation a.
If a=−2, then y has valuation at least 0, so v has valuation −1;
after division by 2^(2a), u²+v² is 5 mod 8 and not square. If a≤−3
then v has valuation at least a+2, so v₂(R)=a. Conversely, choose
u=R,v=0 when v₂(R)≤−3; the x,y cone holds. At 3 the center offsets
have valuation 0; the smaller centered valuation is a≤−1 and the
other is at least a+1. This forces v₃(R)=a and the same axial
choice proves sufficiency.

In fact for arbitrary positive rational squared radius S, without
requiring rational R, the 2-adic possibilities are exactly S with
valuation −4 and normalized residue 5 mod 8, or a nonzero Q₂ square
with valuation ≤−6. The new first band is realized by taking v=−1/2
and u²=S−1/4: this last quantity has normalized residue 1 mod 8.
The second band uses the axial choice as above. At 3, S must be a
Q₃ square with valuation ≤−2; this is both necessary (normalized
leading square unit) and sufficient.

## Odd primes: exact decision by mod p or p²

1. If v_p(R)<0, take (u,v)=(R,0); all Q_ab/R² are 1 mod p. Hence
   local at every odd prime with such a pole.
2. If p=1 mod 8, local for every R. Choose ι in Z_p with ι²=−1.
   Write z=u+ιv,w=u−ιv, so zw=R² and
   Q_c=(z−z_c)(w−w_c), where z_c,w_c are the centered corner coordinates
   in this split basis. All z_c,w_c are units and the ratios of any two
   w_c belong to {±1,±ι}, all squares here. Put z=p^(−2N)Z with
   suitable unit Z so −Zw_c is a square unit for every c. For N large,
   w=R²/z is small, and Q_c/p^(−2N) is congruent to −Zw_c mod p.
3. For p=3 mod 4, or p=5 mod 8, assume v_p(R)≥0. Enumerate the
   circle over F_p and keep residues whose four Q_c are squares
   **including zero**. The exact refinements are:
   - p=3 mod 4: any kept residue lifts; there is a point iff the list
     is nonempty.
   - p=5 mod 8: any kept residue with 0 or 1 zero distances lifts.
     For one with 2 zeros, let z₀ equal the split z_c of the first
     corner and w₀ the split w_d of the other, using the unique
     Hensel lift to Q_p of whichever square root of −1 was chosen
     mod p. This residue lifts iff R²≡z₀w₀ (mod p²). There are
     no candidates with more than 2 zeros.

### Necessity that the coordinates are integral in case 3

For p=3 mod 4 there is no cancellation in u²+v² at the smaller
coordinate valuation, because −1 is not a square residue. Therefore
u,v integral. At a split p=5 mod 8, a pole in either z,w forces the
other to have positive valuation (since zw=R² is integral). If z is
the pole, the ratios Q_c/Q_d reduce to w_c/w_d across pairs, among
which is ±ι, a nonsquare unit since p=5 mod 8. This contradicts all
Q_c being squares. If instead w is the pole, interchange their roles.

### Lifts for p=3 mod 4

A zero residue Q_c forces the point to be exactly that corner residue,
as the norm in this field is anisotropic. Thus two zeros cannot occur.
A kept corner residue requires 2 square mod p (the opposite corner
is at squared distance 2), and R²≡1/2. Choose the centered radial
representative of that corner with coordinate magnitudes R/√2 and
appropriate signs, choosing the square root of 2 to obtain the desired
corner residue. Its corner norm is 2(R/√2−1/2)², a nonzero square;
it cannot vanish because a rational R cannot have R²=1/2. The other
norms are square units by their residues.

With no zeros, lift the circle in one coordinate whose derivative is
nonzero. The only possibly singular residue is (0,0), for which the
actual choice (R,0) has the same residue. All norm residues remain
square units.

### Lifts for p=5 mod 8

The split corner z-coordinates are pairwise distinct, and likewise for
their w-coordinates. A point with z_c and w_c simultaneously from
one corner would be at that corner residue with R²≡1/2, impossible
because 2 is a nonsquare (R is integral and R² a square).
With no zeros, lift a nonsingular circle residue (in z or w); the
origin does not qualify since Q_c=1/2 there. With just one zero,
suppose it is from z≡z_c. Choose z=z_c+p²t, t a unit chosen so
t(w−w_c) has nonzero square residue, and set w=R²/z. The unknown
unit character of w−w_c is fixed by its residue; the Q_c lift
therefore has valuation 2 and square normalized unit, while all
other norm residues are fixed nonzero squares. For a zero from w,
interchange z,w.

For two zeros, z₀=z_c and w₀=w_d with distinct corners. Let
Z=z−z₀, W=w−w₀, A=w₀−w_c, B=z₀−z_d, all A,B units. Exactly the
two zero-residue norms are Z(A+W) and (B+Z)W. Because (A+W)/A
and (B+Z)/B are square units, their being nonzero squares is
equivalent to Z=a²/A, W=b²/B with a,b in p Z_p nonzero. This forces
R²−z₀w₀ divisible by p².

Conversely, let Δ=R²−z₀w₀ be divisible by p². Since z_c w_c=z_d w_d=1/2,
α=w₀/A=z₀/B is a unit. The circle equation is
Δ=α(a²+b²)+a²b²/(AB). For any b in p Z_p, the last mixed term may
be absorbed by replacing a by a'=a√(1+b²/(αAB)); the square root
exists and is a unit. Now choose a',b nonzero in p Z_p with
a'²+b²=Δ/α. This is always possible by writing the latter as the
product (a'+ιb)(a'−ιb), choosing the first factor of valuation 1
and the other divisible by p, and avoiding the finitely many choices
where the two factors are equal or negatives. If the target is zero,
choose the second factor zero; a',b are still nonzero. Undoing the
unit rescaling gives both desired nonzero squares while preserving
the residues of the other norms.

## Consequences and replays

For a nonnegative valuation at the indicated prime:

- p=5 requires and admits R≡±3 mod 25; all four allowed mod-5
  coordinate residues have two zeros and exactly one squared-radius
  residue, 9 mod 25, survives.
- p=7 allows R≡0 or ±2 mod 7; p=11 allows R≡±5 mod 11.
- p=13 allows R≡±1 mod 13, or R≡±50 mod 169. The mod-13 squared
  radius rows 1 and 4 have eight one-zero and four two-zero points
  respectively. The latter row lifts exactly at 134 mod 169.

The radius R=1/48 has 2- and 3-adic points and qualifies mod 5,
but fails mod 25, hence has no Q₅ point. Its real circle lies inside
the square, so no real domain issue is involved.

A global necessary condition for rational R=a/b in lowest terms:
no odd prime p≡3 mod 4 divides b²+2a². Such p is automatically
coprime to b. Both opposite pairs of squared distances sum to
2R²+1, forcing all four roots zero modulo that p by anisotropy.
A point cannot reduce to all four corners. This rules out even
exponents too: e.g. for R=1/624 the integer b²+2 already is the sum
473²+407², yet its factor 11 prevents four distances.

Lean 4.33.1 checks nine finite tables and residue statements without
extra axioms. Python independently tests complete mod-p² projections
on eleven primes (including the full finite p=5 and 13 projections)
and checks four explicit constructive double-zero lifts modulo p⁸,
with their valuations and square unit residues. General p-adic lifts,
the integral-to-primitive argument and the centered representation are
paper arguments, not stock Lean formalization of the original target.

Reproduction:
    lean CenteredCircleLocal.lean
    python3 -B verify.py
    sha256sum -c SHA256SUMS
