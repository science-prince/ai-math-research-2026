# Seventh-power differences: exactly which fixed gaps pass every congruence?

[Left to Solve A230563](https://lefttosolve.com/p/oeis-a230563), step R2.H1, n=7. This is a local classification, not an integer solution or a proof of the full step. No priority or official verification claim.

Let g,h be positive integers. Call the pair **admissible** if for every positive integer M there are integers c,b with

    (c+g)⁷−c⁷ ≡ (b+h)⁷−b⁷ (mod M).                           (1)

One can impose c>0, c+g≤b and 7h<b: after obtaining residues, increase c and then b separately by multiples of M. Actual equality as in R2.H1 requires admissibility. The converse is not asserted.

## 1. The rule

At each prime p swap g,h if necessary for this prime only. Write

    g=p^(e+k)G,    h=p^e H,    e,k≥0,   p∤GH,    u=G/H mod p.

If k=0 either orientation works. Then (1) is possible for every M **if and only if** all the following local tests pass:

1. If p≡1 (mod 7), there is no restriction.
2. If p=7, require u=1. Either k=0, or k≡0 or 5 (mod 6) and e≥⌊k/6⌋+1.
3. Otherwise require 6|k and e≥k/6. At p=3 additionally require u=1, even if k=0.
4. For p=13 and k>0 disallow u=4,9; for u=1,12 require e≥k/6+1.
5. For p=19 and k>0 disallow u=2,3,14.

Only the primes dividing 21gh need inspection. In particular the test depends not only on the reduced ratio but also on the common scale. For example 64:43 itself fails at 2, whereas (128,86) passes every modulus, agreeing with the earlier individual fixed-gap result. The test for (13⁷,13) fails only at 13; (13⁸,13²) passes. The test for (7⁷,7) fails only at 7; (7⁸,7²) passes.

## 2. Reduction over the p-adic integers

Solubility of (1) for all moduli is equivalent to solubility over every ℤₚ, by compactness of the nested nonempty closed solution sets modulo pⁿ in ℤₚ², and the Chinese remainder theorem. Put

    Φ(X,Z)=7X⁶+21X⁵Z+35X⁴Z²+35X³Z³+21X²Z⁴+7XZ⁵+Z⁶.

This is homogeneous of degree 6, with ZΦ(X,Z)=(X+Z)⁷−X⁷. Dividing c and b by H, a p-adic unit, and cancelling the common gap factor gives

    r Φ(x,rz) = Φ(y,z),          r=p^k G/H,    z=p^e.           (2)

Dividing x,y,z by their common power of p and using homogeneity, we may seek a primitive triple (x,y,z) with z=p^s, 0≤s≤e. Conversely multiplying such a triple by p^(e−s) gives a solution at the original scale. The tests below provide actual p-adic lifts, not merely residue matches.

For p≡1 (mod 7), Φ(Y,1) has a simple root: take Y=1/(ζ−1) for ζ of order 7 in the residue field. Indeed the six nonidentity seventh roots give six distinct roots of this sextic. Take s=0. For k>0 put x=0, for k=0 put x=rY. In each case solve for y by lifting from the simple root Y; for the latter case both sides initially vanish modulo p.

## 3. Unequal valuations off 7

Suppose p≠7, p≢1 (mod 7), k>0. Over the residue field, Φ(Y,Z) vanishes only at (0,0): for Z≠0 the seventh-power map is injective, and for Z=0 the expression is 7Y⁶. Thus (2) forces y,z divisible by p and x a unit. Comparing valuations gives

    k = 6t,     t=min(vₚ(y),s)≥1,

using vₚ(0)=∞. In particular e≥t. Write y=p^t Y, z=p^t Z, u₀=G/H. Cancelling p^(6t) yields

    u₀ Φ(x,p^(7t)u₀ Z) = Φ(Y,Z),
    7u x⁶ ≡ Φ(Y,Z) (mod p),      x a unit,    Z=p^(s−t).     (3)

If p=2,3 then Φ(Y,Z)≡1 for every primitive pair (Y,Z). This follows from the seventh-power map being the identity for Z≠0 and from 7Y⁶ otherwise. Hence u=1, automatic at 2. Conversely take s=t, x=1, lift Y from 0 by simple derivative 7 in Φ(Y,1).

For p≥5, p≠7, the derivative of (3) in x modulo p is 42ux⁵≠0. A solution to the congruence with Z=1 therefore suffices at s=t. If none exists and e≥t+1, the only remaining possibility is Z≡0, i.e. u a sixth power, which suffices by taking s=t+1 and lifting x. Section 5 verifies precisely these two finite-field tests, giving the exceptions at 13 and 19.

## 4. Equal valuations and the prime 7

For k=0, p≠7, reduce (2) at s=0 and substitute x=rX. The test is

    u⁷ Φ(X,1)=Φ(y,1) (mod p)                                  (4)

with at least one nonzero derivative sufficient to lift. At p=2,3 primitivity and Φ≡1 on primitive pairs show u=1 is necessary also if s>0: then at least one of x,y is a unit, hence both. Conversely X=y=0 works with derivative 7. All remaining p≠7, p≢1 (mod 7) have a simple witness by §5.

At p=7, Φ(x,z)≡z⁶ (mod 7). When z is divisible by 7 and x a unit, Φ(x,z)/7≡x⁶≡1 (mod 7), with derivative 6x⁵ modulo 7. More generally v₇(Φ(y,z)) equals 6v₇(y)+1 when v₇(y)<s and 6s otherwise; the remaining unit in either case is 1 modulo 7.

If k=0 and s=0, equation (2) immediately forces u=1. If k=0 and s>0, one of x,y must be a unit and then both are, again forcing u=1. For sufficiency take s=0, x=0. Solve (Φ(y,1)−r⁷)/7=0, a polynomial over ℤ₇ since r≡1, lifting y from 0. Its derivative at 0 is 1 and r⁷≡1 (mod 49).

If k>0, necessarily s>0, and y cannot be a unit since the left valuation is at least k+1. Hence x is a unit. The left valuation is k+1 with remaining unit u. The right valuation formula gives precisely u=1 and either k=6t with s>t≥1 or k=6s−1. For k=6t use s=t+1, y=7^t. After cancelling 7^(6t+1), solve

    u₀ Φ(x,7^(7t+1)u₀)/7 = Φ(1,7)/7.

For k=6s−1 use y=0 and solve u₀ Φ(x,7^(7s−1)u₀)/7=1. Both lift x from 1 by derivative 6u modulo 7. This proves precisely test 2.

## 5. Finite-field checks and a uniform geometric bound

Here p≥5, p≠7, p≢1 (mod 7). For all 70 such primes through 441 the two independent programs finite.py and independent.cpp test 14,310 unit classes each for (4), and 14,310 for (3). The former uses sets of value ratios and inverse sixth powers; the latter directly scans pairs with the expanded polynomial and derivative. All classes have a simple witness in (4). In (3) the classes missing at Z=1 are 1,4,9,12 for p=13 and 2,3,14 for p=19. Exactly 1,12 at p=13 are recovered at Z=0.

Let p>441. For (3) consider the plane sextic Φ(Y,Z)=7uX⁶. It is smooth because a singularity requires X=0 and a multiple projective root of Φ, impossible by the six distinct seventh roots other than 1 over the algebraic closure. Thus the curve is geometrically irreducible by Bézout, and has genus 10. Hasse–Weil supplies more than six points, so one has Z≠0 and hence also X≠0 by injectivity of the seventh-power map on the residue field. Scale to Z=1.

For (4) write λ=u⁷. When λ=1 take X=y=0. Otherwise consider λΦ(X,Z)=Φ(Y,Z). The six points at infinity are smooth by the squarefree leading form λX⁶−Y⁶. The five critical points of f(X)=Φ(X,1) have X=1/(ζ−1) for nonidentity sixth roots ζ, since f'(X)=7((X+1)⁶−X⁶). They are simple as derivative roots. Their values are 1/(ζ−1)⁶; the denominators for orders 2,3,6 are respectively 64,−27,1, with multiplicities 1,2,2. A singularity requires λ equal to a ratio of two distinct such denominators. Each such nonidentity ratio occurs for only one ordered pair of denominators: all six unordered products with repetition are distinct modulo p, since differences have no prime factors greater than 37 (finite.py). Thus there are at most four geometric singularities. Each is an ordinary node, because the quadratic term is diagonal with both coefficients nonzero in odd characteristic.

The sextic is reduced as repeated components would give infinitely many singularities. If reducible over the algebraic closure, a component of degree d and its complementary curve of degree 6−d intersect with total multiplicity d(6−d)≥5. These intersections must be nodes, contributing only one each, which contradicts the bound of four. Consequently the normalization is geometrically integral and smooth of genus at most 10. Hasse–Weil gives at least p+1−20√p>14 points. At most eight lie above nodes and at most six above infinity, leaving a smooth affine point as required.

For standard geometric inputs see Piotr Achinger's [Algebraic Geometry notes, Theorem 13.1.1](https://achinger.impan.pl/ag2026/notes-apr21.pdf#page=66) for Hasse–Weil and [Example 19.4.3](https://achinger.impan.pl/ag2026/notes-apr21.pdf#page=108) for Bézout. The genus bound also follows from the degree-six arithmetic genus (6−1)(6−2)/2=10 by normalization.
