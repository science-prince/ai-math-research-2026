# A shortest-edge obstruction in the integral perfect cuboid problem

Related to [MO 141744](https://mathoverflow.net/questions/141744) and the [Left to Solve statement](https://lefttosolve.com/p/mo-141744). This is a conditional geometric restriction, **not** a proof of nonexistence, and no priority claim is made.

## 1. Exact result

Suppose b,y,z,U,V,Y,R are natural numbers, 0 < b ≤ y ≤ z, and

    b²+y²=U²,   b²+z²=V²,   y²+z²=Y²,   b²+y²+z²=R².

Then **b³⁸ > 16 z²³** (Shape32.shortest). No primitivity, oddness, or restriction on factors is needed. In particular, any shortest edge grows at least on the scale of the longest edge to the power 23/38, instead of the immediate square-root scale from one face.

The underlying idea is to use three integer gaps obtained by adding the same square b². A new integer E is forced very close to 8Cr² if the box is sufficiently elongated. The proof has to consider both a nonzero error and the exact resonance E=8Cr². Merely observing that a small nonzero integer cannot exist would not suffice.

## 2. The reciprocal gap identity

Write B=b². Define three positive gaps

    g=R−Y,   h=V−z,   s=U−y.

All symbols in Sections 2–5 are local to this derivation. In particular, V above is the original face diagonal; below we use W for a product. The factorizations

    B=g(g+2Y)=h(h+2z)=s(s+2y)

give 0<g<h≤s≤b. As y≥b≥s, 2s²<B. Put

    r=h−g,   S=gh,   L=h²−g²,   D=s²+L,   W=Ss,   K=S²−s²L.

Thus r≥1, 0<L<s², D<B. The identity y²+z²=Y² gives

    K B² = W²(2B−D).                                              (1)

For example replace 2y,2z,2Y in the triangle by B/s−s, B/h−h, B/g−g, respectively, and multiply by W². Consequently K>0, s²L<S², and L<g² by s≥h. We will use

    h²<2S,   S≤h²,   r²≤S,   rh≤L,   L²=4Sr²+r⁴.                (2)

## 3. Two more integers, not real approximations

From (1), B² divides W²(2B−D)², so B divides W(2B−D), hence also WD. Set C=WD/B. This is a positive integer, and

    W²<KB<2W²,    KD+C²=2WC.                                     (3)

The second identity is (1) multiplied by D/B², with C substituted. In particular

    E=2SC−Ks,    Es=KL+C².                                        (4)

So E is also a positive integer. The inequalities W²<KB and CB=WD imply CW<KD<2Ks². Cancel s, multiply by sL and use s²L<S² to get

    CsL<2KS.                                                       (5)

We will need the two size bounds

    BKr<2h⁷,    B²C²r³<4h¹³.                                     (6)

Indeed BKL<2S²s²L<2S⁴. Also CB=SsD<2Ss³, whence B²C²L³<4S²(s²L)³<4S⁸. Now use rh≤L and S≤h² for both.

## 4. Integer residue and its zero case

Multiply the second relation in (4) by s and insert the first to get E(s²+L)=C(2SL+Cs). Multiplying by L, and using (2) and K+s²L=S², gives the exact residue equation

    (E−8Cr²)(s²+L)L=C(CsL+8Kr²−30Sr⁴−8r⁶).                      (7)

We claim that at least one of the following holds:

    I.    S≤32CK.
    II.   S≤128Cr⁴.
    III.  S≤32Kr² and r²≤K.

If L²≤K then (2) gives S≤K and I follows. Otherwise (s²+L)L=S²+L²−K>S². If E>8Cr², the integer on the left of (7) multiplying (s²+L)L is at least 1. Discard the negative terms on the right, use (5) and r²≤S, and obtain S²≤10CKS. This implies I. If E<8Cr², reversing sign and dropping the two nonpositive terms gives S²≤38CSr⁴, implying II.

**The exact resonance.** Suppose E=8Cr². Then (7) gives CsL+8Kr²=30Sr⁴+8r⁶. Comparing with (5) yields K≥r⁴≥r². We also have Ks=2C(S−4r²). Multiply the resonance identity by 2(S−4r²) and use s²L=S²−K. Expansion gives

    K²+64Kr⁴+60S²r⁴ = KS² + 16KSr² + 224Sr⁶ + 64r⁸.            (8)

Suppose S>32Kr². Then K+64r⁴≤65K<16Sr²; (8) implies K<60r⁴. Since r²≤S, the last two terms in (8) sum to at most 288Sr⁶.

* If K≥18r⁴, the three terms after KS² on the right total at most 32KSr²<S². Hence the right side is <(K+1)S²≤60r⁴S², impossible. Here integrality of K gives the unit gap.
* If K<18r⁴, use K≥r⁴ to bound those same terms by 304KSr²<10S². The right side is <(K+10)S²≤60r⁴S², also impossible.

This proves III, and settles equality without assuming that the residue is nonzero. See Shape32.rigidity, Shape32.resonance, Shape32.resid and Shape32.obstruction.

## 5. Eliminating the parameters

In all cases B⁴<2¹⁹ h²³, with room in the constants:

* In I, h²<64CK. Square, multiply by B⁴ and use (6), discarding positive powers of r≥1. This gives B⁴h⁴ < 64²·16 h²⁷.
* In II, h²<256Cr⁴, so h⁶ < 256³C³r¹² ≤ 256³C⁸r¹². Multiply by B⁸ and use the fourth power of the second bound of (6), obtaining B⁸h⁶ < 256⁴h⁵². This gives B⁴ < 2¹⁶ h²³.
* In III, h²<64Kr² and r²≤K, so h<8K and h⁵<2¹⁵ K³r⁴≤2¹⁵(Kr)⁴. Multiply by B⁴ and use the fourth power of the first bound of (6). This gives B⁴ h⁵ < 2¹⁹ h²⁸.

Finally 2hz<B, so

    16 z²³ B⁴ < (2hz)²³ < B²³.

Cancel B⁴ to get the theorem. This uses only integer comparisons and exact identities; the Lean code has no floating-point operations or enumerated cutoffs.

## 6. Consequences for the complementary-divisor H2

Use fresh notation X,d,e,f and assume

    0<f<e≤d<X,   d|X², e|X², f|X²;
    u=X²/d−d,  v=X²/e−e,  w=X²/f−f;
    2|u, 2|v,  u²+v²=w².

No other hypothesis is needed for Shape32.triangle. Put b=u/2, c=v/2, z=w/2. The triangle ensures 2|w, and b≤c. The cuboid is recovered exactly because

    X²+b²=(d+b)²,   X²+c²=(e+c)²,   X²+z²=(f+z)²,   b²+c²=z².

All edges are positive. If m and M are their minimum and maximum, 16M²³<m³⁸. In particular any triangle must obey all five inequalities in Shape32.Band:

    5²³ X⁸ < (14f)²³,                 5³⁸ X²³ < (8(X−d))³⁸,
    2⁴² X²³ < u³⁸,                    2¹⁹ v²³ < u³⁸,                v²³ < 2¹⁹ X³⁸.

The last three follow by comparison of edges. For the first two:

* Write R=f+z. Then 12z<17M and 15R<26M by z²≤2M² and R²≤3M². Thus 20(z+R)<63M. Multiply by f, use X²=f(z+R), and raise to the 23rd power. Since 16M²³<X³⁸ and 5²³·63²³<16·20²³·14²³, the lower bound on f follows.
* Put t=X−d. Then 2d(b−t)=t². If 12t≤7m, we would have 12d≥5m and 12(b−t)≥5m, giving 144t²≥50m²>49m²≥144t². Hence 7m<12t. Combine this with 16X²³<m³⁸ and 5³⁸·12³⁸≤16·7³⁸·8³⁸.

Equivalently, the entire triple lies inside the interval

    (5/14) X^(8/23) < f < e ≤ d < X − (5/8) X^(23/38).

The official-draft H2 also requires X odd, e²<2f², 4|u,v, a primitive gcd, and three simultaneous prime-power sieves. These are **not** needed to derive this band. The final declaration Shape32.bandEquivalence proves that the exact H2 text copied from the parent draft is equivalent to imposing these five additional inequalities on the remaining search. It does not assert that the search is empty.

**Scope.** No unconditional nonexistence proof, no claim about the full set of surviving parameters inside the band, and no assertion of official validation or acceptance. This branch is logically independent of the earlier bound on exact prime powers of primitive edges.
