# A projectively scaled exclusion for the seventh-power pair problem

Let 0<c<a≤b<d be positive integers with a⁷+b⁷=c⁷+d⁷. Define T=gcd(a−c,b−c,d−b) and D=gcd(a,b,c,d). Then the following are necessary:

    b−c > 100000 T,                                         (R)
    d/D < 2 ((b−c)/T)².

In particular all rays of integer gap triples whose middle span, after dividing the gaps by their gcd, is at most 100000 are excluded. These are not cutoffs on the bases themselves. This computer-assisted result is a partial obstruction for A230563 R2.H1, not a full proof, official verification or priority claim. The additional assumption 7(d−b)<b is unnecessary.

## 1. Primitive scaling and the two representations

Put t=T/D, x=c/D and

    g=(a−c)/T,   h=(d−b)/T,   w=(b−c)/T.

Then gcd(x,t)=1: a common divisor would divide a/D,b/D,c/D,d/D. We have w≥g>h>0, since at the same positive step the seventh-power difference strictly increases with the starting point. With δ=g−h the equation reads

    (x+tg)⁷+(x+tw)⁷ = x⁷+(x+t(w+h))⁷.                         (6)

For brevity let Φ be the homogeneous polynomial of LOCAL.md. Taking differences in either order and cancelling t gives

    g Φ(x,tg)=h Φ(x+tw,th),
    w Φ(x,tw)=(w−δ) Φ(x+tg,t(w−δ)).                         (7)

Thus the pairs (g,h) and (w,w−δ) share the same difference δ. This step avoids assuming that rescaling the gaps alone preserves integral solubility.

## 2. Necessary arithmetic filters

Fix either pair (u,v) in (7). For p∤t the four original bases divided by Dt are integral in ℤₚ. Hence the **necessary** valuation conditions of LOCAL.md apply to (u,v). For p|t the starting arguments x and x+t·(another gap) are units congruent modulo p. Both Φ factors in the corresponding equality reduce to 7x⁶ modulo p. At p=7 divide both factors by 7 first; they then reduce to x⁶ modulo 7 because their second arguments are multiples of 7. Thus vₚ(u)=vₚ(v) for every p|t, with equal unit residues modulo p. These facts also give u≡v modulo each of 2,3,7. For p∤t the latter follows from y⁷≡y in those three residue fields. Consequently 42|δ.

Assume for contradiction that w≤100000. For u≤100000 define its key as follows: drop factors p≡1 (mod 7); retain the factor 7 with its full exponent; for each other prime retain the exponent modulo 6. Then each pair in (7) has equal keys. Indeed valuation differences for p≠7, p≢1 (mod 7) are multiples of 6. At 7 unequal valuations force the larger to be at least 6, impossible since 7⁶=117649. The unit after stripping all factors of 3 is also the same modulo 3 on both sides, including when p=3 divides t. No use of the sufficiency, Hasse–Weil or counting theorem of LOCAL.md is needed for these necessary tests.

For each positive multiple δ of 42 below 100000, list all integers g with δ<g≤100000 for which g and g−δ have equal keys and equal 3-free units modulo 3. Every candidate is among the pairs g≤w from this single list, with repetition permitted. No minimality, coprimality of the gaps or primitivity of any vector is used to discard items from the list.

## 3. Simultaneous modular witnesses

For each such triple seek a prime q>7 with q∤δ such that

    (X+g)⁷+(X+w)⁷−X⁷−(X+w+h)⁷ ≠ 0  (mod q)                 (8)

for **every** X modulo q. Such a prime rules out all positive rational scalings x/t. Indeed if q|t, (7) forces q|δ, impossible. Thus t is invertible modulo q and (6) would yield a root X=x/t. Equivalently, the primitive rational-root denominator must divide the leading coefficient 7δ of the degree-six polynomial in (8).

Two exact finite programs independently give these numbers:

* 2380 positive multiples of 42, maximum list size 2770;
* 1,549,396 list members across the buckets;
* 776,505,346 unordered pairs allowing repetition;
* 17,729,222 survive tests through q=47 and 183,865 through q=101;
* all are excluded by some q≤239.

The first program, rays.cpp, removes split-prime powers by sieving and then divides out sixth powers of 2,3,5 (no other prime has sixth power ≤100000). For q=11,…,101 it groups all shifts r and arguments Y by the value of (Y+r)⁷−Y⁷. Pairing entries with equal values lists exactly the permitted residues w=Y₂−Y₁ for (g,h). Every remaining triple is checked by scanning X directly until a witness is found; an unresolved case fails the program.

The second program, second_rays.cpp, factors each integer using a prime-factor sieve and builds keys from the valuations. For q=11,…,47 it evaluates (8) directly in reverse residue order and forms bit masks of all permitted column indices for a row. Intersections retain only survivors. It checks those individually by direct evaluation up to q=239, stopping with failure on any unresolved triple. The reported exclusions for every prime from 53 through 101 agree exactly between the programs. rays_compare.py verifies all common buckets and totals. Bounds on indices: residues appearing before modular evaluation are below 3q, products of reduced residues are at most a small multiple of q², and even the first program's unused fallback cap 3001 fits signed 32-bit for these products. The 2D and 3D tables for q≤101 are small. Totals use signed 64-bit. No floating arithmetic or heuristic cutoff is trusted.

## 4. A complementary height estimate, without computation

We prove the stronger divisibility 6t|δ. Expanding (6), cancelling t and putting Cⱼ=gʲ+wʲ−(w+h)ʲ gives

    7δx⁶ + 21t C₂x⁵ + 35t² C₃x⁴ + 35t³ C₄x³
      +21t⁴ C₅x² +7t⁵ C₆x +t⁶ C₇ = 0.

This shows t|7δ since gcd(x,t)=1. If 7|t, divide through by 7; the last coefficient t⁶/7 is still divisible by t, so in every case t|δ. Now divide the displayed identity by t. If 2|t then x is odd and C₂=g²−h²−2wh is even because δ is even. Reduction modulo 2 forces δ/t even. For 3|t use 3∤x and 3|21 to force 3|δ/t. When either prime does not divide t the assertion follows directly from 42|δ. Hence 6t|δ.

Let d₀=d/D=x+t(w+h). The increasing derivative on the two intervals gives 7tg x⁶ < 7th d₀⁶. Therefore

    δ d₀⁶ < g (d₀⁶−x⁶) ≤ 6 g t(w+h) d₀⁵.

Using 6t≤δ and 0<h<g≤w yields d₀<g(w+h)<2w². This independent height inequality does not replace the simultaneous witnesses in §3.
