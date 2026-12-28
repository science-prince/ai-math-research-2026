# Linear auxiliary multiplier for the even cubic Pillai branch

Date: 2026-12-28. Target lefttosolve.com/p/mse-3202090.R1.H2.R3.H1. This is a paper/exact-computation stage, not a proof of the entire target or an official checker result.

## Setup and divisibility for a fixed exponent

Suppose p>q are odd primes and p³−p=q^m−q, where m≥14 is even and 3∤m. Since q divides p(p−1)(p+1) and q≠p, choose a sign ε∈{+1,−1} with q | (εp−1). Put X=εq and Y=εp. Then

    Y³−Y+X = εq^m,        q^m | (Y−1)^m.

The quotient-ring remainder R_n(X,Y) of (Y−1)^n on dividing by the monic polynomial Y³−Y+X has degree ≤2 in Y. Evaluate at the same X,Y throughout. For every n≥m,

    R_n(X,Y) ≡ (Y−1)^n ≡ 0 (mod q^m).

This uses the fixed exponent m in the modulus, not n. Consequently integer linear combinations of R_m,…,R_(m+d) all retain divisibility by q^m. Write R_n=B_n+A_n Y+C_n Y². Starting at (1,0,0), the recurrence is

    (B,A,C) ↦ (−B−XC, B−A+C, A−C).

The absolute sizes satisfy q^m=p³−p+q < p³ < 2q^m: the first inequality is p>q; the second follows from q^m=p³−p+q > p³/2 since p≥2.

## Exact coefficient format

Reduce Y^k by replacing Y^3 with Y−X: each path skips 2 degrees with coefficient +1 or skips 3 degrees with coefficient −X. A path ending at degree j with a skips of 2 and i skips of 3 has k=j+2a+3i and coefficient (−1)^i X^i. In the binomial expansion of (Y−1)^n the total coefficient sign is (−1)^(n−k+i)=(−1)^(n−j). Thus each row has uniform coefficient sign and at positive Q its absolute scalar value is its full absolute-coefficient sum at Q. For j=2 every ordered sequence of skips is valid (before the final skip the degree is ≥4). Therefore, for r=n−3i−2≥0,

    [X^i] C_n = (−1)^n sum_(a=0…floor(r/2)) binom(n,r−2a) binom(i+a,a).

The coefficient is zero for i<0 or r<0. For any row j and exponent i, 3i+j≤n. This inequality follows from k≤n even for j=0 or 1 where some paths are invalid.

For n=m=3h+2 (m≡2 mod 6), the leading coefficient of C_m is +1 at X^h; the coefficient of C_(m+1) there is −(m+1), so the fixed combination

    F_m = (m+1) R_m + R_(m+1)
        = rem[(Y−1)^m (Y+m)]

has zero coefficient at X^h Y². At X^(h−1) Y² its coefficient is positive and equals

    u := binom(m,3)+mh,
    v := binom(m+1,4)+h binom(m+1,2)+binom(h+1,2),
    c := (m+1)u−v
       = 3 binom(m+1,4)+h binom(m+1,2)−binom(h+1,2).

For j<2 the weight 3i+m j is at most n+(m−1)j≤2m for both n=m and n=m+1. For the leading j=2 monomial of F_m, weight is 3(h−1)+2m=3m−5>2m. The j=2 terms below X^(h−1) have smaller weight. For m≡4 mod 6 use R_m alone, with leading j=2 index h=(m−2)//3 and coefficient binom(m,2)+h+1. The same weight argument applies. The batch applies R_m alone first to both classes.

## Fixed-threshold certificate

Let T=1000 and Q=T³. Suppose q≥Q. For a candidate with leading monomial cX^bY², define w*=3b+2m, where b=h or h−1. For any lower nonzero monomial aX^iY^j of weight w=3i+mj≤w*, its absolute ratio to the lead is bounded by

    |a/c| q^(i−b) p^(j−2)
    ≤ |a/c| (q^(1/3))^(w−w*)
    ≤ |a/c| T^(w−w*).

Indeed j≤2 and p>q^(m/3), hence the nonpositive power of p is bounded from above by the corresponding power of q^(m/3). The argument uses absolute values and is independent of ε or the signs in the combination. Thus a strict exact inequality Lower < |c| T^w*, where Lower bounds the sum of absolute lower coefficients weighted by T^w, proves evaluation nonzero and its absolute value <2|c| q^b p². If also 4|c|≤T^(3m−w*) and w*≤3m, then

    (2|c| q^b p²)^3
      < 32 |c|³ q^w*
      ≤ (4|c|)^3 q^w*
      ≤ q^(3m).

The resulting nonzero integer of absolute value <q^m contradicts q^m divisibility, including for negative normalization.

For R_m alone, at Q use B=|B_m(Q)|, A=|A_m(Q)|, C=|C_m(Q)| and Lower=B+A T^m+(C−|c|Q^b)T^(2m). For F_m subtract from each C-row the absolute individual contributions at both X^h and X^(h−1). Multiply the remaining first-row sums by (m+1) and add the corresponding remaining sums of (m+1)-st powers. This triangle inequality is sound even though the combined rows need not have uniform sign. More explicitly, use

    U=|C_m(Q)|−Q^h−u Q^(h−1),
    V=|C_(m+1)(Q)|−(m+1)Q^h−v Q^(h−1),
    Lower=(m+1)(|B_m(Q)|+T^m |A_m(Q)|+T^(2m) U)
          +|B_(m+1)(Q)|+T^m |A_(m+1)(Q)|+T^(2m) V.

## Exact results and scope

For 14≤m≤5000 with m≡2 or 4 (mod 6), integer-only search with d≤5 found:
- m≡2: every 14,20,…,4100 (682), first not certified here 4106.
- m≡4: every 16,22,…,3724 (619), first not certified here 3730.
- 915 used R_m only, 386 used the displayed positive linear multiplier, none needed degree≥2.

Witness tuples (m, [d, integer coefficients, leading index] or null), ordered by exponent and compact JSON, have SHA-256 a44b1bdda8e1d8c69520f4896e07f795faab7a95e2ea71d38f0737ed7c4814ed. Exact search, 26.56 s wall, EXIT0. An independent implementation uses M^6 instead of all intermediate scalar steps, derives the two linear-multiplier coefficients from the displayed binomial identities, and does not use any nullspace. Same digest and exact counts, 9.00 s wall, EXIT0. A failure is only failure of this certificate search, not evidence of a solution.

Every listed exponent is excluded for q≥10^9 by the new argument. The earlier exact interval cover ran over odd-prime bases 3≤q≤10^9 (50,847,533 primes; unresolved 0) and was *not exponent-capped*: in each stage it lifted every surviving exponent residue to all representatives modulo a larger divisible period and filtered only by necessary small-prime cube-difference tests. Its public method and independently replayed log from the earlier campaign are separate evidence; no new 10^9 scan is claimed. Combining the bounds yields 1,301 total excluded even exponents for all odd-prime q, not 1,301 in addition to the preceding 739. Even exponents beyond the displayed ranges and the full registered H1 remain open in this work.
