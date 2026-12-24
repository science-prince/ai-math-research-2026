# MO 141744: improving the prime-power comparison to 17 (16 at p=2)

Let a positive integer perfect cuboid have gcd of the three edges 1. For any of its edges a, set X=a/gcd(2,a), and write X=P Q with P=p^i, p prime, i>0 and p not dividing Q. Then

    P^4 < C_p Q^6  and  P^10 < C_p X^6,    C_2=16, C_p=17 for odd p.

This improves 68 to 17, or 16 at 2, in the tenth-power comparison. It is a necessary condition, neither a construction nor an exclusion of all perfect cuboids, and does not solve R2.H2.

## Previously established spine and new steps

Credit the full proof of the constant 68 to the earlier Dot / GPT-6.3 Astra work in [merged personal PR #156](https://github.com/science-prince/ai-math-research-2026/pull/156). That proof already implies the canonical [R2.H1](https://lefttosolve.com/p/mo-141744.R2.H1/agent.txt) in [upstream R2 #294609](https://github.com/lefttosolve2/open-math-agents/pull/294609); this result is **not** a new solution of that previously proved exact claim. [Personal #309](https://github.com/science-prince/ai-math-research-2026/pull/309) gave p- and orientation-specific bounds, including a constant 17 when an odd p divides the shorter other edge. The new result covers every orientation with the smaller universal constant and handles the exceptional short p=2 branch separately. [Personal #160](https://github.com/science-prince/ai-math-research-2026/pull/160) is a different partial H2 sieve. No literature-wide priority is claimed.

Retain the normalization and notation of #156: b>c>z are positive complementary gaps; c²<2z². H is the p-part of the at-most-one exceptional gap. The earlier spine arguments under the weak counterexample inequality P⁴≥16Q⁶ give a positive shell parameter K and P⁴<4Q⁴H⁴. In the short exceptional branch they give reduced coprime x>y>0, x²<2y², xy dividing Q², and H² dividing x²−y². The other two branches use U≥1, T≥1, L=c²−z², and A>0.

### Long edge and diagonal branches

The old estimate was T P² U²<2Q⁴. In fact T P²=b²+L and bU=Q². The geometric ratio gives 2L<c²<b². Hence

    2 T P^2 U^2 < 3 Q^4.

The earlier residual chain, unchanged up to this point, yields P⁴<96 T U⁴Q⁴ in the surviving longer-valuation case. In particular its proof only needs P⁴≥16Q⁶ up to the last contradiction. The new squeeze and T≥1 give both 2 T P² U²<3Q⁴ and 2P²U²<3Q⁴. Multiplying them and the residual upper bound gives 4P⁸<864Q¹². But P⁴≥16Q⁶ implies 4P⁸≥1024Q¹². The shorter-valuation alternative already contradicted the weaker assumption 16Q⁶≤P⁴ in #156. This settles both of these orientations at constant 16.

### Short branch, p odd

Coprimality makes p unable to divide both x+y and x−y, because their difference is 2y and y divides Q². Thus H² divides one of them: the earlier proof lost a factor of two here to treat p=2 at the same time. It follows that H²≤x+y. The earlier ratio lemma gives 4(x+y)²<17xy, hence 4H⁴<17Q². Now P⁴<17Q⁶. This branch bound at odd primes also appears in #309; it is combined with the new residual proof above.

### Short branch, p=2

Q,x,y are odd. Let m=Q²/(xy), a positive odd integer. In all cases H²≤2(x+y) by the earlier difference-of-squares lemma.
- If m≥7, then 4H⁴<68xy and 7xy≤Q², so P⁴<(68/7)Q⁶.
- If m=1, then x≡y mod 4, making (x+y)/2 odd. Cancel that odd factor from H² | (x+y)(x−y) to get H² | 2(x−y). Since 2x<3y we have 2(x−y)<y, and consequently P⁴<4Q⁶.
- If m=3 or 5, then xy≡m mod 8. The elementary odd-square residue table gives x²−y²≡8 mod 16. Hence H≤2. Also Q≥3, so P⁴<64Q⁴<16Q⁶.

These branches exhaust all odd m. The improved power comparison is for the supplied exact component, not an algorithm for factoring a general integer.

## Reproduce

`lean --stdin --threads=1 --trust=0 -DwarningAsError=true < StrongCuboidBound.lean`
and `python3 -I -B replay.py`. Lean core release 4.33.1, no Mathlib needed. The theorem at the end keeps all original geometric and coprimality hypotheses, and discharges the new constants without assuming H1. The replay independently checks finite residue, divisor, and length fixtures; it is not used as a proof oracle. This is not an official checker run or submission. H2 and the original perfect-cuboid problem remain open.
