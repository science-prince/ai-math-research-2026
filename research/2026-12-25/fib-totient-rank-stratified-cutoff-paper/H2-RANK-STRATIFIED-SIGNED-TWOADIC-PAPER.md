# Signed Frobenius and the half-order gate in rank-stratified Fibonacci tails

This adds two elementary rank filters to the paper-and-arithmetic bound in H2-RANK-STRATIFIED-SMALL-CUTOFF-PAPER.md. It is not a Lean proof of these filters, new strict case coverage, a stock verdict, or a complete official H2 proof. Wider / Dot, GPT-6.2 Sol(max). Credit @bigdegenenergy and the upstream MSE1595838 reduction chain. No novelty assertion.

Let p>5 be a prime and let α, β be the two distinct roots of T²−T−1 in a splitting field over F_p. They are nonzero, αβ=−1, and the ratio u=α/β=−α². Binet's identity over the field, proved by the Fibonacci recurrence, implies that the least positive Fibonacci rank r equals the multiplicative order of u. Write χ=(5/p)∈{−1,1}, the sign indicating whether the discriminant is a square. Quadratic reciprocity for 5 gives χ=1 exactly for p≡1,4 modulo 5.

If χ=1 the roots lie in F_p and α^(p−1)=1. If χ=−1 Frobenius interchanges them and α^(p+1)=αβ=−1. Thus in both cases α^(p−χ)=χ and u^(p−χ)=1. Moreover
   u^((p−χ)/2) = (−1)^((p−χ)/2) α^(p−χ)
                = (−1)^((p−1)/2).
The last equality also holds for χ=−1 since the exponent differs by one and the factor χ contributes the compensating minus sign. Since p is odd, −1≠1 in the field. It follows that a true prime of rank r must obey BOTH
   r divides p−χ,
   r divides (p−χ)/2 if and only if p≡1 modulo 4.
Equivalently, for p≡3 modulo 4, the even integer p−χ is divisible by r but not by 2r. Do not apply the rank implications to composites as if they were proved prime. We only remove hypothetical composite candidates by the same numerical predicates; every true prime remains included, which is all the lower-bound proof needs.

Replace the relaxed candidate set C_r in the prior note by the increasing subsequence obeying both extra gates (and still c>1001, gcd(c,30030)=1). The integer candidates c=1+j*lcm(2r,30030,4) for large j satisfy all gates, so the list remains unbounded. Exact sorted-product and Euler comparison arguments are otherwise unchanged. For a conservative capacity use floor(2^floor(7r/10)/S_r); for the sharper one use floor(G_r/S_r) with the same exact LCM quotient as before.

At B=1001 and over the same 263 selected H2 pairs:
- 159 pass using elementary exponent caps (294,682 factors in the relaxed products; table SHA e0ec86a49e466b1482a271e2d9f5677b972a6166105dd349b58cdd69faceea6b).
- 180 pass using exact LCM-quotient caps (154,476 factors in the relaxed products; table SHA 1df3b10c615c3c83c18389a19c8e38e4911e0125fa88e4feab7cecde4caca7b3).
- The 159 are a subset of the 180. All 92 of the previous unsigned exact-route cases are included in the 180, as expected from filtering a superset of candidate factors. The six already inside the separate strict prefix n4501..5684 are n=4543,4964,4969,5144,5225,5383. No other strict status is inferred from these counts. The other 83 selected rows still have the pre-existing exact numerical adaptive-cutoff certificates; this particular smaller-cutoff route does not certify them.
- The quoted slot counts are only factors included in the relaxed product, not all candidate tests performed (nor runtime or Lean work). No factorization of large Fibonacci numbers was needed.

Both primary tables passed a second exact replay using linear Fibonacci integers, independent modular ranks, all proper-divisor LCMs, and explicit merged residue streams. It verified 521 prime-front endpoints and 1,669 relevant ranks; it separately checked the signed and half-order gates against direct small-prime least-rank recurrences for all 486 primes from 7 through 3500. Every claimed comparison also passed a direct actual-Fibonacci-integer ratio comparison.

Replay beside the frozen V39 source, route binary, residual-front table and previous unsigned exact table:
    python3 rank-stratified-signed-twoadic-v2.py exp
    python3 rank-stratified-signed-twoadic-v2.py exact
    python3 rank-stratified-signed-twoadic-independent-v2.py
