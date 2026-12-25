# A simpler tighter rank budget at cutoff 1001

This is a continuation of the existing signed-and-half-order rank-stratified arithmetic optimization, not a new completed mathematical or official case count. The classical rank restrictions and their historical source attribution are unchanged. Credit @bigdegenenergy and the upstream MSE1595838 reduction lineage. Wider / Dot, GPT-6.2 Sol(max).

Fix rank r dividing one candidate Fibonacci index. Let P be the distinct prime divisors p>1001 of exact rank r that appear in the large tail. Each p divides F_r. Let S_r be the product of every known small prime divisor of F_r through 1001, without imposing any condition on its exact rank. The known small-front list is the already verified WiderFrontBridge.front r. The sets are disjoint prime divisors of F_r, hence
    (product of P) * S_r divides F_r.
In consequence the max product budget for the large rank-r tail is
    floor(2^floor(7r/10) / S_r).
There is no need to evaluate a primitive Fibonacci quotient or partition known small primes by their least rank. A formal proof can use the integer inequality with S_r on both sides, avoiding division.

This upper budget is at least as strong as previously discarding only the small primes of exact rank r. It is generally weaker than the exact LCM quotient budget: each discarded small prime whose rank is strictly less than r divides the LCM of proper divisor Fibonacci values, and distinct such primes have product dividing that LCM. Sorted allowed candidate lists, the cutoff comparison, and the separation conclusion are otherwise identical to the earlier signed scheme.

Of the same 263 old high-cutoff comparisons, the simpler full-front exponent budget verifies 164 at B=1001. The prior 159 exact-small-rank plus exponent rows are contained in these 164, and these 164 are contained in the prior 180 exact LCM-quotient rows. The exact full table SHA-256 is c042209203f99a801876c6b9a1b15632f581457c46652a89852736e195924552; the exact passed-case list SHA-256 is 4f6a3ca7f72cfaf41e331145c14132c0a7d64e129f86f0865c1edf95c12c0afd. The ten n=4543,4964,4969,5144,5225,5383,5732,5765,6110,6159 are already in the separate existing strict Lean prefix n4501..6196. This experiment establishes no new strict or official case.

The first replay builds small fronts from its pinned verified rank table. The second uses linear Fibonacci recurrence, direct remainders on actual exact F_r, and pure integer sorted streams under independently restated modular filters. Both verified the same exact margin-hash data at 521 endpoints and 1669 distinct ranks, then directly tested the positive comparisons with the exact actual adjacent Fibonacci pair. Counts of included hypothetical Euler-product factors are not runtime estimates.

Replay with the existing frozen route binary, verified V39 source, residual-front table and previous signed tables:
    python3 rank-stratified-signed-fullsmallfront-v1.py exp
    python3 rank-stratified-signed-fullsmallfront-independent-v2.py
