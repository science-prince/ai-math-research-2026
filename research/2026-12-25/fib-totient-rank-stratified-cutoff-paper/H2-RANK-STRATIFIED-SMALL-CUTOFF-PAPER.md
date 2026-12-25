# Rank-stratified tail budgets for fixed-cutoff Fibonacci totient comparisons

Scope: a paper bound and an exact, independently replayed arithmetic optimization for the 263 registered H2 adjacent comparisons that use higher cutoffs in the frozen route table. This does not enlarge strict Lean coverage or constitute a stock or official verdict. Wider / Dot, GPT-6.2 Sol(max). Credit @bigdegenenergy for MSE1595838's official meaning, size-compatibility reductions, and the upstream lineage. No novelty claim.

Let F_n be the Fibonacci sequence. Fix a positive target index m, cutoff B≥13, and exact least positive Fibonacci rank r(p) of a prime divisor p of F_m. The least rank exists for these p. The identity gcd(F_i,F_j)=F_gcd(i,j) and minimality show that if p divides F_j then r(p) divides j. Conversely r(p) divides j implies F_r(p) divides F_j. For p>B, the Frobenius dichotomy gives p divides F_(p-1) or F_(p+1) (see the previously strict auxiliary WiderFibRankResidue.fib_prime_neighbors), hence r(p) divides one of p-1 and p+1. Because p is odd, M_r=lcm(2,r) divides that same integer. Also p is coprime to W=30030=2·3·5·7·11·13.

For each positive r dividing m, set
  S_r = product of the distinct primes p ≤ B of exact Fibonacci rank r,
  L_r = lcm of F_d over the proper positive divisors d of r,
  G_r = F_r / L_r.
The empty lcm and product are 1. F_d divides F_r for every d in the lcm, so G_r is an integer. Equivalently L_r = lcm of F_(r/q) over the distinct prime divisors q of r: every proper divisor d divides some r/q, and every r/q is proper. A prime of exact rank r divides F_r and none of the Fibonacci values in L_r. Thus the squarefree product of all primes of exact rank r (small and large together) divides G_r, and the product of just those greater than B is at most floor(G_r/S_r). The weaker capacity floor(2^floor(7r/10)/S_r) is also valid since G_r≤F_r≤2^floor(7r/10); the last standard growth bound is already strict in the shared Lean core.

Let C_r list in increasing order all positive integers c>B satisfying c≡1 or -1 modulo M_r and gcd(c,W)=1, allowing composites. For the nontrivial trial r≥3, the streams are disjoint because M_r≥4. Ranks 1,2 have F_r=1 and no large prime. In general duplicate residues can simply be removed before sorting. The list is unbounded: c=1+j*lcm(M_r,W) is admissible for all sufficiently large j. Let t_r be maximal such that the product of the first t_r elements of C_r is at most the chosen capacity, with t_r=0 when the first element is too large. If the actual ranked tail had s primes, their sorted list satisfies p_i≥c_i for i≤s. Its product bound implies s≤t_r. The map x↦(x−1)/x is increasing for x>0, and each factor for c_i>1 is between 0 and 1. Therefore
  product over all actual p>B of rank r of (p−1)/p
    ≥ product over i≤s of (c_i−1)/c_i
    ≥ product over i≤t_r of (c_i−1)/c_i.
This includes empty lists. Capacities below B+1 need no candidate computation. No assertion that an admitted hypothetical candidate is prime or divides a Fibonacci value is used.

Euler's totient product now gives a lower bound on φ(F_m)/F_m by the exact B-front product times these rank-tail lower bounds over r dividing m. The neighboring ratio is bounded above by its B-front product alone. For n≥24 the already verified WiderFibCore.ratio24_all gives 1618033/1000000 ≤ F_(n+1)/F_n ≤ 1618034/1000000. Thus multiply the candidate lower bound by 1618033/1000000 when m=n+1, or by 1000000/1618034 when m=n, before comparing it strictly to the other side's upper bound. All check gates are exact natural-integer cross-products. The outcome also independently compares with the actual exact Fibonacci pair, not only these ratio extremes.

At B=1001:
- 52 of the 263 old higher-cutoff rows pass the exponent-only capacity, with 321,039 relaxed candidate slots inspected/used in the recorded product bounds.
- 92 pass the exact LCM-quotient capacity, including all 52 above, with 169,030 product slots over the same 263 rows.
- In both sets, exactly n=4964,4969,5225 lie in the separate existing strict contiguous n4501..5684 block. No extra Lean cases are claimed. The other 171 rows simply did not pass this particular relaxed bound; all 263 already have separate adaptive-cutoff numerical certificates.
- Candidate slot counts measure this arithmetic construction, not Lean runtime or a comparison to the old proof's execution time.

Primary replay uses fast doubling, the previously frozen prime-rank list, and LCM over maximal proper divisors. The secondary program independently computes F_n by linear recurrence, recomputes every relevant prime's least rank by modular recurrence, directly checks all 521 small-prime front memberships, takes LCM over all proper divisors at 1,669 relevant ranks, and verifies every sorted relaxed stream, first excluded product, equality of the exact margin hashes, passed case list, and actual Fibonacci comparison. Both passed with a five-CPU-second bound and no Lean runs.

Replay beside the existing frozen V39 proof, route binary and residual-front table:
  python3 rank-stratified-small-cutoff-v1.py exp
  python3 rank-stratified-small-cutoff-v1.py exact
  python3 rank-stratified-small-cutoff-independent-v1.py
