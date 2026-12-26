# Prime and twice-prime Fibonacci totient spikes

Write F_0=0, F_1=1. For every prime q≥13 and m in {q,2q}, Euler's totient satisfies

    phi(F_m) ≥ (5/6) F_m.

Consequently phi(F_m)−phi(F_(m−1)) ≥ (5/24) F_m. If m≡2 mod 3, then also phi(F_m)−phi(F_(m+1)) ≥ F_m/48. Both gaps are positive. This extends the earlier double-prime argument to m=q and improves its ratio constant. This is a paper proof and exact finite census, not a novelty claim or a new Lean/official verdict.

## Proof

1. Exclude small divisors p=2,3,5: they divide F_3,F_4,F_5 respectively. Strong divisibility gcd(F_i,F_j)=F_gcd(i,j) makes p divide F_gcd(m,r), where r is 3, 4, or 5. For m=q or 2q and q≥13 these gcds are at most 2, while F_1=F_2=1. For each prime p>5 dividing F_m, the Fibonacci prime-neighbor property gives p|F_(p−1) or p|F_(p+1). Apply strong divisibility again: p|F_r for r=gcd(m,p±1). Because r cannot be 1 or 2 and r|m, the prime q divides r and then p±1. Both p and q are odd, so 2q|p±1 and p≥2q−1. The rank argument does not assume the exact rank equals q.

2. The verified binary growth envelope is F_n≤2^floor(7n/10) for positive n. Independently, the first 100 cases follow by exact recurrence, and F_(n+100)=F_n F_101+F_(n−1)F_100≤F_n F_102≤2^70 F_n. Let t be the number of distinct prime divisors of F_m. Their product divides F_m and each prime is at least 25, hence at least 16. Thus 4t≤floor(7m/10). For B=2q−2, this gives 5t≤7m/8≤7q/4≤2q−2=B.

3. Order the distinct prime divisors p_1<...<p_t; p_i≥B+i. Euler's product gives phi(F_m)/F_m=product(1−1/p_i)≥product[(B+i−1)/(B+i)]=B/(B+t)≥5/6. This bound uses distinctness and the original size cap; it does not require factoring the large F_m.

4. The positive adjacent Fibonacci ratio stays in [8/5,13/8] for n≥5, starting at F_6/F_5 and preserved by the decreasing map x↦1+1/x. Therefore phi(F_(m−1))≤F_(m−1)≤(5/8)F_m. If m≡2 mod 3, then F_3=2 divides F_(m+1), so phi(F_(m+1))≤F_(m+1)/2≤(13/16)F_m. Subtracting from 5/6 yields 5/24 and 1/48 respectively.

These are classical strong-divisibility, prime-neighbor and Euler-product ingredients. Relevant machine-checked facts are WiderFibRankResidue.fib_prime_neighbors, WiderFibRankResidue.fib_prime_divisor_index, Nat.fib_dvd, and Nat.totient_eq_mul_prod_factors in the pinned Lean/Mathlib setting. Credit @bigdegenenergy for the registered H2 size-compatibility branch and prior overlapping Euler-sieve approach. The new note claims a different reusable bound, not historical priority.

## Exact finite crossover

Within registered indices 4501..31504: prime predecessor 2779; prime successor 1391; twice-prime predecessor 1503; twice-prime successor 745. The four classes are disjoint: the only cross-family parity matches would require either q=2p+1 with p≡1 mod 3, forcing prime q divisible by 3, or q=2p−1 with q≡2 mod 3, forcing prime p divisible by 3. Neither is possible above 13. Total 6418 exact positions, with 4170 beyond the earlier 2248 double-prime class. Of the 6418, 4706 already had baseline routes and 1712 needed dyadic routes. These are not additional rows beyond the previously established numeric coverage. The two independent q enumerations are a sieve and per-number trial division; the frozen route map checks the classifications and the replay checks the exact integer inequalities used in the proof.
