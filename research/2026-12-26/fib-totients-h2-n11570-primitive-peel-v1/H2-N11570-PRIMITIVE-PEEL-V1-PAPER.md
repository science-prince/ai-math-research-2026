# Last difficult Fibonacci row: use the stripped budget itself for probes

This is a reproducible exact-arithmetic alternative for the original comparison at n=11570, not a new Lean case. Earlier strict Lean V22 already proved the comparison. The new route is **not** a stock checker verdict, a complete H2 Lean proof, or a speed benchmark.

Let p be a remaining prime factor of F(m), here m=11571, not in the audited small or known-lower factor sets. Put p in its exact least positive Fibonacci rank r. Then r divides m, p divides F(r), and p divides none of the F(d) for proper divisors d of r. Let L_r be their least common multiple. Every such F(d) divides F(r), hence L_r divides F(r), and primality gives p does not divide L_r. Let D_r be the product of all powers removed from F(r)/L_r for the known-prime sets. Then p does not divide D_r either, so p divides B_r=F(r)/(L_r D_r). A product of distinct remaining primes at r also divides B_r by pairwise coprimality.

Consequently the **same B_r** serves two purposes: a product ceiling for all remaining factors in a rank, and a sharper exact test for whether a low AP candidate can be among them. A nonzero B_r remainder is safe to exclude even when F(r) has zero remainder because it includes factors inherited from smaller ranks. The least common multiple can equivalently be computed from just the maximal divisors r/q for prime q dividing r: every proper d divides one of those, by taking a prime factor of r/d. The replay separately checks equality of the two LCM calculations for every rank in this row.

Every known lower prime is verified prime and exactly divides the lower side before being removed from the candidate set; its Euler weight is still paid exactly once. The five large known lower primes are 1217 (rank 203), 3457 (133), 42293 (133), 54833 (57), and 514229 (29). The replay verifies no smaller positive index has that divisor. The known upper factors are independently verified prime divisors and may safely be used to reduce the upper bound. Unseen upper primes are not needed.

Use the correct signed progression at each rank (classical Fibonacci congruence and quadratic reciprocity), the previous square-sum restriction at odd ranks, and the wheel excluding small factors. For each r the first product overshoot gives the same sorted distinct-factor Euler-product lower bound as before; multiply those bounds across the disjoint actual least-rank groups. The final positive margin is an exact rational comparison using the unchanged ratio bound, not a floating-point gate.

| Variant | Exact AP remainder probes | Crosses inequality? |
| --- | ---: | --- |
| Whole F(r), no known lower-factor peeling, 32 per active rank | 352 | No |
| Strip inherited factors, without known lower-factor peeling, 32 per active rank | 352 | Yes |
| Known lower-factor peeling, 24 per active rank | 216 | Yes |
| Known lower-factor peeling, 32 per active rank | 288 | Yes |
| Adaptive limits, independently replayed end to end | 140 | Yes |

The adaptive allocation is a heuristic, not a claim of the fewest possible probes; the integer/rational validation is exact. Limits are r=87:28, 133:26, 203:13, 399:20, 551:16, 609:17, 1653:14, 3857:4, 11571:2. The exact normalized rational margin is positive (display-only approximation 2.8713657259853986e-6). The independent validation enumerates each AP by indices to its recorded boundary, not by the search heap, checks the wheel with direct divisions instead of a gcd, redoes selected remainders, and checks both sides of the product crossing. The complete replay generated identical JSON in two runs.

Together with the previous upper-side addendum, this gives an alternative exact-numerical route for all **314/314 of the same fixed difficult-row sample**. These are overlapping alternative proofs, not additional cases. Strict original V22 scanned 4,838 admitted terms; the 140 here count exact early remainder checks only and do not imply a whole-proof timing ratio or equivalent toolchain cost.
