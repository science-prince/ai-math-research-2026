# Separate primitive budgets for least-rank Fibonacci primes

Exact paper and arithmetic stage only. It adds no Lean case, official checker result, or claim of solving the registered problem here. The mathematical reuse is combining per-rank budgets, signed APs, and the existing sorted Euler-product bound. Classical strong divisibility and the neighboring congruence are supporting theorems, not claimed as new.

Let p > 1,001 be a prime dividing F(m). Let r be the least positive integer with p | F(r), which exists since m is one. Classical gcd(F(r), F(m)) = F(gcd(r,m)) and positivity/minimality show gcd(r,m) = r, hence r | m. Applying the same argument to the correct signed neighbor of p proves r | p−1 or r | p+1 with the sign prescribed by p mod 5. Because p is a prime factor of F(r) itself, we may also use the already established extra condition p ≡ 1 mod 4 when r is odd, even if its multiple m is even. No such prime can divide any F(d) when d is a proper divisor of r.

A distinct large prime is put in its unique least-rank group exactly once. Write L_r = lcm of F(d) over the proper divisors d of r, with empty lcm 1. Each such F(d) divides F(r) by strong divisibility, so L_r | F(r). A least-rank p cannot divide L_r since it divides none of the members of the lcm. It must divide F(r)/L_r. Strip from this quotient every power of every prime ≤1,001 to obtain B_r. The distinct p in the group are pairwise coprime and each still divides B_r, so their squarefree product divides B_r. This is only an upper product budget, not a claim that all factors of B_r have least rank r.

For each rank, sort the deduplicated two relevant signed APs above the wheel cutoff. Optionally remove just the first K candidates of that rank that have a nonzero exact F(r) remainder. If the product of a prefix exceeds B_r, there cannot be that many distinct actual prime factors in this rank group: its i-th smallest true prime is no smaller than the i-th candidate. The ordered Euler-product minimum then lower-bounds that group's contribution. Multiply these valid lower bounds across disjoint genuine rank groups; overlaps among the candidate groups only make the bounds more conservative and are not counted as true prime factors. The exact crossing comparison uses integer multiplication.

| K per rank at most | Old signed one-budget successes | New grouped successes | True residuals in grouped successes | Successes in union |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 146 | 246 | 195 | 247 |
| 8 | 172 | 294 | 243 | 295 |
| 16 | 193 | 303 | 252 | 303 |
| 32 | 212 | 308 | 257 | 308 |

Same fixed 314 difficult rows (263 with route code 255). Among 1,873 actual candidate rank data entries examined, no approximation decides success. The 32 per-rank ceiling leaves six for this method alone: 4549, 5935, 11570, 17204, 19550, 29204. A separately scoped follow-on tries larger exact budgets only at those six; K=64 per rank handles 5935, and the other five still do not cross using this alternative through K=512. This is independent of the prior complete numerical residual verification and the exact Lean cases already known (including 29204); an alternative not crossing does not refute the target.

Reproduce using Python 3 with the same pinned route and previous signed-candidate sweep. Per-row exact margin hashes and a stable digest of the full contents are recorded by the companion compact summary. Counts of K are per rank, not a claimed total runtime ratio.
