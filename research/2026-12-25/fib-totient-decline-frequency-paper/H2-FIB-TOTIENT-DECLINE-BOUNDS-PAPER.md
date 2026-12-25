# Rigorous quantitative bounds for the frequency of Fibonacci-totient declines

Paper-only addendum to the density-one/shifted-law proof and its published prior context. No novelty claim, official proof, Lean validation, or extra finite H2 cases. Define δ as the natural density of n with φ(F_{n+1})<φ(F_n). The atomless limiting law proved in the accompanying paper shows that this density exists, and is the probability that
    g X(U+1)/X(U)<1,
where g=(1+√5)/2 and log X(W)=−∑_p b_p 1_{r_p divides W}, b_p=−log(1−1/p), and r_p is the Fibonacci rank of apparition. The following exact bounds give
    174690564712/756000000000 ≤ δ ≤ (12000000000−7017025377)/12000000000.
In particular 0.231<δ<0.4153. These are proved bounds, not a frequency estimate from a sample.

## 1. Effective omitted logarithmic mass

For p>5, a root-ratio argument in F_{p²} gives r_p|p−1 or r_p|p+1: the two nonzero simple roots of T²−T−1 are fixed or swapped by Frobenius, and their ratio has order r_p by the Fibonacci recurrence. Ranks for p=2,3,5 are 3,4,5, respectively. (For related rank-based estimates see Lemma 2.1 in [Deshouillers and Luca, Fibonacci Quarterly 49(2), 102–109 (2011)](https://www.fq.math.ca/Papers1/49-2/DeshouillersLuca.pdf); the elementary inequalities below are supplied for an explicit numerical bound.)

For a fixed integer r≥6, every prime of rank r is rj+1 or rj−1 for j≥1 and there are at most two candidates per j. Thus p−1≥(r−2)j. The product of the distinct such primes divides F_r≤2^r, so there are at most r of them. Since b_p≤1/(p−1), taking the first possible j's gives
    ∑_{r_p=r} b_p ≤ 2 H_r/(r−2) ≤ 2(1+ln r)/(r−2).
For r>R≥6, dividing by r and bounding the resulting decreasing sum by its integral gives
    ∑_{r_p>R} b_p/r_p ≤ 4(ln R+2)/R.

For p>Y with rank r≤R, each such prime exceeds Y, and the product of those of rank r still divides F_r≤2^r. Therefore their number is at most r/log₂ Y, and
    ∑_{p>Y, r_p≤R} b_p/r_p ≤ R/((Y−1)log₂ Y).
With Y=100001 and R=8000, log₂ Y>16 and ln R<9 (the latter checked by a rational lower partial sum for exp(9)). Combining the two disjoint rank ranges gives
    B := ∑_{p>100001} b_p/r_p ≤ 8000/(100000·16)+44/8000 = 21/2000.

## 2. Exact conditioning and one-sided inequalities

For a fixed positive modulus M and a residue a, condition on U≡a mod M, an event of probability 1/M. By CRT the conditional probability of r_p|U is d_p/r_p if d_p=gcd(r_p,M) divides a, and 0 otherwise. This applies to U+1 by replacing a by a+1 modulo M. For omitted primes p>Y the conditional contribution to the denominator's mean positive log loss is thus at most gcd(a,M)·B.

For primes p≤Y whose ranks divide M, matching a determines divisibility exactly. Put D_a = ∏_{p≤Y, r_p|M, r_p|a}(1−1/p), and A_a=D_{a+1}; unmatched such ranks have no contribution. Conditional on a, write
    X(U)=D_a exp(−Z_a),     X(U+1)=A_a exp(−Z_{a+1}),
where both leftover logarithms are nonnegative. The explicit conditional upper mean of Z_a is computed by summing d_p/(r_p(p−1)) for p≤Y with r_p∤M and d_p|a, rounding upward as specified below, then adding gcd(a,M)·B. The corresponding full-log mean additionally includes p≤Y whose ranks divide M.

Use rational g_lo=1618033/10^6<g<1618034/10^6=g_hi, checked by squaring 2g_lo−1 and 2g_hi−1 against 5. If x>1 define
    λ(x)=2∑_{i=0}^4 [(x−1)/(x+1)]^{2i+1}/(2i+1).
This is a positive strict rational lower bound for ln x by the convergent atanh series. For nonnegative Z with mean at most u, the event Z<λ(x) has probability at least max(0,1−u/λ(x)). Set this bound to 0 if x≤1. Denote it mc(x,u).

For a decline, use either of two valid sufficient conditions:
* With no fixed denominator factors extracted, the ratio is at most g_hi A_a exp(−log X(U)), so x=1/(g_hi A_a) with the full denominator log-mean bound.
* With both fixed factors extracted, the ratio is at most g_hi (A_a/D_a) exp(Z_a), so x=D_a/(g_hi A_a) with the remainder mean bound.
Take the larger of the two lower bounds on conditional decline probability. For a strict rise, the ratio is at least g_lo (A_a/D_a) exp(−Z_{a+1}), so use x=g_lo A_a/D_a with the numerator remainder mean bound. The resulting conditional lower probabilities are exact rational inequalities. Averaging over residues, any lower bound for rises also gives an upper bound for declines by disjointness.

## 3. Exact finite evaluation

For every prime p≤100001, compute the Fibonacci rank by stripping prime divisors from p−(5/p) (with the three small ranks handled separately); assert F_r≡0 mod p and F_{r/q}≠0 mod p for every prime q|r. This certifies minimality since the least rank divides every vanishing index. The replay independently verifies those modular claims using both fast doubling and a 2×2 matrix recurrence, with direct one-step Fibonacci recurrence additionally checking every prime p≤10001. There are 9,592 verified ranks, 1,229 direct cross-checks. This is ordinary finite small-modulus Fibonacci arithmetic, not a factoring or security computation.

All arithmetic entering the bounds is rational or integer. For each p≤100001, round 1/(r_p(p−1)) upward to a multiple of 10^{-10}, sum by d_p=gcd(r_p,M), and apply conditional CRT weights. Every nonnegative conditional probability lower bound is rounded DOWN to a multiple of 10^{-8}. For M=7560 the sum of the decline bounds in units 10^{-8} is 174,690,564,712. For M=120 the corresponding sum of strict-rise lower bounds is 7,017,025,377. Dividing by the appropriate modulus and 10^8 proves the two fractions stated at the beginning. Rounding cannot invalidate either inequality. The replay also prints a less useful central-interval bound for reference, which is not needed for the stated endpoints. The float display in the raw log is only for readability.

No source is attributed a numerical bound it does not claim. The result depends on the accompanying shifted-law proof for existence of the density, not on any prior independence assumption for rank events.
