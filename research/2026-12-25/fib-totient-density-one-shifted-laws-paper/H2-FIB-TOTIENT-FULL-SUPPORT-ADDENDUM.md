# Addendum: full support, positive limiting ordering frequencies, and the golden-ratio median

This is an unregistered paper addendum to \`H2-FIB-TOTIENT-DENSITY-ONE-PAPER.md\`. It uses the shifted Haar/log limit and no-hyperplane-mass result proved there (Sections 1–4). It is not a Lean result, original-conjecture completion, additional finite H2 case, official submission, or novelty claim.

Write T(n)=φ(F_n), X(n)=T(n)/F_n for n≥1, g=(1+√5)/2, and for Haar U let L_a(U)=log X(U+a) mean the convergent prime-rank sum from the main note (not the totient at a profinite argument). For a fixed finite family of shifts, the limiting vector of actual totient ratios relative to the first shift 0 is the vector with components g^h exp(L_h(U)−L_0(U)). We prove this limiting law has full support in the corresponding positive orthant.

## Fixed integer logarithmic tuples belong to support

Fix n₀≥1. For y≥2 put M_y=lcm(r_p:p≤y) using Fibonacci prime ranks r_p. Condition on the positive-probability Haar cylinder U≡n₀ (mod M_y). All truncated log sums at the finitely many shifts agree exactly with the truncated sums at n₀. For any omitted rank r=r_p the congruences U≡n₀ (mod M_y), U≡−a (mod r) are incompatible unless g_r=gcd(M_y,r) divides n₀+a. The incompatible conditional probability is zero; otherwise the Chinese remainder theorem gives conditional probability g_r/r. Thus in either case
    P(r divides U+a | U≡n₀ mod M_y) ≤ (n₀+a)/r.
The factor n₀+a is fixed and positive; this is why the estimate does not deteriorate with M_y. With b_p=−log(1−1/p), the conditional expected omitted absolute sum is at most (n₀+a)∑_{p>y}b_p/r_p, which tends to zero by the main note. The omitted sum at integer n₀+a also tends to zero (indeed it is eventually zero). Hence Markov's inequality and the finite union bound show that every neighborhood of the actual integer logarithmic tuple has positive conditional probability for a sufficiently large y. The conditioning cylinder itself has positive mass. This proves that the tuple lies in support.

## From support points to a full-support ratio law

[Luca, Mejía Huguet and Nicolae, JIS 12 (2009), Article 09.6.6, Theorem 1](https://cs.uwaterloo.ca/journals/JIS/VOL12/Mejia/luca31.pdf) prove that the exact ratio vectors
    (T(n+1)/T(n),…,T(n+k)/T(n))
are topologically dense in the nonnegative orthant for each k. Their positive-orthant tails remain dense after omitting finitely many indices. For each fixed component h, replacing T(n+h)/T(n) by g^h X(n+h)/X(n) multiplies it by g^h F_n/F_{n+h}→1. Therefore the normalized ratio points still have dense tails in the positive orthant: along a subsequence tending to any specified positive vector, each such deterministic correction tends to 1.

By the support statement above and continuity of the log-to-ratio map, every normalized integer ratio point belongs to the support of the limiting Haar ratio vector. Closedness of support now gives full support on the positive orthant, with no claim about a Lebesgue density. Projection gives the same conclusion for any finite subfamily of positive shifts. The one-coordinate known continuous/strictly increasing result for X itself is credited to [Deshouillers and Luca, Fibonacci Quarterly 49(2), 102–109 (2011)](https://www.fq.math.ca/Papers1/49-2/DeshouillersLuca.pdf); it is distinct from this ratio argument.

## Positive natural densities of strict orderings

For every fixed finite block, each prescribed strict ordering of its Fibonacci totients corresponds to a nonempty open set of its ratio vector (the reference entry has ratio 1), so it has positive limiting measure by full support. Its boundary lies in finitely many equalities of two log ratios (or equality with zero for one log ratio). These boundaries have measure zero by the no-atom result for nonzero projections in the main note. Weak convergence therefore gives a positive natural density for every strict ordering. The cited 2009 paper's Corollary 1 gives infinitely many occurrences of every fixed ordering; this is a direct positive-frequency consequence of the shifted-law construction, not a priority claim.

## The golden-ratio median

The Haar transformation U↦−U−h exchanges L_0(U) and L_h(U), because divisibility by every rank is unchanged by negation. Thus L_h(U)−L_0(U) has a symmetric distribution. Its log-ratio law is this symmetric variable translated by h log g. Full support and atomlessness give a continuous, strictly increasing CDF on positive ratios, unique median g^h, and limiting frequency exactly 1/2 on each side of g^h. For h=1 the proportion of strict declines T(n+1)<T(n) tends to a number strictly between 0 and 1/2: the threshold 1 is below g, and the limit law puts positive mass both below 1 and between 1 and g. Strict increases have limiting frequency strictly greater than 1/2; ties have density zero.

The attached finite sanity check verifies the reflection exactly for five shifts over a small-rank period; its truncated laws may have atoms and do not establish the limiting claims by themselves.
