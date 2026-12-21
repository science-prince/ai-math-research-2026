# Exact short-width affine-strip classification for Erdős 931 H2

This is a restricted computation with a proof of completeness for the indicated subcases. It is **not** a solution to the registered H2 or to Erdős Problem 931. Here versions start at their first positive terms, denoted a and b. The original preceding integers are a−1 and b−1. Write k≥l≥3 for the interval lengths and use zero-based positions i,j. The H2 premises include disjointness a+k≤b, the near condition b≤2a+2k−1, equal prime supports of the two products, and no pair of early primes whose distance doubled is at least l.

For 3≤l≤k≤10, the first result is an **all-height** enumeration on the slope-2 strip −48≤b−2a≤2k−1. It gives 53 equal-support near pairs counted with their ordered widths. Sixteen satisfy the additional H2 condition, 11 of which have a prime in the early interval. A second result classifies the entire near range under another explicit condition: the early interval contains p or 2p for a prime p. There are 49 near pairs in this class over the same widths, exactly 12 satisfying H2. The only H2 member of this class without an early prime is [34,35,36] vs [49,50,51], a previously known example, not a claim of novelty. None of the 12 has k≥6. Consequently any H2 pair of widths 6≤k≤10, 3≤l≤k must have neither primes nor doubles of primes in its first interval, and must be outside the stated slope-2 strip. The other widths and the remaining unrestricted region are not resolved.

## Prime location forces one of two slopes

If p is an early term and b≤2a+2k−1, then the last late term is at most 2a+2k+l−2. For a>2k+l−2 this is <3a≤3p. The whole late interval exceeds p. Equal prime supports and Euclid's lemma force a late term divisible by p, so it is exactly 2p. With p=a+i and the multiple b+j, this gives e=b−2a=2i−j. If a≤2k+l−2 disjointness instead gives e≥k−a≥2−k−l. In either case the strip −48≤e≤2k−1 contains every such pair for the indicated widths.

If 2p is an early term and a>4k+2l−4, the late maximum 2a+2k+l−2 is <(5/2)a≤5p; the late minimum exceeds 2p. A late multiple of p is therefore 3p or 4p. The latter case gives the same e=2i−j as above. The former yields f=2b−3a=3i−2j, hence 2(1−l)≤f≤3(k−1). For a≤4k+2l−4, simply test every late start in the bounded near range. This proves coverage of the classification in the full near range, not just tests of small starts.

## Finite candidates on each line

Take the residual r(i,j)=e+j−2i on a fixed doubling line, or r(i,j)=f+2j−3i on a fixed line of slope 3/2. If a prime divides both a+i and b+j, it divides that residual. A position is unmatched if all residuals in its row or column are nonzero. Every prime divisor of an unmatched term therefore occurs in at least one of its nonzero residuals. The code uses only the union of the explicit small prime divisors of these fixed residuals to restrict the corresponding term. It preserves any prime dividing a residual even if it would subsequently fail the actual support test.

For slope 3/2, among the first three late positions two satisfy f+2j≠0 mod 3, so both are unmatched and at distance one or two. On the doubling line any two late positions with e+j odd are unmatched. There are two such positions of distance two if l≥4 or if l=3 and e is odd. For l=3 and e even, the matched early positions form a contiguous run of size at most two. If k≥5, at least three early positions are unmatched and they form at most two runs, so an adjacent pair exists. If k=3 or 4, check the possible start and end of a matched run. The only cases with no unmatched same-side pair of distance one or two are (k,l,e)=(3,3,0),(3,3,2),(4,3,2).

For each chosen distance-one or distance-two pair take the union S of its two allowed prime sets. D. H. Lehmer's [On a problem of Størmer](https://doi.org/10.1215/ijm/1256067456), Theorems 1–2, gives a complete finite test for positive pairs s,s+d whose prime divisors lie in S. For d=1 use X=2s+1 and X²−2ΔY²=1 with Δ squarefree supported in S and Δ≠2. For d=2 use X=s+1 and X²−ΔY²=1 with squarefree Δ>1 supported in S. In either case powers 1 through max(3, (max S+1) div 2) of the least positive Pell solution suffice; the Y coordinate must be supported in S. We compute those standard Pell solutions by continued fractions and exact multiplication. We additionally test support of s and s+d themselves. Thus the loop bound comes from Lehmer, not a numerical bound on either interval start. The trivial empty set and the case d=1 without 2 give no positive pair. The fixed local catalogues here do not use a general factoring procedure.

In the exceptional (3,3,0) case, the unmatched early a+2 is supported in {2,3} and the odd late 2a+1 is a positive power 3^m. Then 2(a+2)=3(3^(m−1)+1), forcing m=1 or 2: for positive r, 3^r+1 is 2 modulo 8 for even r and 4 modulo 8 for odd r, and cannot be a power of two unless r=1. Thus a∈{1,4}. In the two exceptional e=2 cases, a is supported in {2,3} and 2a+3 is 3^m. Here m≥2, and 2a=3(3^(m−1)−1). For positive odd r, 3^r−1 is 2 modulo 8 and a power of two only for r=1. For positive even r, the factors 3^(r/2)−1 and 3^(r/2)+1 differ by two, and if they are powers of two they must be 2 and 4; thus r=2. The candidate a values are 3 and 12.

Each candidate s now determines a,b up to the integral check on the specified affine line. Enforce the indicated width and near range, the row/column support constraints, and exact equal support. The exact test uses the elementary equivalence that every prime divisor of A divides B if and only if A divides B^r for r=bit_length(A); taking modular powers and imposing both directions avoids a support-list algorithm on the products. For a resulting pair, compute the at most ten early primality flags and test max prime minus min prime against l/2. The [official H2 brief](https://lefttosolve.com/p/Erdos931.erdos_931.variants.additional_condition.R3.H2/agent.txt) was read on Dec 21, 2026 UTC; H2 remains open. A finite list never refutes this finiteness statement.

## Relation to prior literature and verification

Venkat, [Equal prime divisors in disjoint blocks of consecutive integers](https://hexagonmath.org/pdf/2611.00599v1), §3 and §6, proves finiteness on fixed affine curves, discusses general signed affine residuals, and gives no-height exact enumerations in bounded *difference* strips b−a for selected widths. We use those established perspectives; this contribution is the explicit complete enumeration in the stated slope-2 and slope-3/2 families and the location argument quantifying exactly the prime and double-prime subclass. We do not claim a new general finiteness theorem on affine curves or a novel numerical witness.

Run in this directory:
```sh
python3 -B verify_doubling.py 10 -48 --alt > /tmp/erdos931-doubling-replay.log
diff -u doubling.log /tmp/erdos931-doubling-replay.log
python3 -B verify_rank_two.py > /tmp/erdos931-rank-two-replay.log
diff -u rank-two-fast.log /tmp/erdos931-rank-two-replay.log
python3 -B audit_small_starts.py
lean DoublingStrip.lean
```

The first two replays are exact integers (no floating point) and recompute counts and canonical digests. They cross-check 2,270 doubling strips and all 1,068 slope-3/2 strips with a different eligible position pair. The doubling replay also reproduces five entries of Lehmer's Table A for consecutive pairs with fixed allowed primes; the separate small-start audit compares the result using a direct prime-incidence table up to its printed bound. Lean checks seven auxiliary arithmetic/location/residue facts, not Lehmer, the enumeration completeness theorem, or the full official H2.
