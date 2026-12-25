# Fibonacci totient H2: fixed small multipliers of large prime indices

**Scope:** This is a paper theorem plus a finite exact arithmetic audit, not a Lean proof of these rows and not an official proof of H2. The exact registered target has all 27,004 adjacent comparisons at n=4501,…,31504. No novelty claim. Wider / Dot, GPT-6.2 Sol(max). Credit @bigdegenenergy for MSE1595838's official source and upstream reduction chain.

Write F_0=0,F_1=1,F_{j+2}=F_{j+1}+F_j. Fix k≥1 and a prime q≥13; put m=kq. Let S be the distinct prime divisors of F_m not dividing F_k, t=|S|. Since F_k divides F_m, Euler's product gives
```
φ(F_m)/F_m = φ(F_k)/F_k · ∏_{p∈S}(1−1/p).
```
Multiplicity is irrelevant to this identity.

## Lower bound: new prime factors and a uniform dyadic estimate

For p=2,3,5 the Fibonacci ranks are 3,4,5, respectively. For 2 and 3 this follows from the period of (F_i,F_{i+1}) modulo p, and for 5 it follows the same way (or via the double-root recurrence). The small ranks are coprime to q, so if one divides kq it divides k. Thus none of 2,3,5 can be in S.

For p>5 consider the roots α,β of X²−X−1 over F_{p²}; they are distinct and nonzero. Binet's identity over that field follows by induction on the recurrence. Hence p divides F_i iff r=ord(α/β) divides i. Frobenius fixes both roots if they lie in F_p and swaps them otherwise. Therefore r divides p−1 or p+1 respectively. Since p∈S, r divides kq but not k, so q divides r. As p is odd, 2q divides the same p−1 or p+1. Thus every p∈S is 2qj−1 or 2qj+1 for an integer j≥1. This is the same standard rank mechanism as the verified Lean auxiliary `WiderFibRankResidue.fib_new_p_AP`; it is independent of any factoring search on F_m.

At most two possible primes have a fixed j. Also p≥(2q−1)j. Sorting by j and bounding the two reciprocal contributions per index gives
```
∑_{p∈S} 1/p ≤ 2 H_{ceil(t/2)} /(2q−1),   H_0=0.
```
Since p≥2q−1≥16, the product of these distinct divisors of F_m gives 16^t≤F_m. The elementary bound F_m≤2^floor(7m/10) for m≥1 follows from the first 100 cases and F_{n+100}=F_nF_101+F_{n-1}F_100≤F_nF_102≤F_n·2^70 (checked exact gates). Consequently t≤floor(7m/40).

For any fixed Q≥13 with q≥Q, put C=ceil(7kQ/80)≥1 and choose a≥0 with 2^a Q≤q<2^{a+1}Q. Then
```
ceil(t/2) ≤ 2^{a+1} C,
2q−1 ≥ 2^a(2Q−1),
H_{2^{a+1} C} ≤ H_C+a+1 ≤ 2^a(H_C+1).
```
The harmonic inequalities follow from H_{2d}−H_d≤1 and 2^a≥1+a. Thus the upper bound for the total reciprocal loss is at most 2(H_C+1)/(2Q−1), uniformly for all q≥Q. As ∏(1−x_i)≥1−∑x_i for 0≤x_i≤1, we obtain
```
φ(F_{kq})/F_{kq} ≥ L(k,Q)
 = (φ(F_k)/F_k)·[1−2(H_{ceil(7kQ/80)}+1)/(2Q−1)].
```
No positivity assertion is made for arbitrary k,Q; we use the lower bound only where the final strict comparison certifies it. This version is for q prime, not arbitrary composite multipliers.

## Exact adjacent comparisons

For n≥5, 8F_n≤5F_{n+1} and 8F_{n+1}≤13F_n, checked at 5 and preserved by the recurrence: if a/b lies in [8/5,13/8] then 1+b/a lies in that interval. For a finite set T of distinct known primes dividing the neighboring F_j, Euler's product gives its ratio at most U=∏_{p∈T}(1−1/p).
* If n=m−1 and L(k,Q)>(5/8)U for the F_{m−1} divisor witnesses, then φ(F_m)>φ(F_{m−1}).
* If n=m and L(k,Q)>(13/8)U for the F_{m+1} divisor witnesses, then φ(F_m)>φ(F_{m+1}).

For each pair the replay also checks the strict product with the actual full Fibonacci integers, not just the extremal ratio. Each small prime witness has an exact rank index at most 28 found independently by enumerating small Fibonacci residues; if the index divides j then so does the corresponding prime divide F_j, additionally checked directly by remainder. Factors of the small F_k (k≤24) are fully trial-factored and the product of prime powers is verified exactly. No new general-purpose factoring method is used.

## Exact result and limits

For k=3…24, q≥29 prime, and thresholds Q∈{29,37,47,67,97,151,223,337,499,751,1103,1657}, the two independent enumerations give the exact same 7,407 distinct certified adjacent comparisons. The strict margin is positive even at its minimum (n=13111; approximately 0.00020209966579246813 in the ratio test, but exact rational arithmetic is used). Indicator (27,004 ASCII 0/1 bytes): SHA-256 f5fddb18cd670cfe198b5d34a66264ec617a073668f08617d3ba79b002572688. Canonical JSON coverage table schema [n,k,q,Q,"prev" or "next",sorted neighbor prime witnesses]: SHA-256 00e96fc4fbfbd9063a8ec466a89d7d93394f6e03430d023c5d4a732fc6803cb5.

These pairs do not overlap the 6,418 previously verified k=1,2 prime/double-prime comparisons. The winning index is uniquely selected by its strictly larger totient. It cannot simultaneously be prime or twice a prime and kq with k∈[3,24], q≥29 (q>k and q is prime); opposite claimed winning indices would contradict the two comparison inequalities. The replay also checks the lists are disjoint. The combined paper coverage is 13,825/27,004 (51.20% rounded), including 4,852 old dyadic routes. The new family accounts for 4,267 baseline and 3,140 dyadic rows; it does not reduce the high-cutoff residual count. None of these counts adds to strict Lean coverage or official merged results. No claim about the other cases.

Replay (with existing frozen V1 route bytes; `.b64` also accepted):
```
python3 h2-scaled-prime-family-audit.py --route h2-route-4501-31504-v1.bin
```
