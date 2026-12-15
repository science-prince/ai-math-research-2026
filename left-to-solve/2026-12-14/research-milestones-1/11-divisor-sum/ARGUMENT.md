# A four-prime obstruction for the iterated sum-of-divisors equation

**Claim.** Let x be an odd positive integer and let σ denote the ordinary sum of positive divisors. If

    σ(σ(x²)) = 2x σ(x),

then N = σ(x²) has at least **four distinct prime divisors**. These are prime divisors of N, not of x. No size bound on x is assumed. We also give larger conditional bounds if small primes are absent from N. This is a necessary condition, **not** an existence or nonexistence result. It does not resolve or claim official credit for [MSE 3779447](https://math.stackexchange.com/questions/3779447), [its MO cross-post](https://mathoverflow.net/questions/370047), or [the LTS target](https://lefttosolve.com/p/mse-3779447). Dris's MO question motivates the abundancy-index approach, including the obstruction for one or two primes at least five and discussion of an Euler-product majorant. We make no literature-priority claim.

## 1. The two sides constrain one another

Write I(m)=σ(m)/m, R(x)=σ(x²)/(xσ(x)) and S(p,e)=1+p+⋯+pᵉ. The given equation is I(N)R(x)=2. Both functions split over coprime factors. Since x is odd, each local S(p,2e) is odd, so N is odd.

For pᵉ exactly dividing x, S(p,2e) divides N and R(pᵉ)≥1. For e≥1,

    S(p,2e) = pᵉS(p,e) + S(p,e−1),
    p S(p,e−1) = S(p,e)−1.

Consequently the nonnegative loss w(p,e)=1−1/R(pᵉ) is at most p^(−e−1). Losses can be added: 1−1/(uv) ≤ (1−1/u)+(1−1/v) for u,v≥1. At any odd cutoff P≥3, untested primes p≥P contribute in total at most 1/(2P−2), since

    p⁻² ≤ 1/(2p−2) − 1/(2p+2).

The Lean proof uses finite induction on the least remaining prime, no infinite sum. It treats all primes p≥P and all powers of the small primes, not merely pᵉ below a tested bound.

## 2. A finite sieve with rigorous rounding

Use L=10¹⁰, and write up(u,v)=⌊u/v⌋+1. We overcharge each loss in integer units of 1/L. For p<P use horizon h=8 for p=3, 5 for p=5, 4 for 7≤p≤11, 3 for 13≤p≤19, 2 for 23≤p≤55, and 1 thereafter. For each candidate e=1,…,h not ruled out by N, charge

    up(L·(S(p,2e)−pᵉ S(p,e)), S(p,2e)).

Use the maximum of these numbers and up(L,p^(h+2)), covering e>h. For an absent prime the actual loss is zero. The implementation overcounts by allowing all odd p<P except obvious composites (proper multiples of 3,5,7,11), which is harmless. One distinguished prime may be peeled off exactly first. Add the tail charge up(L,2P−2). If the resulting integer is W<L, then R≤L/(L−W).

Two **necessary** filters on d=S(p,2e) suffice:

* If N is coprime to B, reject d when gcd(d,B)>1.
* If N is supported on a,b,c, put B=abc and z=d/gcd(d,B¹⁶). Reject d when z>1 and gcd(z,B)=1: any prime of z would lie outside the support. The exponent 16 does not bound the factorization of N. It only defines a cheap filter; if some forbidden d is missed, this enlarges the upper bound, never invalidates it.

All comparisons are integer cross-products in Lean. The companion Python script independently reproduces the constants using exact rational arithmetic; its displayed decimals are illustrative only.

## 3. A restriction when both 3 and 5 occur

For q=3 or 5, q|N forces a prime r|N with q|(r−1). To see this, pick pᵉ exactly dividing x for which q|S(p,2e). Then p^(2e+1)≡1 mod q. The order divides both an odd number and q−1, a power of two, so p≡1 mod q and q|(2e+1). Thus S(p,q−1) divides S(p,2e). It exceeds q and is exactly q modulo q² by expanding p=1+qu, so it has a prime factor r≠q. Since S(p,q−1)≡q mod r if p≡1 mod r, the order of p modulo r must be q and hence q|(r−1).

If N is supported on three primes including 3 and 5, the third must therefore be 1 modulo 30, hence 31 or at least 61. It cannot be 1093.

## 4. Exhaustive support boxes

Assume at most three distinct prime factors. Write N=aⁱ bʲ cᵏ with 3≤a<b<c primes. If necessary fill empty slots with larger primes above 61 and exponent zero. The Lean proof constructs those slots, so no smaller support is omitted. For a slot p≥t>1, I(pᵉ)≤t/(t−1), even for e=0. The broad tests below all take P=17. Each row supplies three lower endpoints for this bound and a list of primes coprime to N for the first sieve. The resulting upper bound on I(N)R(x) is strictly below 2 in each row.

| Case after earlier rows | Endpoints | Forbidden primes | Upper bound (rounded up) |
|---|---|---|---:|
| a≠3 | 5,7,11 | none | 1.9350 |
| a,b=3,5 and c≠31 | 3,5,61 | 13,11,1093,31,19,7 | 1.9925 |
| a,b=3,7 and c∉{11,13,19,31} | 3,7,17 | 13,11,31,19 | 1.9651 |
| a,b,c=3,7,19 | 3,7,19 | 13,11,31,1093 | 1.9751 |
| a,b,c=3,7,31 | 3,7,31 | 13,11,19 | 1.9752 |
| a=3, b≥17 | 3,17,17 | 13 | 1.9400 |
| a,b=3,11 and c∉{13,31} | 3,11,17 | 13,31 | 1.9534 |
| a,b,c=3,11,31 | 3,11,31 | 13 | 1.9533 |
| a,b,c=3,13,31 | 3,13,31 | 7,19,11 | 1.9744 |
| a,b,c=3,13,19 | 3,13,19 | 7,11,31 | 1.9796 |
| a,b=3,13 and c∉{19,31} | 3,13,17 | 7,11,31,19 | 1.9594 |

For (3,7,11) with P=151, the support filter gives W=364548531 and the upper bound 1.99784. For (3,11,13) with P=23 it gives W=996760158 and the upper bound 1.98540. This leaves exactly two triples.

## 5. The two close calls

**(3,7,13).** Peel x=3ᵉy, 3∤y. For y, P=151 gives W=33970018. If e≠1, R(3ᵉ)≤27/26 by the elementary loss bound (also valid for e=0), giving I(N)R(x)<1.976. Thus e=1 and R(3)=13/12. If i≤2, or i≤3 and j≤1, using the actual finite partial sums in those slots gives upper bounds 1.98450 and 1.99384. If i≥3 and j≥2, then I(N)R(x)≥I(3³)I(7²)I(13)R(3)>2.0105. If i≥4,j=1,k≥2, the corresponding lower bound I(3⁴)I(7)I(13²)R(3) exceeds 2.0027. Lastly j=k=1 is impossible: σ(N)=σ(3ⁱ)·8·14 is not divisible by 3, whereas 3|x.

**(3,5,31).** Peel x=5ᵉy, 5∤y. For y, P=3001 gives W=2391663. As above, e≠1 implies R(5ᵉ)≤125/124 and I(N)R(x)<1.954, so e=1 and R(5)=31/30. We must have k≥2: if k=1 then σ(y²)=3ⁱ5ʲ, which is impossible by the companion for 3. If i≤5, then

    I(N) R(x) ≤ I(3⁵)·(5/4)·(31/30)·(31/30)·L/(L−2391663) < 1.999816.

If j≤3 the corresponding upper bound is <1.999359. Otherwise

    I(N) R(x) ≥ I(3⁶) I(5⁴) I(31²) (31/30) > 2.000460.

Every possibility contradicts equality. This proves the four-prime obstruction.

## 6. Additional conditional bounds

If N avoids all primes below p, run the first filter with B=lcm(1,…,p−1) and P=801. Compare L/(L−W) times the Euler factors for the first r primes from p onwards with 2. If the product is below 2 then N must have at least r+1 distinct prime factors. The proof checks that no prime was skipped in the threshold list by finding a proper divisor for each gap; the conclusions produce strictly increasing lists of actual prime divisors.

| p | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum number forced | 5 | 8 | 15 | 22 | 46 | 62 | 83 | 107 | 131 | 196 | 235 |

These are lower bounds, not claims of attainability. The hypotheses concern **N=σ(x²)**, not x.
