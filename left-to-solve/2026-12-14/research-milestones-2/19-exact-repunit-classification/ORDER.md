# When a nontrivial root certifies primality

All statements through the four numerical examples below are proved in Lean 4.33.1. These are sufficient tests, not conjectures about how often a witness exists. No novelty claim is made.

## General form

Let N>1, h≥1, q prime, gcd(h,q)=1. Suppose every prime dividing N is 1 modulo h. Suppose

    N + u q = 1 + v q²,   u≥0,   v≥1,
    r = 1 + ((v−1) mod h²),
    r(hq+1) > v + h u + h².                              (A)

If some a satisfies a^q ≡ 1 but a ≢ 1 modulo N, then N is prime. Importantly, the second condition is not gcd(a−1,N)=1.

1. From q | N−1 we have q coprime to N. Write a^q−1=(a−1)S. Since N does not divide a−1, some prime p divides both S and N. If p divided a−1 then S≡q mod p, impossible. Consequently the order of a modulo this one p is q, so q | p−1. This argument is valid even for repeated prime factors of N. See Project19.geometric and Project19.orderFactor.
2. Were N composite, p and N/p would both be greater than 1. Each is 1 modulo h; each is also 1 modulo q, since p≡N≡1 mod q. Thus N=(1+hqi)(1+hqj) with positive i,j. Substituting into the given form of N shows that

       ℓ = v−h²ij > 0,      ℓ q = h(i+j)+u.

   So ℓ≥r. Since i+j≤ij+1,

       ℓ(hq+1) = h²(i+j)+hu+ℓ ≤ h²ij+h²+hu+ℓ = v+h²+hu.

   This contradicts (A). See Project19.bound and Project19.rootCriterion.

## Application to base-five repunits

For k=2m+1 prime put N=(5^k−1)/4, h=2k. Each prime factor p is odd and 5 has order exactly k modulo p, giving the required residue 1 modulo h. If (5^m+1)/2=tq for a prime q coprime to h, then

    N=5t²q²−5tq+1.

Take v=5t², u=5t. Under (A), verifying b^(N−1) ≡ 1 and b^((N−1)/q) ≢ 1 modulo N produces the required root a=b^((N−1)/q). This is Project19.fermatCriterion.

The four checked examples use b=2. The displayed columns are the left and right sides of (A), respectively.

| k | q | t | r(hq+1) | v+hu+h² |
|---:|---:|---:|---:|---:|
|11|521|3|515835|859|
|13|601|13|2640963|3211|
|47|42272797713043|141|8777777353922528987|174511|
|149|510241095096183757930733363918820917976121|5187700453|7924486075632087055798657156752442555084126502903|134561187679955789819|

At k=13, q³=217081801 < N=305175781. The single q alone is below a cubic threshold. The additional forced residue modulo 26 matters. This is not a claim that the combined modulus 26q is smaller than the customary threshold.

## What is still missing

A possible research strategy is to compare the set of k satisfying the structural conditions and the full Fermat congruence with those satisfying the structural conditions and the shorter-exponent congruence. Infinitude of the former and finiteness of the latter would suffice, but **neither of those distribution statements is established here**. The argument does not license assuming that one of these sets is rare, or asserting that this route is easier than the original question.
