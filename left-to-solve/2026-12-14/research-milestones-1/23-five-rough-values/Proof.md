# Five is sharp: long runs of rough values for OEIS A157200

For a positive integer n put P(n)=n(2n)^n−1. The conjecture [A157200](https://oeis.org/A157200) and its [formal target](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/oeis-a157200.lean) ask for infinitely many distinct **prime** values. This note proves a different, unconditional result. No originality priority or official verification is asserted.

**Theorem.** For all sufficiently large X, at least c X/(log X)^10 integers X/2 < k ≤ X satisfy
  p ∤ P(k+i)  for every 0 ≤ i ≤ 4 and every prime p ≤ X^(1/110),
with an absolute c>0. The run length five is best possible: among any six consecutive positive indices, one is 4 modulo 6 and gives a multiple of 3 (strictly greater than 3). The lower bound even holds with the extra conditions k ≡ 10054805 modulo 529200 and p ∤ k+i+1 for 0 ≤ i ≤ 4, 7 < p ≤ X^(1/110).

This is a lower bound for five actual small-prime-free values, not just a negative result on a selected sieve. In particular the least prime factors can all exceed a fixed positive power of the scale of their indices. It provides no prime-value lower bound: P(n) grows roughly like exp(n log n), enormously larger than any fixed power of n.

## 1. A predictable equal-cost sieve

Write d_i=6+i, K_i=k+i+1. On k≡5 (mod M), M=16·27·25·49=529200, the powers of 2,3,5,7 in K_i are exactly those in d_i, since each of these four prime powers in M is higher than the corresponding powers in 6,…,10. The five P(k+i) are all free of these four primes: base and positive exponent may be reduced modulo p and p−1, respectively (non-unit bases give −1), reducing to k=5. Since 10054805=5+19 M, the congruence is the one above.

For p>7 put
  r_d(p) = #{x mod p : x^d ≡ 2},   a_p = 5 + Σ_{i=0}^4 r_{d_i}(p).
Then a_p ≤45 and a_p < p. The only checks beyond the degree bound are:

| p | 11 | 13 | 17 | 19 | 23 | 29 | 31 | 37 | 41 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| a_p | 7 | 6 | 11 | 6 | 13 | 6 | 17 | 6 | 9 | 8 |

On any history surviving all earlier sieve tests (defined below), gcd(K_i,p−1)=gcd(d_i,p−1): primes q>7 below p have already been excluded from every K_i. Conditional on k modulo p−1, exclude from the p-coordinate the classes K_i=0 (mod p) and the solutions of
  (2(k+i))^K_i ≡ 2 (mod p).
The latter are exactly p | P(k+i) because 2P(n)=(2n)^(n+1)−2. In the cyclic group of units the power map has image and kernel size determined by the gcd of exponent and p−1, and k↦2(k+i) is bijective. Thus the union excludes at most a_p classes.

Make an artificial exclusion indicator I_p depending **only** on k modulo p(p−1): for each exponent residue, if the gcd equalities hold, pad the exclusion union to exactly a_p classes with the least unused residues; otherwise take any fixed a_p classes. Use the positive exponent representative to handle zero bases. The choice in the second case does not matter. By induction over p, on our initial progression, I_p=0 throughout 7<p≤Y implies all desired exclusions up to Y.

For calculation on a complete residue system modulo the lcm of M and these p(p−1), condition on k≡5 (mod M). Reveal the full prime-power CRT coordinates in increasing prime order. The p−1 residue is known when p is reached and k mod p is fresh uniform for every p>7. Thus the artificial indicators are **jointly independent** Bernoulli variables with deterministic parameters w_p=a_p/p. This independence is not asserted for the actual divisibility tests or for short intervals of k.

## 2. Density and truncation

For each fixed d=6,…,10 the polynomial x^d−2 is Eisenstein at 2. In its fixed splitting field the Galois group acts transitively, so by the orbit-counting lemma the mean number of fixed roots is 1. Outside the finitely many ramified primes, this is the Frobenius description of r_d(p). The fixed-field unconditional Chebotarev estimate ([Lagarias–Odlyzko, Thm 1.3](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko-dyslexic.pdf); the possible exceptional zero is fixed below 1) and partial summation give
  Σ_{7<p≤y} w_p = 10 log log y + C + o(1).
Indeed the prime-counting error for each of the finitely many conjugacy classes is integrable against dx/x². Since Σ w_p² is finite, ∏_{7<p≤y}(1−w_p) ∼ c₀/(log y)^10, c₀>0.

Fix y₀ so large that for y≥y₀ the block √y<p≤y has Σ w_p ≤ 7 and ∏(1−w_p)≥exp(−7.2). This is possible since 10 log 2 < 7. Let Y=X^(1/110), Y_j=Y^(2^(−j)). For all j≥0 with Y_j≥y₀ use the block Y_{j+1}<p≤Y_j. Include the remaining primes 7<p≤Y_{last+1}<y₀, as well as our initial progression, in a single exact prefix indicator B, of period bounded by a constant. In a block write D_j=Σ I_p, S_j=1[D_j=0], r_j=24+2j and
  U_j=Σ_{s=0}^{r_j}(−1)^s binom(D_j,s),  E_j=binom(D_j,r_j+1).
The Bonferroni inequalities S_j≤U_j≤S_j+E_j and a telescoping product yield
  B ∏ S_j ≥ V := B(∏ U_j − Σ_j E_j ∏_{l≠j} U_l).
By CRT independence, conditional on the initial progression each U_j has mean at least exp(−7.2) and each E_j has mean at most 7^(r_j+1)/(r_j+1)!. The sum of the ratios of these means is at most
  exp(7.2) Σ_{j≥0} 7^(25+2j)/(25+2j)! < 1/2
(the ratio of successive summands is at most 49/(26·27)). Hence the **unconditional** CRT mean of V is ≥ (1/(2M)) ∏_{7<p≤Y}(1−w_p) ≫ (log Y)^(−10).

## 3. Transfer to ordinary indices

Every expanded monomial B ∏_{p∈A} I_p has period dividing the full CRT modulus and no greater than C₀ ∏_{p∈A}p(p−1), with C₀ an absolute prefix constant. Its CRT mean is at most ∏_{p∈A} a_p/p by the preceding independence. The number of successful residues in one such period is therefore at most C₀ ∏_{p∈A}(45p). On any interval of length X/2 the counting error from the CRT prediction is bounded by this number, by counting each residue separately.

Let J be the number of blocks, O(log log X). For each of the J+1 products in V, at most 25+2j primes are chosen in block j. Summing the absolute counting errors over all monomials with multiplicity gives at most
  C₀(J+1) ∏_{0≤j<J}(1+45Y_j²)^(25+2j)
  ≤ exp(O((log log X)²)) Y^(2 Σ_{j≥0}(25+2j)/2^j)
  = X^(108/110+o(1)).
Here the product estimate uses the elementary symmetric sums of the weights 45p, whose sum per block is at most 45Y_j². This error is o(X/(log X)^10), proving the lower bound. Nothing requires the entire CRT modulus to be smaller than X.
