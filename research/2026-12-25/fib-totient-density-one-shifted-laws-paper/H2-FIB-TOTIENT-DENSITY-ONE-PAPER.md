# Fibonacci totients: shifted atomlessness and density-one global uniqueness

Paper-only byproduct of Wider's MSE1595838 rank work. Not a Lean verification, official submission, proof of a finite H2 interval, or proof that all sufficiently large Fibonacci totients are distinct. No novelty claim.

## Prior results and scope

[Deshouillers and Luca, *On the Distribution of the Euler Function with Fibonacci Numbers*, Fibonacci Quarterly 49(2), 102–109 (2011)](https://www.fq.math.ca/Papers1/49-2/DeshouillersLuca.pdf) record the existing continuous one-dimensional distribution for φ(F_n)/F_n and prove that its CDF is strictly increasing. [Luca, Mejía Huguet and Nicolae, *On the Euler Function of Fibonacci Numbers*, J. Integer Sequences 12, Article 09.6.6 (2009)](https://cs.uwaterloo.ca/journals/JIS/VOL12/Mejia/luca31.pdf) prove topological density of the finite vectors of consecutive totient ratios. Existence/continuity of the one-dimensional law is credited as known. Topological density of a sequence by itself does not imply atomlessness or a limit distribution for its empirical frequencies. The following gives a direct shifted empirical-law argument and a density-zero consequence for the question's equality obstruction. The primary sources searched and the [original MSE distinctness question](https://math.stackexchange.com/questions/1595838/are-all-totient-values-of-fibonacci-numbers-distinct) are cited for context; the searches did not establish priority for either the shifted law or the global density-one corollary. No originality is asserted.

## The assertion

Let a_1,…,a_d be distinct fixed nonnegative integers, let c_1,…,c_d be real and not all zero, and let F_0=0,F_1=1 be the Fibonacci sequence. Put X(n)=φ(F_n)/F_n for n≥1. Then the empirical laws over n=1,…,N of the vector (log X(n+a_j)) converge weakly. Every nonzero linear projection of its limiting law has no atoms. In particular, for every fixed integer h≥1, the empirical distribution of φ(F_{n+h})/φ(F_n) converges to an atomless probability law on positive reals, and the set of n for which these two totients are equal has natural density zero. Moreover, the set of indices n that share their Fibonacci totient with any other index m≠n has natural density zero; equivalently the uniqueness sought in MSE1595838 holds on a density-one set of indices, even when all other indices are allowed as possible collision partners.

## 1. Rank of apparition and uniform log-tail

For each prime p, the recurrence on pairs modulo p is invertible: (x,y) goes to (y,x+y), with inverse (u,v) going to (v−u,u). Its finite orbit from (0,1) is periodic, so the first positive index r_p with p dividing F_{r_p} exists. Fibonacci strong divisibility gcd(F_n,F_m)=F_gcd(n,m) shows p divides F_n exactly when r_p divides n: apply the identity and the minimality of r_p for one implication, and ordinary Fibonacci divisibility for the other. Strong divisibility itself follows by the Euclidean algorithm from the addition formula and coprimality of adjacent Fibonacci numbers. Since p≤F_{r_p}≤2^{r_p}, we have r_p≥log₂ p. The weak growth bound follows by induction directly from the recurrence.

Let b_p=−log(1−1/p), so 0<b_p≤2/p. Euler's product gives
    log X(n) = −∑_p b_p 1_{r_p divides n}.
For primes p>y and n=1,…,N, the nonnegative omitted log-tail at shift a has average at most
    (1+a/N) ∑_{p>y} b_p/r_p.
Indeed the number of multiples of r_p in [1+a,N+a] is at most (N+a)/r_p; no summation of a spurious +1 per prime is needed. Then
    ∑_{p>y} b_p/r_p ≪ ∑_{p>y} 1/(p log p) ≪ 1/log y,
by the elementary Chebyshev upper bound π(x)≪x/log x, e.g. summing over exponentially spaced bins. For completeness, every prime in (m,2m] divides the central binomial coefficient, so the sum of its logarithms is at most 2m log 2. Dyadic summation gives θ(x)≪x and comparison above √x gives the quoted π(x) bound.

## 2. Haar model and weak convergence

Let U be Haar-uniform in the profinite integers, or equivalently choose independent Haar-uniform coordinates U_q in Z_q over prime q. The Chinese remainder theorem gives P(r divides U+a)=1/r for every positive integer r and fixed a. Define
    L_a(U) = −∑_p b_p 1_{r_p divides U+a}.
Its expected absolute sum is finite by Section 1, so it converges absolutely a.s., simultaneously for every shift in any fixed finite family. In particular exp(L_a(U)) is strictly positive a.s.

If the sum is truncated to p≤y, the finite vector depends only on U modulo M_y=lcm(r_p:p≤y). The integer sample has the same limiting truncated vector law because every residue class modulo M_y has frequency 1/M_y. Uniform mean absolute tail control for integer samples, and the same expected tail bound for U, allow the limit N→∞ first and y→∞ second for any bounded Lipschitz test function. Such tests determine weak convergence. Thus the limiting joint vector is (L_{a_j}(U)); the exact dependence between shifts and primes is retained, not replaced by independent indicators.

## 3. Fair active residues and atomlessness

Fix a_* with nonzero coefficient c_*. Consider primes q large enough that the residues −a_j modulo q are all distinct and there exists a residue b_q avoiding all of them. Put a_q=−a_* mod q, in {0,…,q−1}. Represent the uniform first q-adic digit by:
1. an independent activation B_q, with probability 2/q of being active;
2. if active, an independent fair choice between a_q and b_q;
3. if inactive, a uniform choice in the complementary residues.

Write U_q = R_q + q T_q with its first digit R_q in that standard range and T_q independent Haar-uniform in Z_q. This has the correct q-adic distribution. All choices for different q can be made independently, and other coordinates retain their usual distributions.

The sum of activation probabilities diverges because ∑_q 1/q diverges. One elementary argument is that the product of (1−1/q)^{-1} over q≤x dominates the harmonic sum through x; it would be bounded if the prime reciprocal sum converged. Independence and Borel–Cantelli then imply that infinitely many q activate a.s.

Fix an activated q, its higher digits T_q, and every other coordinate. Switching b_q to a_q leaves the q-adic valuations of U+a_j zero for all j≠*, in both settings. Therefore every divisibility test by r_p for those shifts is unchanged (if q divides r_p the test is false in both settings, otherwise q is irrelevant). For a_*, the q-adic valuation increases from zero to at least one, so no rank divisibility is lost. At least one rank is gained: take any prime p(q) dividing F_q>1 for prime q≥5. Its rank divides q and is not 1, hence equals q. This lowers L_{a_*} strictly whenever both sums are finite. The linear projection changes strictly in one direction, determined by the fixed sign of c_*, in every active coordinate.

Condition on all activations, higher digits, complementary first digits, and the fair choices outside the first m active primes. Those first m coins remain independent fair coins because their indices were chosen only from the activations. For almost every conditional environment all 2^m resulting choices give finite log values for every relevant shift: their conditional probabilities are each 2^{-m}, while the unconditional event of any infinite log has probability zero. The strict switch argument therefore applies along every edge of this finite cube.

For a fixed real target value t, the coin choices realizing t form an antichain under coordinatewise order: any two strictly comparable choices yield different projection values. A random maximal chain meets an antichain at most once, giving the usual Sperner bound on its size, at most binomial(m,floor(m/2)). The conditional (hence unconditional) probability of this target value is at most binomial(m,floor(m/2))/2^m→0. Therefore the linear projection is atomless. This proves continuity of its CDF, not existence of a density with respect to Lebesgue measure.

For the adjacent ratio alone one may simply use q-residues 0 and 1 and q≥5. When toggling 1 to 0, the valuation of U in the q-coordinate increases but that of U+1 stays zero; thus only the denominator product can change, and it decreases strictly.

## 4. Equality consequence for the original Fibonacci question

For fixed h, F_{n+h}/F_n→g^h, where g=(1+√5)/2. Applying the joint weak convergence and continuity of exponentiation, the empirical law of φ(F_{n+h})/φ(F_n) converges to the law of
    g^h exp(L_h(U)−L_0(U)).
By Section 3 it has no atom at 1 or at any other positive value. The proportion of exact ties has limsup at most the limiting mass of the closed set {1}, namely zero (equivalently use decreasing closed intervals around 1). This covers each fixed h individually and any fixed finite set of gaps. A countable union of density-zero sets need not have density zero; the next section handles unbounded gaps with separate estimates. Nothing here proves that there are only finitely many ties or verifies a case in the registered finite Lean H2.

A uniform strengthening is available for any fixed multiplicative relation between finitely many shifts whose exponents sum to zero: the logarithm of the deterministic Fibonacci-factor part converges to a constant by Binet's formula, and the residual nonzero projection is atomless. A fixed equality again has density zero.

## 5. Global uniqueness for a density-one set of indices

Write T(n)=φ(F_n). Define R_- to be the indices m with T(m)=T(n) for some n<m, and R_+ the indices n with T(n)=T(m) for some m>n.

First fix 0<ε<1. If m∈R_- and X(m)≥ε, then
    ε F_m ≤ T(m)=T(n) ≤ F_n.
The Fibonacci recurrence gives F_{k+1}/F_k≥3/2 for k≥2: the ratio lies in [3/2,2] by induction from F_3/F_2=2. There is at most one initial factor F_2/F_1=1, so m−n≤1+log_{3/2}(1/ε). Thus, for fixed ε, all such m are in a finite union of translates of fixed-gap tie sets, which have density zero by Section 4. The discarded m with X(m)<ε have limiting frequency equal to the probability that exp(L_0(U))<ε, at continuity points. As ε tends to zero that probability tends to zero because exp(L_0(U))>0 a.s. (Alternatively, the uniform mean log bound in Section 1 gives this negligibility directly by Markov.) It follows that R_- has natural density zero.

For R_+ a second step is needed: R_- of density zero by itself would not control first occurrences whose only repeats are arbitrarily later than the counting range. For every integer M≥1, the prime-power product yields φ(M)≥sqrt(M/2). For p≥3 and exponent e≥1, p^{e−1}(p−1)≥p^{e/2}, since (p−1)^2≥p and e−1≥0. The only possible loss is 1/sqrt(2) at the single p=2 factor, and the inequality also holds for M=1. In particular φ(F_m)→∞, so each equality class is finite. If T(m)=T(n), then
    F_m ≤ 2 T(m)^2 = 2 T(n)^2 ≤ 2 F_n^2 ≤ F_{2n+1},
where the last bound follows from F_{2n+1}=F_n^2+F_{n+1}^2. Hence any later repeat has m≤2n+1. Map each n∈R_+ to the immediate next index m with the same value of T. This map is injective because within the sorted indices of any one value an index has only one immediate predecessor, and different values cannot map to the same index. For n≤N the image lies in R_-∩[1,2N+1]. Therefore
    |R_+∩[1,N]| ≤ |R_-∩[1,2N+1]| = o(N).
The set of all indices sharing their totient with another index is R_-∪R_+, of natural density zero. In particular T(1),…,T(N) take N−o(N) distinct values. This allows both finite or infinite sets of exceptional indices and is strictly weaker than the conjecture that there are no exceptions above index 8. No official finite H2 progress is claimed.

## Finite sanity replay

The accompanying exact rational CRT replay covers primes ≤31, period 2520, and checks the sign of both active coin switches for each conditional environment in the adjacent and a three-shift example. The 576 exact edges are a sanity check of the discrete coupling, not a finite test of the asymptotic theorem, an official proof, or a claim of an absolute-continuous density.
