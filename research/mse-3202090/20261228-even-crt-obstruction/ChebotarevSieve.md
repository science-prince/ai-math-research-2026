# Exponent-uniform Chebotarev sieve for the cubic Pillai branch

2026-12-28. Target: [mse-3202090.R1.H2.R3.H1](https://lefttosolve.com/p/mse-3202090.R1.H2.R3.H1). These are necessary local conditions and bounds on their prime candidates, not a full Lean proof of H1 or an official submission. Analytic statements below are paper proofs. Only the elementary plus-one congruence and finite example list are kernel-checked in the companion Lean file.

## Simple fixed cubic, relative density zero

From p³−p=q^m−q with m even, if a prime ℓ divides q+1 then q≡−1 (mod ℓ), so p³−p≡2 (mod ℓ). Thus the fixed monic cubic f(Z)=Z³−Z−2 must have a root modulo every prime divisor of q+1. Equivalently, for any ℓ with no root, q must avoid the residue −1 modulo ℓ. This condition does not depend on m or any bound on m. It holds also for composite p and q; stating the density among prime q comes afterwards.

The rational root test at ±1 and ±2 shows f irreducible over Q. Its discriminant 4−108=−104 is not a square; its splitting group is S₃. For unramified ℓ, the factorization cycle pattern of f modulo ℓ is the Frobenius permutation on three roots. The polynomials with no root correspond exactly to the two 3-cycles. Therefore by [Chebotarev's density theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf) the set B of no-root primes has natural prime density 1/3, with any discarded ramified primes irrelevant.

In particular its reciprocal prime sum diverges: for sufficiently large y its counting function is at least c y/log y for c>0, and partial summation gives a lower bound c log log y−O(1). For any finite S⊂B excluding ℓ=2, the permitted reduced residues modulo M=∏_(ℓ∈S)ℓ have proportion exactly

    ∏_(ℓ∈S) (ℓ−2)/(ℓ−1)
      = ∏_(ℓ∈S) (1−1/(ℓ−1)).

Primes dividing M are finite exceptions. Each factor is positive, and by divergence the product tends to zero as S exhausts B. The prime number theorem in arithmetic progressions for each fixed M bounds the upper relative density of the set satisfying all local constraints by each such product; hence it is zero. This restricts the *local candidate set*, independently of the earlier global effective finiteness argument. It does not establish nonexistence: every finite choice of these moduli still permits q≡1 (mod M).

Lean: CubicPlusOne.hasRoot proves the congruence for every ℓ≥2. CubicPlusOne.noForbiddenDivisor proves the exclusion whenever the residue root check is false. The first checked no-root primes are 3, 5, 7, 17, 37, 43, 47, 71, 109, 131, 139, 151, 179. Lean 4.33.1 strict kernel EXIT0, 3.852 s, seven printed axiom audits, all standard only or axiom-free.

## Primitive fourth roots, all even exponent classes

Fix m modulo 4, either 0 or 2. For ℓ≡1 (mod 4), let a be either primitive fourth root in F_ℓ. If q≡a, then in the class m≡0 the right side is 1−a; in class m≡2 it is −1−a. Since Z³−Z is odd, the latter is in its image exactly when 1+a is, which interchanges a and −a. Thus in each fixed class there are equally many forbidden order-four residues, denoted w4(ℓ); the actual sets may differ by a sign.

This count equals the number of prime ideals of K=Q(i) of norm ℓ at which F(Z)=Z³−Z−(1−i) has no root, because the two ideals select the two reductions of i. Discard finitely many ramified primes; other rational primes contribute w4=0. F is irreducible over K: the prime above 5 with i→3 reduces its right side to 3, whereas the image of Z³−Z modulo 5 is {0,1,4}; a global root of the monic cubic would be integral and reduce to a root. Its discriminant 4+54i has norm 2932=4·733, not a rational square, so it is not a square in K. Again the Galois group is S₃, and the no-root prime ideals have density 1/3 among prime ideals of K. Degree-two prime ideals have summable reciprocals of norms; they do not influence the first-degree rational weighted harmonic sum. Thus for y→∞,

    Σ_(ℓ≤y) w4(ℓ)/ℓ = (1/3) log log y + O(1).

The O(1) follows by partial summation from fixed-extension effective Chebotarev, with the conventional possible exceptional term integrable for the fixed β<1; see [Serre's effective Chebotarev summary](https://www.college-de-france.fr/media/jean-pierre-serre/UPL7902704499476033975_UPL61373_Serre_Chebotarev.pdf#page=11). The same reasoning yields Σ_(ℓ≤y, ℓ∈B) 1/ℓ=(1/3)log log y+O(1).

## Primitive cube roots in class m≡2 (mod 6)

Here m≡2 (mod 3). For q mod ℓ a primitive cube root a, the right side becomes a²−a, one of the two square roots of −3 since a²+a+1=0. The other primitive cube root gives the opposite sign; away from ℓ=2,3 these are distinct. For ℓ splitting in K=Q(s), s=√−3, the two choices correspond exactly to its two prime ideals of norm ℓ. The cubic G(Z)=Z³−Z−s is irreducible over K: if an x∈K were a root, u=x² would solve u(u−1)²=−3. The monic cubic U³−2U²+U+3 has no rational root (±1,±3), so its roots have degree 3 over Q and cannot lie in the quadratic K. The discriminant of G is 85, not a square in this imaginary quadratic field. Indeed, a square (a+bs)² equal to positive 85 must have ab=0; either a²=85 in Q or −3b²=85, both impossible. So the no-root prime ideals again form a Chebotarev class of density 1/3. If w3(ℓ) counts the forbidden primitive order-three residues, the same weighted harmonic sum is (1/3)log log y+O(1). For m≡4 (mod 6) we take w3=0; then q^m−q is identically zero on order-three residues, so none are added by this test.

## Quantitative locally admissible prime-base count

For each of the four m classes 2,4,8,10 modulo 12, sieve q in [1,X] by the following disjoint forbidden residues at each prime ℓ>7 (discard finitely many further exceptional primes): 0 because q is prime, −1 if ℓ∈B, the w4 order-four residues for this m mod 4, and the w3 order-three residues when m≡2 mod 6. The mutually different residue orders justify addition; no independence between splitting fields is asserted or needed. Denote the total number forbidden by ρ(ℓ)≤6, and set g(ℓ)=ρ(ℓ)/ℓ. The above effective harmonic estimates and the ordinary prime Mertens estimate give

    ∑_(ℓ≤y) g(ℓ) = κ log log y + O(1),
    κ=1+1/3+1/3=5/3 for class 4 mod 6,
    κ=1+1/3+1/3+1/3=2 for class 2 mod 6.

The omitted finitely many ℓ have no effect on κ. Consequently ∏_(ℓ≤y)(1−g(ℓ)) ≍ (log y)^(−κ).

Here is an explicit way to apply [Selberg's upper-bound sieve](https://ford126.web.illinois.edu/sieve2023.pdf#page=43). For squarefree d, the simultaneous forbidden residues number ρ(d)=∏_(ℓ|d)ρ(ℓ), via CRT, and their count on [1,X] is Xg(d)+O(ρ(d)). For the Selberg weight cutoff z=X^(1/3), the standard quadratic minimization gives main term X/G(z), where G(z)=Σ_(d≤z, d squarefree)∏_(ℓ|d)g(ℓ)/(1−g(ℓ)), using only primes in the sieve. The ordinary minimizing weights satisfy |λ_d|≤1: the weight size is G_d(z/d)∏_(ℓ|d)(1−g(ℓ))^−1/G(z), with G_d the coprime-to-d sum, and including all divisors of d times these coprime indices in G(z) bounds the numerator. Therefore the total residue-count error is O(Σ_(d,e≤z)ρ(lcm(d,e)))=O(z²(1+log z)^10), using ρ(lcm(d,e))≤6^(ω(d)+ω(e)) and the elementary Σ_(d≤z)τ₆(d)≤z(1+log z)^5.

To lower-bound G(z), normalize its product weights on all squarefree d supported on ℓ≤z^η. Each prime is then chosen with probability g(ℓ), independently, and the expectation of log d is at most 6Σ_(ℓ≤z^η)(log ℓ)/ℓ=O(η log z). Choose an absolute fixed η small enough that this is at most half log z. Markov shows at least half the mass is on d≤z. Hence G(z)≥(1/2)∏_(ℓ≤z^η)(1−g(ℓ))^−1 ≫ (log z)^κ. Thus, adding back the O(z) prime bases q≤z that could have been discarded by their own residue zero, the number of locally admissible prime bases is

    O(X/(log X)^2) in the class m≡2 (mod 6);
    O(X/(log X)^(5/3)) in the class m≡4 (mod 6).

The bounds are uniform over m with no upper bound: each uses a fixed m mod 12, then a finite union of the two relevant classes. They have no certified explicit finite constants here and do not prove H1 or refine the earlier finite interval count. They quantify a separate local sieve and strengthen the relative prime-density-zero statement.
