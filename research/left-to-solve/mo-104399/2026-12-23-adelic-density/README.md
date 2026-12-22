# MO 104399: one family of Padé fractions at almost every index, simultaneously at every place

Original #56 in the recovered 120-row queue. This is a result for the **original** signed factorial-series question, not an official solution or submission. The independently indexed Left to Solve statement is under statement-mismatch review and only requests p-adic summability, a known fact. No live repository or CI status was queried. Priority for the refinements below is not asserted.

**Result.** Write s∞ = ∫₀^∞ e⁻ᵗ/(1+t) dt and sₚ = ∑ₖ (−1)ᵏk! in ℤₚ. Let qₙ and pₙ be the classical Euler Padé denominator and numerator at z=1. For each fixed prime p, outside at most Cₚ exceptional indices in each dyadic block [2ⁱ,2ⁱ⁺¹), one has

    vₚ(sₚ − pₙ/qₙ) ≥ 2 vₚ(n!) − Oₚ(log n) = 2n/(p−1) − Oₚ(log n).

Consequently for a fixed finite set of primes the discarded indices through X number O(log X), with constants depending on the set. There is one set of integer indices, with only O(log² X) exclusions through X, on which pₙ/qₙ converges to sₚ **at every fixed p** and to s∞ over ℝ. Neither the error constants nor convergence are claimed uniform over primes. This strengthens the p|n approach to simultaneous approximation described by Matala-aho and Zudilin, which is credited below.

An exact complementary refinement: when vₚ(n)>vₚ(sₚ) and sₚ≠0, the Padé error valuation is exactly 2vₚ(n!)+vₚ(sₚ). No assertion is made that every sₚ is rational, irrational, nonzero, or transcendental.

## 1. Classical Padé identities, with an elementary check

Set E(z)=∑ₖ(−1)ᵏk! zᵏ formally. Put Qₙ(z)=∑_{j=0}^n j!·binom(n,j)² zʲ and let Pₙ be the truncation of QₙE to degrees <n. Then qₙ=Qₙ(1)>0, pₙ=Pₙ(1), and

    Qₙ(z) E(z) − Pₙ(z)
        = (n!)² z^(2n) ∑_{k≥0} (−1)^k k! binom(n+k,k)² z^k.       (1)

Indeed for a degree m≥n, divide its coefficient by (−1)^m (m−n)!. The quotient is the sum over j of (−1)^j binom(n,j) (n)_j (m−j)_(n−j), where (x)_j here denotes the *falling* product. This counts, by inclusion–exclusion, injections from n labeled positions into m colors that avoid a distinguished set of n colors. For j specified positions, their forbidden (distinct) images can be chosen in (n)_j ways and the others in (m−j)_(n−j) ways. The resulting quotient is (m−n)_n, zero for n≤m<2n. Substituting m=2n+k gives (1). Evaluation at z=1 in ℤₚ is valid since vₚ(k!)→∞ and all binomials in the series are integers.

For the real place let Dₙ(t)=eᵗ (d/dt)ⁿ(tⁿe⁻ᵗ). Its coefficient of t^(n−j) is (−1)^(n−j) j!·binom(n,j)². Finite geometric division of each term of Qₙ(z)/(1+zt), followed by integration against e⁻ᵗ, gives qₙs∞−pₙ = ∫₀^∞ e⁻ᵗDₙ(t)/(1+t) dt. Integrating by parts n times yields

    qₙs∞−pₙ = n! ∫₀^∞ e⁻ᵗ tⁿ/(1+t)^(n+1) dt.

Boundary terms vanish because derivatives through order n−1 vanish at zero and decay at infinity. Since qₙ≥n! and tⁿ/(1+t)^(n+1) ≤ nⁿ/(n+1)^(n+1) for n≥1, the same full sequence converges to s∞ with positive error ≤1/(n+1). This real identity and the p|n subsequence are already in the cited literature.

## 2. A restricted p-adic interpolation of qₙ

For x∈ℤₚ we may write the continuous interpolation

    q(x) = ∑_{k≥0} (x)_k²/k!.

The binomial polynomial (x)_k/k! is ℤₚ-valued on ℤₚ: it is integer-valued on the dense nonnegative integers, and continuous. Hence each term is uniformly divisible by p^vₚ(k!), proving uniform convergence. At any n∈ℕ the sum truncates to qₙ. The following stronger property is what controls the real-index exceptional set.

Take a∈{0,…,p²−1}, and write x=a+p²u, u∈ℤₚ. Among 0≤j<k at least floor(k/p) indices have a−j divisible by p, and at least floor(k/p²) are divisible by p². Every coefficient of (a+p²u)_k is therefore divisible by p to at least the sum of those floors. After squaring and dividing by k!, coefficient valuations are at least

    gₚ(k)=floor(k/p)+floor(k/p²)−∑_{j≥3} floor(k/pʲ) > k/p−2.

The strict inequality follows by bounding the tail by k/[p²(p−1)] and the first two floors by their arguments minus one each. Thus the series converges for the coefficient sup norm to a restricted power series Fₐ(u) (its coefficients tend to zero as the degree grows); its constant Fₐ(0)=qₐ is positive. In particular it is nonzero on each residue disk as a series. For an explicit bound on the number of zeros, set Kₐ=p(vₚ(qₐ)+3); then terms k≥Kₐ contribute with valuation >vₚ(qₐ) and every lower term has degree ≤2(Kₐ−1). The largest index attaining the maximum coefficient norm is ≤2(Kₐ−1).

Here is the zero-count fact without a black box. If a restricted series f(u)=∑cᵢuᶦ vanishes at α∈ℤₚ, it factors as (u−α)g(u) with restricted coefficients gᵢ=∑_{j≥i+1} cⱼ α^(j−i−1). If N>0 is the largest index of maximal |cᵢ|ₚ, then the largest index attaining the maximum coefficient norm for g is N−1, by ultrametricity and strict domination of the term c_N in g_{N−1}; the N=0 case cannot have a root. Repeated factoring counts all zeros in ℤₚ with multiplicity, at most N. Therefore q has a finite set Zₚ of roots over all p² disks. Around each root α, q(x)=(x−α)^m g(x) for a continuous nonvanishing g on a sufficiently small neighborhood (rescaling u to x just changes a constant factor). By shrinking if necessary vₚ(g) is constant there. Outside these neighborhoods q has valuation bounded above on a compact set where it is nonzero.

## 3. Transfer to integer indices and strict diagonalization

In the block [2ⁱ,2ⁱ⁺¹), let tₚ,i=1+floor(logₚ(2ⁱ)). Eliminate the integers n satisfying n≡α mod p^tₚ,i for at least one α∈Zₚ. Each such residue occurs at most once in the block because the modulus exceeds the length. All other n have distance valuation vₚ(n−α)<tₚ,i for every root. The local factorizations and compactness bound of §2 imply vₚ(qₙ)=Oₚ(i+1). Formula (1) now gives the advertised bound because the remainder sum is integral; the second equality uses vₚ(n!)=n/(p−1)−Oₚ(log n) by Legendre's formula. The bound at the finitely many small n is immaterial.

For a fixed set of finitely many primes take the union of their exceptions in each block. To obtain one infinite simultaneous subsequence, order the primes p₁,p₂,…. In block i take the first k(i) primes, where 0≤k(i)≤i is the largest k for which ∑_{j≤k} |Z_{pⱼ}| ≤ i. Any fixed k is eventually eligible, so k(i)→∞. At most i integers are removed in block i and O(log² X) through X. For each fixed p the valuation bound holds throughout the remaining sequence beyond finitely many blocks. The real convergence of §1 already holds at every n. This is a pointwise diagonalization, not a simultaneous estimate uniform in p.

## 4. Exact normalized remainders and elementary congruences

Let Tₙ,p be the infinite series on the right of (1) at z=1 before the factor (n!)². For each finite cutoff L,

    n divides ∑_{k<L} (−1)^k k! [binom(n+k,k)² − 1].              (2)

In each term, k! binom(n+k,k)=∏_{j=1}^k(n+j)≡k! mod n; multiply the difference by binom(n+k,k)+1. More generally (x)_k−(y)_k is divisible by x−y over integers, and the difference of the squared-binomial weights factors as (binom(x,k)+binom(y,k))((x)_k−(y)_k). Therefore qₙ and all the normalized finite remainders are 1-Lipschitz for every integer modulus. Also qₙ≡q₀=1 mod n.

Taking p-adic limits in (2), Tₙ,p ≡ sₚ mod p^vₚ(n). If vₚ(n)>vₚ(sₚ) finite, then vₚ(Tₙ,p)=vₚ(sₚ), qₙ is a p-adic unit, and (1) supplies the exact error valuation. As a check, s₂≡1−1+2−6≡4 (mod 8), since every subsequent factorial is divisible by 8. Thus the literal example ∏ₚ |sₚ|ₚ(1−p⁻³)=1 cannot hold when read as a product of per-prime factors: each factor is ≤1 and the p=2 factor is 7/32. This does not rule out different adelic identities or settle the broad original request to find relations.

The mod-4 denominator table has no zeros, so v₂(qₙ)≤1 for all n. For p=3,5,13,23,41,43, the mod-p tables have no zeros, so vₚ(qₙ)=0 for all n. Hence the entire Padé sequence converges at these seven fixed places with the stated straightforward exponential error. The square-modulus exceptional classes for p=7 and 11 are respectively n≡16 mod 49 and n≡7 or 103 mod 121, exact across all nonnegative indices.

## 5. Simple denominator roots at p=7 and 11 (paper and replay)

For odd p work on x=a+pu with 0≤a<p. The lower coefficient valuation is 2floor(k/p)−vₚ(k!)→∞, and is ≥2 for k≥2p: letting m=floor(k/p)≥2, the bound is m−vₚ(m!)≥m−(m−1)/(p−1), then round to an integer. The sum through k<2p therefore gives the full polynomial modulo p². Direct finite products yield the following; the replay derives these residues from coefficients, rather than inferring a derivative from evaluations.

    p    a    q(a+p u) mod p²
    7    2    7 + 21u
    11   4    88 + 44u
    11   7    66u

The direct mod-p tables show no other zero classes. For each listed a the series q(a+pu)/p has integral coefficients and reduces to c+du with d a unit. Write it as c+du+pG(u) with restricted integral G; G is 1-Lipschitz since integer powers are. The contraction u ↦ −(c+pG(u))/d on ℤₚ gives a unique root β, and subtracting its value gives vₚ(q(a+pu)/p)=vₚ(u−β) by strict domination. Thus there is precisely one simple root α=a+pβ in each listed disk, and vₚ(qₙ)=vₚ(n−α) throughout that disk. The lift residues of the roots modulo p⁸ are 5,305,148 (p=7), 114,417,098 and 169,962,415 (p=11 in the row order). These higher root lifts are independently replayed, not Lean-kernel claims.

## Verification boundary and sources

EulerAdelic.lean checks the universal integer falling-product identities, factorial cut, all-moduli congruences including (2), the short-interval uniqueness lemma, and the exact denominator residue tables listed in §4, with Lean 4.33.1, trust 0, warningAsError, and kernel decide only. It also checks the finite signed factorial prefix modulo 8 for every cutoff ≥4. It does **not** formalize the analytic factorization, p-adic summability, exact Padé formula (1), real analysis, or the diagonal limit; those are paper arguments. Replay.py uses independent exact integers and two formulas for the Padé data, modular remainder evaluation, direct polynomial coefficients, and finite Hensel lifts. Neither the replay nor a local strict Lean pass is official CI or acceptance.

Primary references: [original problem](https://mathoverflow.net/questions/104399) (statement text also appears in [the indexed Left to Solve record](https://lefttosolve.com/p/mo-104399)); [Matala-aho and Zudilin, Euler's factorial series and global relations](https://arxiv.org/abs/1703.02633), equations (10)–(12) and §3 for the classical remainder and p|n subsequence; [Ernvall-Hytönen, Matala-aho and Seppälä, Euler's factorial series, Hardy integral, and continued fractions](https://arxiv.org/abs/2111.13649) for the shared approximants and continued fraction context.
