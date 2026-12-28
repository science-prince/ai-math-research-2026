# MSE 4756846, irreducibility obstruction for algebraic-factorization route

Paper theorem (finite arithmetic checks separately proven in Lean): let p be one of 53, 73, 107, 113, K=Q(φ) with φ=(1+√5)/2, and H_p(U)=Q_p(U−1,φU+φ⁻¹), where Q_p(x,y)=Σ_{j=0}^{p−1}(−1)^j x^{p−1−j}y^j is the polynomial odd-power quotient. For every algebraic integer unit η∈Z[φ]^× and every positive integer r, H_p(η X^r) is irreducible in K[X]. This rules out a direct polynomial factorization of the Binet expression on these subsequences; it does not imply or disprove existence of prime values. No official submission or full-leaf claim.

1. Let ζ be a primitive pth root of unity and E=K(ζ). Since the prime p is not 5, the cyclotomic extension Q(ζ)/Q is unramified at 5, unlike K. Their intersection is Q, so [E:K]=p−1. The roots of H_p are units of the fractional transformation β=(1−ζφ⁻¹)/(1+ζφ) as ζ varies, and K(β)=E because the transform is invertible. (Only η is assumed an algebraic integer unit; β is not generally integral.) Multiplying the numerators and denominators over all primitive pth roots gives R=N_{E/K}β=φ^{4−p}(φ^p−1)/(φ^p+1). Here 1+φ=φ² and 1−φ⁻¹=φ⁻². The degree of H_p is p−1 because its leading coefficient Q_p(1,φ)>0.
2. For odd p, conjugation sends R to R⁻¹. Write F_j and L_j for Fibonacci and Lucas numbers; let D=L_p. The identity (φ^p−1)/(φ^p+1)=(√5 F_p−2)/L_p gives R∈D⁻¹ Z[φ] and Trace R=(5 F_p F_{p−4}+2 L_{p−4})/D. The Lean file checks that the numerator is coprime to D, that D is odd and coprime to 5, and that D is not any natural perfect power of exponent ≥2. Thus D is the minimal positive integer denominator of R in Z[φ].
3. For Z=N_{E/K}(β/η)=Rη^{−(p−1)}, D remains the minimal denominator because multiplication by a unit preserves it, and N_{K/Q}Z=1. Write Z=(A+Bφ)/D. If a prime ℓ∣D divides its trace numerator 2A+B, then reducing A²+AB−B²=D² yields −5A²≡0 (mod ℓ), so ℓ∣A,B since ℓ∤5. This contradicts minimal D. Thus Trace Z still has reduced denominator D.
4. If Z=W^s for W∈K and s≥2 then N(W)=ε∈{±1}. The trace of W^s is the integer monic polynomial of degree s in Trace W given by the trace-power recurrence u_0=2, u_1=T, u_{j+2}=T u_{j+1}−εu_j. For T=A'/B' in lowest terms, its reduced denominator is (B')^s (the leading term A'^s modulo any prime dividing B' cannot cancel). This contradicts that D is not an sth power. Hence β/η cannot be any prime-th power in E; also it cannot be −4γ⁴ in E, because that would give Z=(2^((p−1)/2) N_{E/K}(γ))^4. By Capelli's binomial theorem, X^r−β/η is irreducible over E. If x is one of its roots, K(x) contains β=η x^r, hence E, so [K(x):K]=r(p−1). The matching-degree polynomial H_p(η X^r) is irreducible.
5. In Binet's formula u=φ^n/ψ^n=(−1)^n φ^{2n}, ψ=−φ⁻¹. Then Q_p(F_n,F_{n+1})=(ψ^n/√5)^{p−1} H_p(u). In an arithmetic progression n=n₀+r t, u=η X^r for η=(−1)^{n₀}φ^{2n₀} and X=(−1)^t φ^{2t}. This is the precise substitution for which the irreducibility claim applies. It does not rule out special numerical factorization or prime/composite periodic constraints.

Capelli reference: https://bibliotekanauki.pl/articles/1359644.pdf#page=1 (the binomial theorem in characteristic zero); all uses above are in characteristic zero.
Lean 4.33.1 --stdin --trust=0 -j1 -M2300 -DwarningAsError=true (integer certificate only):
'FibQuotientIrreducibilityArithmetic.denominator_53' does not depend on any axioms
'FibQuotientIrreducibilityArithmetic.no_power_53' depends on axioms: [propext, Quot.sound]
'FibQuotientIrreducibilityArithmetic.denominator_73' does not depend on any axioms
'FibQuotientIrreducibilityArithmetic.no_power_73' depends on axioms: [propext, Quot.sound]
'FibQuotientIrreducibilityArithmetic.denominator_107' does not depend on any axioms
'FibQuotientIrreducibilityArithmetic.no_power_107' depends on axioms: [propext, Quot.sound]
'FibQuotientIrreducibilityArithmetic.denominator_113' does not depend on any axioms
'FibQuotientIrreducibilityArithmetic.no_power_113' depends on axioms: [propext, Quot.sound]
EXIT 0 SECONDS 3.248621 BYTES 4235 SHA256 8f53cfab3691d2a46ea73a8ac6b3a0c261b6b10b627e6a760680a07a7ca9a9cd
