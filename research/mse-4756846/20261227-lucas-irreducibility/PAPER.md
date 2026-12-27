# MSE 4756846: irreducibility on all algebraic-unit decimations for four Fibonacci-quotient exponents

December 27, 2026. Target context: [the official registered finite leaf](https://lefttosolve.com/p/mse-4756846.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2) asks for one prime quotient at each exponent 53, 73, 107 and 113 in the [original Fabius Wiesner conjecture](https://math.stackexchange.com/questions/4756846/conjecture-about-prime-numbers-and-fibonacci-numbers). The accepted parent reduction is [bigdegenenergy #343380](https://github.com/lefttosolve2/open-math-agents/pull/343380), blob 05562aba8323eb40f39a1918905ec836032768ee. **No witness is proved here**, the finite registered leaf is still open, and the original quantified problem is not solved. This is a new independent structural result relative to the personal team's existing fixed-divisor sieves and bounded-index tests; no external priority is claimed.

## The proposition

Write φ=(1+√5)/2, K=Q(φ), L_j the Lucas sequence with L_0=2, L_1=1. If p≠5 is an odd prime and a rational prime ℓ not dividing 5p satisfies v_ℓ(L_p)=1, define
  Φ_p(A,B) = (A^p+B^p)/(A+B) = Σ_{i=0}^{p−1} (−1)^i A^{p−1−i} B^i,
  P_ε(X) = Φ_p(X−ε, φ X+ε φ⁻¹), where ε∈{−1,1}.
Then for every m≥1 and every unit u in the ring of integers of K, **P_ε(u T^m) is irreducible over K**. In fact u need only be a nonzero field element that is a unit at the chosen valuation. The hypothesis holds for p=53,73,107,113 with the exact table below.

For n≥2, Binet's identity gives
  Q_p(n) = (F_n^p + F_{n+1}^p)/(F_n+F_{n+1})
         = P_{(-1)^n}(φ^{2n}) / ((√5 φ^n)^{p−1}).
On a parity-fixed progression n=r+d k this singles out u=φ^{2r} and m=2d; split further by k parity if d is odd. The numerator polynomial remains irreducible in the geometric parameter φ^k, even allowing every such positive-integer decimation and unit scaling. This excludes systematic factorization by that substitution into polynomials over K. It says nothing about primality of individual integer values, numerical factorizations, or all possible non-polynomial identities.

## Proof

Let F=Q(ζ_p), E=K(ζ_p). The fields K and F are linearly disjoint: K⊆Q(ζ_5), and Q(ζ_p,ζ_5)=Q(ζ_{5p}) with degree 4(p−1), the product of the two individual degrees. Thus [E:K]=p−1. In fact ℓ is unramified in E since E is a subfield of Q(ζ_{5p}) and ℓ does not divide 5p. No unramifiedness assumption is needed in the norm-valuation formula below.

In E put A=1−ζ_p/φ and B=1+ζ_p φ. Both are algebraic integers because φ is a unit. The identity A−B=−ζ_p√5 means no prime ideal above ℓ can simultaneously divide A and B. Conjugation of K over Q swaps A and B. The norm calculation, using p odd, is
  N_{E/Q}(A) = ∏_{ζ ≠ 1, ζ^p=1}(1−ζ/φ)(1+ζφ)
             = (1−φ^(−p))(1+φ^p)/((1−φ⁻¹)(1+φ))
             = φ^p−φ^(−p) = L_p.
The denominator in this product is 1. In
  1 = v_ℓ(L_p) = Σ_{𝔩|ℓ} f(𝔩/ℓ) v_𝔩(A),
all summands are nonnegative integers, with normalized ideal valuations. There is exactly one prime ideal above ℓ **dividing A**; it has f=1 and v_𝔩(A)=1. This is not a claim that only one prime ideal lies above ℓ. At that ideal, B is a unit by the difference identity. Consequently for γ=ε A/B we have v_𝔩(γ/u)=1. There is no cancellation of nonunits in this calculation.

Since Φ_p(A',B')=∏_{ζ≠1}(A'+ζ B'), γ is a root of P_ε. Also K(γ)=E: solving the Möbius relation gives
  ζ_p = (ε−γ)/(φ γ+ε φ⁻¹).
The denominator equals ε(φ+φ⁻¹)/B and is nonzero. The degree of P_ε is p−1 since its leading coefficient is Φ_p(1,φ)≠0. For any θ with θ^m=γ/u, the polynomial T^m−γ/u is Eisenstein at the discrete valuation v_𝔩 (monic, all intervening coefficients zero, constant term of valuation exactly one); it is irreducible over E. Further, γ=u θ^m lies in K(θ), so E⊆K(θ) and [K(θ):K]=m(p−1). The element θ is a root of P_ε(u T^m) of that same degree, proving the claim.

**Independent local check.** The tabled x is a common residue root of Y²−Y−1 and Y^p−1, with x≠1, modulo ℓ. The derivatives are nonzero (ℓ∤5p), so Hensel gives lifts φ and ζ in Z_ℓ, both units, the latter primitive of order p. Then L_p=(φ^p−1)(φ^p+1)/φ^p, where φ^p+1 is a unit, gives v_ℓ(φ^p−1)=1. The geometric sum for φ^p−ζ^p is p x^{p−1} mod ℓ, a unit, hence v_ℓ(φ−ζ)=1 as well. The denominator is 1+x²≠0 mod ℓ; if x²=-1 and x²−x−1=0 held, x=-2 and ℓ would divide 5. This gives the same Eisenstein place without any reliance on a cancellation argument.

| p | L_p | ℓ of valuation one | x mod ℓ |
|---:|---:|---:|---:|
| 53 | 119218851371 | 119218851371 | 36840651124 |
| 73 | 1803423556807921 | 151549 | 68610 |
| 107 | 22997334743627409910279 | 47927441 | 40458140 |
| 113 | 412670427844921037470771 | 412670427844921037470771 | 127522175280061111090224 |

Each ℓ is prime by an exact Lucas multiplicative-order certificate, not probable-prime testing. A fully factored ℓ−1 and base b satisfy b^{ℓ−1}=1 mod ℓ, with b^{(ℓ−1)/r}≠1 for every prime r|ℓ−1. Thus b mod ℓ is a unit of order exactly ℓ−1. The ring Z/ℓZ has exactly ℓ−1 nonzero residues, so every nonzero residue is a unit and ℓ is prime. The largest factor r tested by trial division is 54833, with √r<235; the certificates also verify ℓ≡1 mod p and ℓ≡±1 mod 5. The companion exact Python script checks all these integer facts and prints the residues. The companion Lean code separately kernel-checks the binary modular exponentiation identity, four Lucas/divisibility/root rows, and four complete modular certificate data rows. The order-to-prime argument and the algebraic-number-theory proof above are paper arguments, not claimed as Lean theorems. No official submission is warranted for this alone.
