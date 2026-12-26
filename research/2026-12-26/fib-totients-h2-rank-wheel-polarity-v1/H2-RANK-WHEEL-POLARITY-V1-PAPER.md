# Using the sign of the classical Fibonacci congruence in candidate generation

Paper and exact arithmetic only. No new Lean-checked comparisons, no official checker result, and no claim that the underlying Fibonacci congruence or quadratic reciprocity is new.

For a prime p > 5, in an algebraic closure of F_p take δ² = 5, and put α = (1+δ)/2, β = (1−δ)/2. The quadratic character χ = (5/p) satisfies δ^p = χδ by Euler's criterion. If χ = 1, Frobenius fixes both α and β; since αβ = −1, both (p−1)-st powers equal 1. If χ = −1, Frobenius interchanges them and both (p+1)-st powers equal −1. The usual Binet identity, valid here since α−β = δ is nonzero, gives p | F(p−1) in the first case and p | F(p+1) in the second. Quadratic reciprocity at 5 gives (5/p) = (p/5): the positive sign is exactly residues 1,4, and the negative sign exactly 2,3.

For p | F(m), the identity gcd(F(m),F(k)) = F(gcd(m,k)) with the corresponding signed k = p−1 or p+1 gives a divisor r of m supporting that prime and dividing the correct, not merely one of the two, signed neighbors. Thus each positive-anchor progression in the existing rank cover may keep only numbers congruent to 1,4 mod 5, and each negative-anchor progression only residues 2,3. The wheel and any early exact nondivisibility tests may be intersected with these conditions without removing a genuine prime. This use of the sign in the candidate union is the new proof refinement, not the classical supporting theorem.

Same 314 difficult rows; the two left columns are from the existing unsigned wheel-plus-prefix experiment. “True residual” means code 255 in the original frozen route table.

| Exact early remainder probes at most | Unsigned successes | Unsigned true residuals | Signed successes | Signed true residuals |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 50 | 23 | 146 | 102 |
| 8 | 67 | 37 | 172 | 125 |
| 16 | 86 | 54 | 193 | 144 |
| 32 | 113 | 71 | 212 | 161 |
| 64 | 154 | 110 | 224 | 173 |

The small-front refinement adds one unsigned success at 32 (114, 72 residual) but leaves the signed counts unchanged for these five test settings. All successful unsigned sets are contained in the corresponding signed sets. Exact divisibility of the predicted neighbor was sanity-checked separately for all 1,226 primes 5 < p ≤ 10,000. This finite test is not a proof of the general signed lemma. The full numeric output is reproducible from the previous adaptive sweep and frozen route, and its SHA and stable content-only digest are recorded.

Formal references for classical support: [Mathlib, Euler's criterion and legendreSym.eq_pow](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/Basic.lean), and [Mathlib, quadratic reciprocity for a prime that is 1 mod 4](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.lean). Our prior Lean core proves the unsigned Fibonacci gcd witness using the same Frobenius dichotomy but did not export the sign.
