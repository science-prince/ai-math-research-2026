import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

/-!
# Is there a closed form for $\,_4 F_3(1,1,1,3; 3/2,5/2,5/2;1)$?

Source: https://math.stackexchange.com/questions/2577336/is-there-a-closed-form-for-4-f-31-1-1-3-3-2-5-2-5-21

A semi-algebraic generalization `S` of the Steiner surface has hypervolume
`V_S = (π^4 + 12 * Γ(3/4)^8) / (24 * Γ(3/4)^4)`, while its non-negative orthant
subset `S^+` has hypervolume
`V_{S^+} = (1 / 16) * V_S + (1 / 27) * ₄F₃(1, 1, 1, 3; 3/2, 5/2, 5/2; 1)`.
The question asks whether `₄F₃(1, 1, 1, 3; 3/2, 5/2, 5/2; 1)` has a closed form
in terms of known numerical constants.

Since the informal notion of closed form in terms of known numerical constants is
open-ended, `main` formalizes the standard reading motivated by `V_S` and the
companion `₄F₃` evaluation cited in the question: whether
`₄F₃(1, 1, 1, 3; 3/2, 5/2, 5/2; 1)` lies in the rational function field
`ℚ(π, Γ(3/4), log 2, G, ζ(3))`, i.e., equals `P / Q` for multivariate rational
polynomials `P, Q ∈ ℚ[X₀, X₁, X₂, X₃, X₄]` evaluated at
`(π, Γ(3/4), log 2, G, ζ(3))` with `Q ≠ 0`.
-/

namespace OMA.S_mse_2577336

/-- Rising factorial (Pochhammer symbol) `(a)_n = a (a + 1) ⋯ (a + n - 1)`. -/
def pochhammer (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => pochhammer a n * (a + (n : ℝ))

/-- The `n`-th term of the hypergeometric series `₄F₃(1, 1, 1, 3; 3/2, 5/2, 5/2; 1)`. -/
noncomputable def hypergeomTerm (n : ℕ) : ℝ :=
  (pochhammer 1 n ^ 3 * pochhammer 3 n) /
    (pochhammer (3 / 2) n * pochhammer (5 / 2) n ^ 2 * (Nat.factorial n : ℝ))

/-- The generalized hypergeometric value `₄F₃(1, 1, 1, 3; 3/2, 5/2, 5/2; 1)`. -/
noncomputable def hypergeom4F3 : ℝ :=
  ∑' n : ℕ, hypergeomTerm n

/-- `π`, defined via the Basel series `∑_{n ≥ 1} 1 / n² = π² / 6`. -/
noncomputable def piConst : ℝ :=
  Real.sqrt (6 * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 2))

/-- `Γ(3/4)`, defined via Gauss's limit formula `lim_{N → ∞} N! * N^(3/4) / (3/4)_{N+1}`. -/
noncomputable def gammaThreeFourths : ℝ :=
  Filter.limUnder Filter.atTop
    (fun N : ℕ =>
      ((Nat.factorial N : ℝ) * Real.sqrt (Real.sqrt ((N : ℝ) ^ 3))) /
        pochhammer (3 / 4) (N + 1))

/-- `log 2`, defined via the convergent series `∑_{n ≥ 1} 1 / (n * 2^n)`. -/
noncomputable def logTwo : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℝ)) * (2 : ℝ) ^ (n + 1))

/-- Catalan's constant `G = ∑_{n ≥ 0} (-1)^n / (2n + 1)²`. -/
noncomputable def catalanConst : ℝ :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n) / ((2 * (n : ℝ) + 1) ^ 2)

/-- Apéry's constant `ζ(3) = ∑_{n ≥ 1} 1 / n³`. -/
noncomputable def zetaThree : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 3)

/-- The tuple of reference constants `(π, Γ(3/4), log 2, G, ζ(3))`. -/
noncomputable def refConstants : Fin 5 → ℝ :=
  ![piConst, gammaThreeFourths, logTwo, catalanConst, zetaThree]

theorem main :
    ∃ P Q : MvPolynomial (Fin 5) ℚ,
      MvPolynomial.aeval refConstants Q ≠ 0 ∧
      hypergeom4F3 =
        MvPolynomial.aeval refConstants P /
          MvPolynomial.aeval refConstants Q := by
  sorry

end OMA.S_mse_2577336
