import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OeisA181078

open PowerSeries

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => ((n + k - 1).choose k : ℤ) ^ (n + k - 1))

theorem a_4 : a 4 = 29 := by sorry

end OeisA181078

open PowerSeries OeisA181078 Finset.Nat

theorem OMA.solution : OeisA181078.a 4 = 29 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3,4})] <;>
    (try rintro (_|_|_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, antidiagonal_succ] <;>
    simp [hannaLog]
  decide +kernel

#print axioms OMA.solution
