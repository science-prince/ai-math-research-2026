import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OeisA181084

open PowerSeries

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => if k ≤ n then (n.choose k : ℤ) ^ (n + k + 1) else 0)

end OeisA181084

open PowerSeries OeisA181084 Finset.Nat

theorem OMA.solution : a 4 = 92 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3,4})] <;>
    (try rintro (_|_|_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, antidiagonal_succ] <;>
    simp [hannaLog]
  decide +kernel

#print axioms OMA.solution
