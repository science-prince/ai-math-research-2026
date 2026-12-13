import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OeisA181076

open PowerSeries

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => ((n + k - 1).choose k : ℤ) ^ n)

theorem a_3 : a 3 = 5 := by sorry

end OeisA181076

open PowerSeries OeisA181076 Finset Nat

theorem OMA.solution : OeisA181076.a 3 = 5 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset (s := Icc 1 3)] <;>
    (try rintro (_|_|_|_|d) <;> simp) <;>
    norm_num [pow_succ, coeff_mul, antidiagonal_succ, hannaLog, sum_Icc_succ_top]

#print axioms OMA.solution
