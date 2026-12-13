import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OeisA181082

open PowerSeries

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => if k ≤ n then (n.choose k : ℤ) ^ (n + k) else 0)

end OeisA181082

open OeisA181082 PowerSeries Finset
theorem OMA.solution : OeisA181082.a 3 = 6 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3})] <;>
    (try rintro (_|_|_|_|_)) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog, sum_Icc_succ_top]
  norm_num

#print axioms OMA.solution
