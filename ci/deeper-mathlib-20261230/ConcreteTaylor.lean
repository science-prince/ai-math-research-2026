import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/- Independent pinned Mathlib scalar experiment. An actual check here is not
a cubic theorem or a determinant convergence integration. -/
noncomputable section
namespace CubicConcreteTaylor
open Finset

theorem complex_taylor_at (z : ℂ) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ‖(∑ j ∈ Finset.range (n+1), z^j/(j.factorial:ℂ))-Complex.exp z‖<ε := by
  rw [Complex.exp]
  have h := CauSeq.equiv_lim (Complex.exp' z)
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun n hn=>?_⟩
  exact hN (n+1) (Nat.le_succ_of_le hn)

theorem complex_taylor_majorant {z : ℂ} {n : ℕ} (hz : ‖z‖ / n.succ ≤ 1/2) :
    ‖Complex.exp z - ∑ j ∈ Finset.range n,z^j/(j.factorial:ℂ)‖
      ≤ ‖z‖^n/(n.factorial:ℝ)*2 :=
  Complex.exp_bound' hz

theorem log_disc_bound_for_kernel {z : ℂ} (hz : ‖z‖<1) :
    ‖Complex.log (1+z)‖ ≤ ‖z‖/(1-‖z‖) := by
  have h := Complex.norm_log_one_add_le hz
  let r : ℝ := ‖z‖
  have hr : 0<1-r := sub_pos.mpr hz
  have h0 : 0≤r := norm_nonneg z
  have mid : r^2*(1-r)⁻¹/2+r≤r/(1-r) := by
    have e : r^2*(1-r)⁻¹/2+r=(r^2/2+r*(1-r))/(1-r) := by
      field_simp [hr.ne']; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r]) hr.le
  exact h.trans mid

theorem exp_on_real (x : ℝ) : Complex.exp (x:ℂ) = ↑(Real.exp x) :=
  (Complex.ofReal_exp x).symm

theorem log_on_positive_real {x : ℝ} (hx : 0<x) :
    Complex.log (x:ℂ) = ↑(Real.log x) :=
  (Complex.ofReal_log hx.le).symm

theorem complex_log_exponentiate {z : ℂ} (hz:z≠0) :
    Complex.exp (Complex.log z)=z := Complex.exp_log hz

theorem real_minor_exp_weight (x : ℝ) (hx : 0≤x) (n : ℕ) :
    (∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

#print axioms complex_taylor_at
#print axioms complex_taylor_majorant
#print axioms log_disc_bound_for_kernel
#print axioms exp_on_real
#print axioms log_on_positive_real
#print axioms complex_log_exponentiate
#print axioms real_minor_exp_weight

end CubicConcreteTaylor
