import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section
namespace CubicConcreteLogEndpoint
open Finset
def partial14 (x : ℝ) : ℝ := ∑ j ∈ Finset.range 14, x^j/(j.factorial:ℝ)
def upper14 (x : ℝ) : ℝ :=
  partial14 x + x^14 * (((14:ℕ):ℝ) + 1) / (((14:ℕ).factorial:ℝ)*((14:ℕ):ℝ))

theorem positive_exp_nat_power (z : ℝ) (n : ℕ) :
    (Real.exp z)^n = Real.exp ((n:ℝ)*z) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,Real.exp_add]

theorem exp_split_upper14 (x : ℝ) (b : ℕ) (hb : 0<b) (hx : 0≤x) (hs : x≤(b:ℝ)) :
    Real.exp x ≤ (upper14 (x/(b:ℝ)))^b := by
  let z := x/(b:ℝ)
  have hbR : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
  have hz0 : 0≤z := div_nonneg hx hbR.le
  have hz1 : z≤1 := by
    apply (div_le_iff₀ hbR).mpr
    simpa using hs
  have hu : Real.exp z≤upper14 z := by
    simpa only [upper14,partial14] using Real.exp_bound' hz0 hz1 (show 0<14 by decide)
  have hz : (b:ℝ)*z=x := by dsimp [z]; field_simp [hbR.ne']
  calc
    _ = (Real.exp z)^b := by rw [positive_exp_nat_power,hz]
    _ ≤ (upper14 z)^b := by gcongr

theorem real_log_lt_of_exp_neg_lt (y L : ℝ) (hy : 0<y) (h : Real.exp (-L)<y⁻¹) :
    Real.log y<L := by
  have h' := (Real.log_lt_log_iff (Real.exp_pos _) (inv_pos.mpr hy)).mpr h
  rw [Real.log_exp,Real.log_inv] at h'
  linarith

theorem tangent_first_decimal_endpoint :
    Real.log (135/1000:ℝ)<(-2002480/1000000:ℝ) := by
  apply real_log_lt_of_exp_neg_lt _ _
  · norm_num
  · refine lt_of_le_of_lt (exp_split_upper14 _ 4 (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [upper14,partial14,Finset.sum_range_succ,Nat.factorial_succ]

theorem sample_q_log_lower750 : (6.62:ℝ)<Real.log 750 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  refine lt_of_le_of_lt (exp_split_upper14 _ 8 (by decide) (by norm_num) (by norm_num)) ?_
  norm_num [upper14,partial14,Finset.sum_range_succ,Nat.factorial_succ]


#print axioms exp_split_upper14
#print axioms real_log_lt_of_exp_neg_lt
#print axioms tangent_first_decimal_endpoint
#print axioms sample_q_log_lower750
end CubicConcreteLogEndpoint
