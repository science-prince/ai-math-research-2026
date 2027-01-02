import CubicPlain840RealLog
import Mathlib.Tactic

/- Unrun derivative-free scalar envelope for the uniform error term.
   The exact determinant's G₁ and |lambda| inputs are separate. -/
noncomputable section
namespace CubicPlain840ErrorScale
open Finset

private theorem log_20 : Real.log (20:ℝ)<3 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ,Nat.factorial_succ])
    (CubicConcreteTaylor.real_minor_exp_weight 3 (by norm_num) 16)

private theorem log_13300 : Real.log (13300:ℝ)<10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ,Nat.factorial_succ])
    (CubicConcreteTaylor.real_minor_exp_weight 10 (by norm_num) 22)

private theorem log_4 : Real.log (4:ℝ)<2 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ,Nat.factorial_succ])
    (CubicConcreteTaylor.real_minor_exp_weight 2 (by norm_num) 3)

theorem log_rescale (u y : ℝ) (u0 : 0<u) (y0 : 0<y) :
    Real.log y≤Real.log u+y/u-1 := by
  have z := Real.log_le_sub_one_of_pos (div_pos y0 u0)
  rw [Real.log_div y0.ne' u0.ne'] at z
  linarith only [z]

theorem log_m_majorized (m x : ℝ) (hm : (13300:ℝ)≤m) (hx : (331/50:ℝ)≤x) :
    Real.log m<(38/25:ℝ)*x*(m/13300) := by
  have m0 : 0<m := by linarith only [hm]
  have e := log_rescale 13300 m (by norm_num) m0
  have a : (1:ℝ)≤m/13300 := by linarith only [hm]
  have le : (10:ℝ)*(m/13300)≤(38/25:ℝ)*x*(m/13300) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hx]
  exact (show Real.log m<(10:ℝ)*(m/13300) by linarith only [e,a,log_13300]).trans_le le

theorem two_log_lt (x : ℝ) (hx : 4≤x) : 2*Real.log x<x := by
  have x0 : 0<x := by linarith only [hx]
  have e := log_rescale 4 x (by norm_num) x0
  linarith only [e,hx,log_4]

theorem scaled_log_error_negative (m x : ℝ) (hm : 13300≤m) (hx : 331/50≤x) :
    (3951/500:ℝ)+(1-(67/10:ℝ)*(m/13300))*x+Real.log (20*m*x^2)<0 := by
  have m0 : 0<m := by linarith only [hm]
  have x0 : 0<x := by linarith only [hx]
  have e : Real.log (20*m*x^2)=Real.log 20+Real.log m+2*Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) m0.ne',Real.log_pow]
    norm_num
  rw [e]
  have a := log_m_majorized m x hm hx
  have b := two_log_lt x (by linarith only [hx])
  have t : (1:ℝ)≤m/13300 := by linarith only [hm]
  have u := mul_le_mul_of_nonneg_right t x0.le
  nlinarith only [a,b,u,log_20,hx]

theorem uniform_error_term
    (m x N G1 : ℝ)
    (hm : 13300≤m) (hx : 331/50≤x)
    (N0 : 0≤N) (hN : N<6*(m*x/(3953/500:ℝ)+1))
    (G0 : 0≤G1) (hG : 5*G1<20*m*x^2) :
    Real.exp ((103/200:ℝ)*N*Real.log (129/10:ℝ))*
      (5*Real.exp (x-m*x))*G1<1 := by
  let A : ℝ := (103/200:ℝ)*6*Real.log (129/10:ℝ)
  let C : ℝ := 3953/500
  have C0 : 0<C := by norm_num [C]
  have m0 : 0<m := by linarith only [hm]
  have x0 : 0<x := by linarith only [hx]
  have mx0 : 0≤m*x := mul_nonneg m0.le x0.le
  have hApos : 0<A := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hAmax : A<(3951/500:ℝ) := by
    have h := (Real.log_lt_iff_lt_exp (by norm_num : 0<(129/10:ℝ))).mpr
      CubicPlain840RealLog.rho_exp_scale_upper
    dsimp only [A]
    linarith only [h]
  have hNfirst : N/6<m*x/C+1 := by
    change N<6*(m*x/C+1) at hN
    linarith only [hN]
  have E : (103/200:ℝ)*N*Real.log (129/10:ℝ) < (3951/500:ℝ)*(m*x/C+1) := calc
    _ = A*(N/6) := by dsimp only [A]; ring
    _ < A*(m*x/C+1) := mul_lt_mul_of_pos_left hNfirst hApos
    _ ≤ _ := mul_le_mul_of_nonneg_right hAmax.le (by positivity)
  have Slack : (67/10:ℝ)/13300<1-(3951/500:ℝ)/C := by norm_num [C]
  have hsl := mul_lt_mul_of_pos_right Slack (mul_pos m0 x0)
  have ex : (103/200:ℝ)*N*Real.log (129/10:ℝ)+(x-m*x) <
      (3951/500:ℝ)+(1-(67/10:ℝ)*(m/13300))*x := by
    calc
      _ < (3951/500:ℝ)*(m*x/C+1)+(x-m*x) := by linarith only [E]
      _ = (3951/500:ℝ)+x-(1-(3951/500:ℝ)/C)*(m*x) := by ring
      _ < (3951/500:ℝ)+x-((67/10:ℝ)/13300)*(m*x) := by linarith only [hsl]
      _ = _ := by ring
  have hneg := scaled_log_error_negative m x hm hx
  have zw : 0<20*m*x^2 := by positivity
  set a := (103/200:ℝ)*N*Real.log (129/10:ℝ)
  set b := x-m*x
  calc
    _ = Real.exp (a+b)*(5*G1) := by rw [Real.exp_add]; ring
    _ < Real.exp (a+b)*(20*m*x^2) := mul_lt_mul_of_pos_left hG (Real.exp_pos _)
    _ = Real.exp (a+b+Real.log (20*m*x^2)) := by rw [Real.exp_add (a+b) (Real.log (20*m*x^2)),Real.exp_log zw]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [ex,hneg])
    _ = 1 := Real.exp_zero

#print axioms log_rescale
#print axioms log_m_majorized
#print axioms two_log_lt
#print axioms scaled_log_error_negative
#print axioms uniform_error_term

end CubicPlain840ErrorScale
