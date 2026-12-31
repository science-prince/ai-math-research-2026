import Cubic645RealScalars
import Cubic645TailScalingAlgebra
import Mathlib.Tactic

/- V2 UNRUN Mathlib bridge; ordered-field scale/slack and abstract exp cap are checked. -/
noncomputable section
namespace Cubic645ErrorScale
open Cubic645RealScalars

theorem log_rescale (u y : ℝ) (u0 : 0<u) (y0 : 0<y) :
    Real.log y≤ Real.log u+y/u-1 := by
  have z := Real.log_le_sub_one_of_pos (div_pos y0 u0)
  rw [Real.log_div y0.ne' u0.ne'] at z
  linarith only [z]

theorem log_m_majorized (m x : ℝ) (hm : (12045:ℝ)≤ m) (hx : (6469/1000:ℝ)≤ x) :
    Real.log m<(77/50:ℝ)*x*(m/12045) := by
  have m0 : 0<m := by linarith only [hm]
  have e := log_rescale 12045 m (by norm_num) m0
  have a : (1:ℝ)≤ m/12045 := (le_div_iff₀ (by norm_num : (0:ℝ)<12045)).mpr (by simpa using hm)
  have b : Real.log m<(498113/50000:ℝ)+(m/12045)-1 := by
    linarith only [e,log_12045_upper]
  exact Cubic645TailScalingAlgebra.anchor_linear (F:=ℝ) (Real.log m) (498113/50000)
    ((77/50:ℝ)*x) (m/12045) (by norm_num) (by linarith only [hx]) a b

theorem two_log_lt (x : ℝ) (hx : (6469/1000:ℝ)≤ x) : 2*Real.log x<x := by
  have x0 : 0<x := by linarith only [hx]
  have e := log_rescale (6469/1000:ℝ) x (by norm_num) x0
  have H : (1:ℝ)≤ x/(6469/1000:ℝ) :=
    (le_div_iff₀ (by norm_num : (0:ℝ)<6469/1000)).mpr (by simpa using hx)
  have E : x=(6469/1000:ℝ)*(x/(6469/1000:ℝ)) := by ring
  have B : Real.log x < x/(6469/1000:ℝ)+1 := by linarith only [e,log_x0_upper]
  exact Cubic645TailScalingAlgebra.two_from_anchor (F:=ℝ)
    (Real.log x) (6469/1000) (x/(6469/1000:ℝ)) x (by norm_num) H E B

theorem scaled_log_error_negative (m x : ℝ) (hm : 12045≤ m) (hx : 6469/1000≤ x) :
    (3951/500:ℝ)+(1-(67/10:ℝ)*(m/12045))*x+Real.log (20*m*x^2)<0 := by
  have m0 : 0<m := by linarith only [hm]
  have x0 : 0<x := by linarith only [hx]
  have e : Real.log (20*m*x^2)=Real.log 20+Real.log m+2*Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) m0.ne',Real.log_pow]
    norm_num
  rw [e]
  have a := log_m_majorized m x hm hx
  have b := two_log_lt x hx
  have t : (1:ℝ)≤ m/12045 := by linarith only [hm]
  have A : (50:ℝ)*Real.log m < 77*x*(m/12045) := calc
    _ < 50*((77/50:ℝ)*x*(m/12045)) := mul_lt_mul_of_pos_left a (by norm_num)
    _ = _ := by ring
  have H := Cubic645TailScalingAlgebra.scaled_log_sum_negative (F:=ℝ) x (m/12045)
    (Real.log m) (2*Real.log x) (Real.log 20) x0.le
    (by linarith only [hx]) t A b log_twenty_upper
  apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right (by norm_num : (0:ℝ)<500)).mp
  rw [zero_mul]
  convert H using 1 <;> ring

theorem uniform_error_term
    (m x N G1 : ℝ)
    (hm : 12045≤ m) (hx : 6469/1000≤ x)
    (N0 : 0≤ N) (hN : N<6*(m*x/(7909/1000:ℝ)+1))
    (G0 : 0≤ G1) (hG : 5*G1<20*m*x^2) :
    Real.exp ((103/200:ℝ)*N*Real.log (129/10:ℝ))*
      (5*Real.exp (x-m*x))*G1<1 := by
  let A : ℝ := (103/200:ℝ)*6*Real.log (129/10:ℝ)
  let C : ℝ := 7909/1000
  have C0 : 0<C := by norm_num [C]
  have m0 : 0<m := by linarith only [hm]
  have x0 : 0<x := by linarith only [hx]
  have mx0 : 0≤ m*x := mul_nonneg m0.le x0.le
  have hApos : 0<A := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hAmax : A<(3951/500:ℝ) := by
    dsimp only [A]
    linarith only [log_rho_upper]
  have hNfirst : N/6<m*x/C+1 := by
    change N<6*(m*x/C+1) at hN
    linarith only [hN]
  have E : (103/200:ℝ)*N*Real.log (129/10:ℝ) < (3951/500:ℝ)*(m*x/C+1) := calc
    _ = A*(N/6) := by dsimp only [A]; ring
    _ < A*(m*x/C+1) := mul_lt_mul_of_pos_left hNfirst hApos
    _ ≤ _ := mul_le_mul_of_nonneg_right hAmax.le (by positivity)
  have Slack : (67/10:ℝ)/12045<1-(3951/500:ℝ)/C := by norm_num [C]
  have hsl := mul_lt_mul_of_pos_right Slack (mul_pos m0 x0)
  have ex : (103/200:ℝ)*N*Real.log (129/10:ℝ)+(x-m*x) <
      (3951/500:ℝ)+(1-(67/10:ℝ)*(m/12045))*x := by
    calc
      _ < (3951/500:ℝ)*(m*x/C+1)+(x-m*x) := by linarith only [E]
      _ = (3951/500:ℝ)+x-(1-(3951/500:ℝ)/C)*(m*x) := by ring
      _ < (3951/500:ℝ)+x-((67/10:ℝ)/12045)*(m*x) := by linarith only [hsl]
      _ = _ := by ring
  have hneg := scaled_log_error_negative m x hm hx
  have zw : 0<20*m*x^2 := by positivity
  exact Cubic645TailScalingAlgebra.tail_exp_cap (F:=ℝ) Real.exp Real.log
    Real.exp_zero Real.exp_add Real.exp_pos (fun H => Real.exp_lt_exp.mpr H)
    (fun _ H => Real.exp_log H) ((103/200:ℝ)*N*Real.log (129/10:ℝ))
    (x-m*x) G1 (20*m*x^2) 5 zw hG (by linarith only [ex,hneg])

#print axioms log_m_majorized
#print axioms two_log_lt
#print axioms scaled_log_error_negative
#print axioms uniform_error_term

end Cubic645ErrorScale
