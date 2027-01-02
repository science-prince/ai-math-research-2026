import ConcreteMinorSandwich
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/- Unrun concrete upper-log adapter, with the v3 exact ell/correction/lambda
   definitions. The input root-size and correction facts are explicit. -/
noncomputable section
namespace CubicPlain840LogBounds
open CubicConcreteMinorSandwich

theorem complex_log1p_inv {z : ℂ} (hz : ‖z‖<1) :
    ‖Complex.log (1+z)‖≤‖z‖*(1-‖z‖)⁻¹ := by
  let u : ℝ := ‖z‖
  have h : 0<1-u := sub_pos.mpr hz
  have id : u*(1-u)⁻¹=(u^2*(1-u)⁻¹/2+u)+u^2*(1-u)⁻¹/2 := by
    field_simp [h.ne'] <;> ring
  have h0 : 0≤u^2*(1-u)⁻¹/2 := by positivity
  have hl := Complex.norm_log_one_add_le hz
  change ‖Complex.log (1+z)‖≤u^2*(1-u)⁻¹/2+u at hl
  change ‖Complex.log (1+z)‖≤u*(1-u)⁻¹
  rw [id]
  linarith only [hl,h0]

theorem complex_log1p_at_scale {z : ℂ} {A : ℝ} (hz : ‖z‖≤A) (hA : A<1) :
    ‖Complex.log (1+z)‖≤A*(1-A)⁻¹ := by
  have zz := complex_log1p_inv (hz.trans_lt hA)
  refine zz.trans ?_
  have a : 0<1-A := by linarith
  have b : 0<1-‖z‖ := by linarith
  have h := (inv_le_inv₀ b a).mpr (by linarith : 1-A≤1-‖z‖)
  exact mul_le_mul hz h (inv_nonneg.mpr b.le) ((norm_nonneg z).trans hz)

theorem root_inverse_scale (t : ℝ) (w : ℂ) (ht : 750≤t) (hw : t-t⁻¹<‖w‖) :
    ‖w⁻¹‖<(1000002/1000000:ℝ)/t := by
  have tp : 0<t := by linarith only [ht]
  have t1 : 1<t := by linarith only [ht]
  have ten : t⁻¹<1 := by
    rw [inv_eq_one_div,div_lt_iff₀ tp]
    simpa only [one_mul] using t1
  have tw : 0<‖w‖ := by linarith only [hw,t1,ten]
  have t2 := mul_le_mul ht ht (by norm_num : (0:ℝ)≤750) tp.le
  have scale : t<(1000002/1000000:ℝ)*(t-t⁻¹) := by
    apply (mul_lt_mul_iff_of_pos_right tp).mp
    have tInv : t⁻¹*t=1 := inv_mul_cancel₀ tp.ne'
    calc
      _ < ((1000002/1000000:ℝ)*(t*t-1)) := by nlinarith only [t2]
      _ = _ := by
        rw [mul_assoc,sub_mul,tInv]
  have tw' := scale.trans (mul_lt_mul_of_pos_left hw (by norm_num))
  rw [norm_inv,inv_eq_one_div]
  apply (div_lt_div_iff₀ tw tp).mpr
  simpa only [one_mul] using tw'

theorem exact_small_ell_bound (s : ℤ) (t : ℝ) (w : ℂ)
    (sgn : s=1∨s= -1) (ht : 750≤t) (hinv : ‖w⁻¹‖<(1000002/1000000:ℝ)/t) :
    ‖ellAt s w‖<(601/200:ℝ)/t := by
  let A : ℝ := (1000002/1000000:ℝ)/t
  have tp : 0<t := by linarith only [ht]
  have A0 : 0≤A := by dsimp only [A]; positivity
  have A7 : A<1/749 := by
    apply (div_lt_iff₀ tp).mpr
    linarith only [ht]
  have A1 : A<1 := by linarith only [A7]
  have hS : ‖((s:ℤ):ℂ)‖=(1:ℝ) := by rcases sgn with h | h <;> rw [h] <;> norm_num
  have hi : ‖(s:ℂ)*w⁻¹‖≤A := by simpa only [norm_mul,hS,one_mul] using hinv.le
  have hneg : ‖Complex.log (1-(s:ℂ)*w⁻¹)‖≤A*(1-A)⁻¹ := by
    simpa only [sub_eq_add_neg] using complex_log1p_at_scale
      (show ‖-((s:ℂ)*w⁻¹)‖≤A by simpa using hi) A1
  have hpos : ‖Complex.log (1+(s:ℂ)*w⁻¹)‖≤A*(1-A)⁻¹ := complex_log1p_at_scale hi A1
  have iv : (1-A)⁻¹≤(749/748:ℝ) := by
    have h := (inv_le_inv₀ (show 0<1-A by linarith) (by norm_num : 0<(748/749:ℝ))).mpr
      (show (748/749:ℝ)≤1-A by linarith only [A7])
    norm_num at h
    exact h
  have e : A*(1-A)⁻¹≤A*(749/748:ℝ) := mul_le_mul_of_nonneg_left iv A0
  have h2 : ‖(2:ℂ)‖=(2:ℝ) := by norm_num
  unfold ellAt CubicConcreteLogAlgebra.smallEll
  calc
    _ ≤ ‖(2:ℂ)*Complex.log (1-(s:ℂ)*w⁻¹)‖ + ‖Complex.log (1+(s:ℂ)*w⁻¹)‖ := norm_sub_le _ _
    _ = 2*‖Complex.log (1-(s:ℂ)*w⁻¹)‖ + ‖Complex.log (1+(s:ℂ)*w⁻¹)‖ := by rw [norm_mul,h2]
    _ ≤ 3*(A*(749/748:ℝ)) := by linarith only [hneg,hpos,e]
    _ < (601/200:ℝ)/t := by
      have nm : (3:ℝ)*(1000002/1000000)*(749/748)<601/200 := by norm_num
      calc
        _ = ((3:ℝ)*(1000002/1000000)*(749/748))/t := by dsimp only [A]; ring
        _ < _ := div_lt_div_of_pos_right nm tp

theorem exact_small_lambda_bound (p q : ℤ) (m : Nat) (w : ℂ) (X : ℝ)
    (Xpos : 0<X) (hz : ‖w*(p:ℂ)⁻¹‖≤(1000001/1000000:ℝ)*X)
    (Xcap : (1000001/1000000:ℝ)*X≤1/100)
    (correction : ‖corrAt p q m‖≤X) :
    ‖lambdaAt p q m w‖<5*X := by
  let A : ℝ := (1000001/1000000:ℝ)*X
  have A0 : 0≤A := by dsimp only [A]; positivity
  have ac : A≤1/100 := Xcap
  have A1 : A<1 := by linarith only [ac]
  have hl : ‖Complex.log (1-w*(p:ℂ)⁻¹)‖≤A*(1-A)⁻¹ := by
    simpa only [sub_eq_add_neg] using complex_log1p_at_scale
      (show ‖-(w*(p:ℂ)⁻¹)‖≤A by simpa using hz) A1
  have iv : (1-A)⁻¹≤(100/99:ℝ) := by
    have h := (inv_le_inv₀ (show 0<1-A by linarith) (by norm_num : 0<(99/100:ℝ))).mpr
      (show (99/100:ℝ)≤1-A by linarith only [ac])
    norm_num at h
    exact h
  have bound : A*(1-A)⁻¹≤A*(100/99:ℝ) := mul_le_mul_of_nonneg_left iv A0
  have h3 : ‖(3:ℂ)‖=(3:ℝ) := by norm_num
  unfold lambdaAt CubicConcreteLogAlgebra.smallLambda
  calc
    _ ≤ ‖(3:ℂ)*Complex.log (1-w*(p:ℂ)⁻¹)‖+‖corrAt p q m‖ := norm_add_le _ _
    _ = 3*‖Complex.log (1-w*(p:ℂ)⁻¹)‖+‖corrAt p q m‖ := by rw [norm_mul,h3]
    _ ≤ 3*(A*(100/99:ℝ))+X := by linarith only [hl,bound,correction]
    _ < 5*X := by
      dsimp only [A]
      nlinarith only [Xpos]

theorem ell_at_real (s : ℤ) (a : ℝ)
    (hs₁ : 0≤1-(s:ℝ)*a⁻¹) (hs₂ : 0≤1+(s:ℝ)*a⁻¹) :
    ellAt s (a:ℂ)=Complex.ofReal (CubicConcreteLogAlgebra.smallEll Real.log (s:ℝ) a) := by
  unfold ellAt CubicConcreteLogAlgebra.smallEll
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_log hs₁,
    Complex.ofReal_log hs₂,Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_one,Complex.ofReal_add]

theorem lambda_at_real (p q : ℤ) (m : Nat) (a : ℝ) (hp : 0≤1-a*(p:ℝ)⁻¹) :
    lambdaAt p q m (a:ℂ)=Complex.ofReal
      (CubicConcreteLogAlgebra.smallLambda Real.log (p:ℝ) a
        (Real.log ((p:ℝ)^3*((q:ℝ)^m)⁻¹))) := by
  unfold lambdaAt corrAt CubicConcreteLogAlgebra.smallLambda
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_log hp,Complex.ofReal_sub,
    Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_one,Complex.ofReal_add]

#print axioms complex_log1p_inv
#print axioms complex_log1p_at_scale
#print axioms root_inverse_scale
#print axioms exact_small_ell_bound
#print axioms exact_small_lambda_bound
#print axioms ell_at_real
#print axioms lambda_at_real

end CubicPlain840LogBounds
