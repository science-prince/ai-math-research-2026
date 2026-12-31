import CubicVerifiedRoots
import ConcreteTaylor
import ConcreteLogEndpoint
import Mathlib.Tactic

/- Unrun concrete scalar adapter for the plain 840 route.  These inputs
   do not check the real-geometry or determinant logarithm applications. -/
namespace CubicPlain840RealLog
open Finset

theorem realLogLaws : CubicDiscreteLogBounds.LogLaws Real.log where
  one := Real.log_one
  multiply := fun _ _ h₁ h₂ => Real.log_mul h₁.ne' h₂.ne'
  monotone := fun _ _ ha hb => Real.log_le_log ha hb
  sub_one_upper := fun _ h => Real.log_le_sub_one_of_pos h

private theorem fac_eq (n : Nat) : CubicLogFactorial.fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [CubicLogFactorial.fac,Nat.factorial_succ,ih,Nat.mul_comm]

theorem realExpTermLaw : CubicLogFactorial.ExpTermLaw Real.log Real.exp where
  exp_pos := Real.exp_pos
  log_exp := Real.log_exp
  term_le := fun x hx n => by
    rw [fac_eq,←div_eq_mul_inv]
    exact Real.pow_div_factorial_le_exp x hx n

theorem log_K0_upper : Real.log (11100:ℝ)<47/5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  refine lt_of_lt_of_le ?_ (CubicConcreteTaylor.real_minor_exp_weight (47/5) (by norm_num) 22)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem log_six_K0_upper : Real.log (66600:ℝ)<56/5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  refine lt_of_lt_of_le ?_ (CubicConcreteTaylor.real_minor_exp_weight (56/5) (by norm_num) 22)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem log_rho_lower : (2557/1000:ℝ)<Real.log (129/10) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  refine lt_of_le_of_lt (CubicConcreteLogEndpoint.exp_split_upper14 _ 4 (by decide) (by norm_num) (by norm_num)) ?_
  norm_num [CubicConcreteLogEndpoint.upper14,CubicConcreteLogEndpoint.partial14,
    Finset.sum_range_succ,Nat.factorial_succ]

theorem rho_exp_scale_upper : (129/10:ℝ)<Real.exp (1317/515) := by
  refine lt_of_lt_of_le ?_ (CubicConcreteTaylor.real_minor_exp_weight (1317/515) (by norm_num) 20)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem gamma_exp_endpoint : Real.exp (889/50)<(750:ℝ)^3*(8:ℝ)⁻¹ := by
  refine lt_of_le_of_lt (CubicConcreteLogEndpoint.exp_split_upper14 _ 32 (by decide) (by norm_num) (by norm_num)) ?_
  norm_num [CubicConcreteLogEndpoint.upper14,CubicConcreteLogEndpoint.partial14,
    Finset.sum_range_succ,Nat.factorial_succ]

theorem actual_factorial_correction (K : Nat) (hK : 11100≤K) :
    Real.log (K:ℝ)-(1501/1000:ℝ) <
      (2*CubicLogFactorial.nsum (fun j=>Real.log (j.factorial:ℝ)) K)*
        (((K:ℝ)*((K-1:Nat):ℝ))⁻¹) := by
  have hn : K-1+1=K := by omega
  have H := CubicLogFactorial.factorial_correction_750 Real.log Real.exp
    realLogLaws realExpTermLaw (K-1) (by omega)
    (by simpa only [div_eq_mul_inv] using log_K0_upper)
  rw [hn] at H
  simpa only [fac_eq,div_eq_mul_inv] using H

noncomputable def smallRadius : ℝ := Real.exp (Real.log (129/10:ℝ)/160000)

theorem smallRadius_greater_one : 1<smallRadius := by
  unfold smallRadius
  apply Real.one_lt_exp_iff.mpr
  apply div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem log_smallRadius : Real.log smallRadius=Real.log (129/10:ℝ)/160000 :=
  Real.log_exp _

theorem smallRadius_first : smallRadius^160000=(129/10:ℝ) := by
  unfold smallRadius
  rw [←Real.exp_nat_mul]
  have h : (160000:ℝ)*(Real.log (129/10:ℝ)/160000)=Real.log (129/10:ℝ) := by ring
  push_cast
  rw [h,Real.exp_log (by norm_num)]

theorem smallRadius_second (N : Nat) :
    smallRadius^(82400*N)=Real.exp ((103/200:ℝ)*(N:ℝ)*Real.log (129/10:ℝ)) := by
  unfold smallRadius
  rw [←Real.exp_nat_mul]
  push_cast
  congr 1
  ring

#print axioms realLogLaws
#print axioms realExpTermLaw
#print axioms log_K0_upper
#print axioms log_rho_lower
#print axioms rho_exp_scale_upper
#print axioms gamma_exp_endpoint
#print axioms actual_factorial_correction
#print axioms smallRadius_first
#print axioms smallRadius_second

end CubicPlain840RealLog
