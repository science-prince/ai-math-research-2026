import CubicPlain840Geometry
import CubicPlain840RealLog
import CubicPlain840Poly
import Mathlib.Tactic

/- Unrun endpoint glue for the plain 840 terminal bounds. -/
noncomputable section
namespace CubicPlain840Growth
open CubicPlain840Geometry
open CubicDeterminantConstants (fac)
open Finset

theorem width_positive (m : Nat) (x : ℝ) (hm : 0<m) (G : Packet m x) :
    0<CubicPlain840Poly.halfWidth (R x) (S m) m := by
  unfold CubicPlain840Poly.halfWidth CubicPlain840Poly.width
  have e : 1<R x := G.largeR
  have h : 0<(R x-1)*m := Nat.mul_pos (by omega) hm
  have h' : 0<(R x-1)*m+(S m-1) := by omega
  exact div_pos (by exact_mod_cast h') (by norm_num)

theorem width_over_K_exp (m : Nat) (x : ℝ) (hm : 13300<m) (hx : x0<x) (G : Packet m x) :
    CubicPlain840Poly.halfWidth (R x) (S m) m/(K m x:ℝ)<Real.exp (3269/1000) := by
  have x0p : 0<x0 := by norm_num [x0]
  have xpos := x0p.trans hx
  have mp : (0:ℝ)<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have k0 : 0<K m x := by have e:=G.largeK; omega
  have kp : (0:ℝ)<(K m x:ℝ) := by exact_mod_cast k0
  have c0p : 0<c0 := by norm_num [c0]
  have R1 : 1≤R x := by have e:=G.largeR; omega
  have S1 : 1≤S m := by have e:=G.posS2; unfold S; omega
  have mr : (m:ℝ)*x≤c0*(K m x:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ c0p).mp G.lowerK
  have sp0 : 0≤sp := by norm_num [sp,s0]
  have rr0 : 0≤r0 := by norm_num [r0]
  have rs : ((R x:ℝ)-1)*(m:ℝ)≤r0*((m:ℝ)*x) := by
    calc
      _ ≤ (r0*x)*(m:ℝ) := mul_le_mul_of_nonneg_right G.predR.le mp.le
      _ = _ := by ring
  have ss : (S m:ℝ)-1≤(sp/x0)*((m:ℝ)*x) := by
    have d : (1:ℝ)≤x/x0 := (le_div_iff₀ x0p).mpr (by simpa using hx.le)
    calc
      _ ≤ (S m:ℝ) := sub_le_self _ (by norm_num)
      _ ≤ sp*(m:ℝ) := G.upperS.le
      _ ≤ (sp*(m:ℝ))*(x/x0) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left d (mul_nonneg sp0 mp.le)
      _ = _ := by ring
  have wa : (CubicPlain840Poly.width (R x) (S m) m:ℝ)≤(r0+sp/x0)*(c0*(K m x:ℝ)) := by
    unfold CubicPlain840Poly.width
    push_cast [Nat.cast_sub R1,Nat.cast_sub S1]
    calc
      _ ≤ r0*((m:ℝ)*x)+(sp/x0)*((m:ℝ)*x) := add_le_add rs ss
      _ = (r0+sp/x0)*((m:ℝ)*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mr (add_nonneg rr0 (div_nonneg sp0 x0p.le))
  have wa' : CubicPlain840Poly.halfWidth (R x) (S m) m/(K m x:ℝ)≤
      (c0/2)*(r0+sp/x0) := by
    apply (div_le_iff₀ kp).mpr
    unfold CubicPlain840Poly.halfWidth
    calc
      _ ≤ ((r0+sp/x0)*(c0*(K m x:ℝ)))/2 := div_le_div_of_nonneg_right wa (by norm_num)
      _ = _ := by ring
  refine wa'.trans_lt (lt_of_lt_of_le ?_
    (CubicConcreteTaylor.real_minor_exp_weight (3269/1000) (by norm_num) 20))
  norm_num [c0,r0,sp,s0,x0,Finset.sum_range_succ,Nat.factorial_succ]

private theorem factorial_pos (j : Nat) : 0<fac j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.mul_pos (by omega) ih

private theorem factorial_le_bound (N j : Nat) (h : j≤N) : fac j≤N^j := by
  induction j with
  | zero => simp [fac]
  | succ j ih =>
    rw [fac,Nat.pow_succ']
    exact Nat.mul_le_mul h (ih (by omega))

theorem log_factorial_small (K : Nat) (hK : 11100≤K) :
    Real.log (fac (K*6):ℝ)+1<((K:ℝ)*((6*K:Nat):ℝ)/2)*(21/10000:ℝ) := by
  have K0 : (11100:ℝ)≤(K:ℝ) := by exact_mod_cast hK
  have Kp : (0:ℝ)<(K:ℝ) := by linarith only [K0]
  have Npos : 0<6*(K:ℝ) := by positivity
  have F0 : (0:ℝ)<(fac (K*6):ℝ) := by exact_mod_cast factorial_pos (K*6)
  have fb : (fac (K*6):ℝ)≤((K*6:Nat):ℝ)^(K*6) := by
    exact_mod_cast factorial_le_bound (K*6) (K*6) le_rfl
  have lf := Real.log_le_log F0 fb
  rw [Real.log_pow] at lf
  push_cast at lf
  have lim : Real.log (6*(K:ℝ)) < (56/5:ℝ)*((K:ℝ)/11100) := by
    have q := Real.log_le_sub_one_of_pos (div_pos Npos (by norm_num : (0:ℝ)<66600))
    rw [Real.log_div Npos.ne' (by norm_num : (66600:ℝ)≠0)] at q
    linarith only [q,CubicPlain840RealLog.log_six_K0_upper,K0]
  have lm := mul_lt_mul_of_pos_left lim Npos
  have c : (1:ℝ)≤((K:ℝ)*((K:ℝ)*6))/(6*11100^2) := by
    have w := mul_le_mul K0 K0 (by norm_num : (0:ℝ)≤11100) Kp.le
    nlinarith only [w]
  push_cast
  rw [mul_comm (K:ℝ) 6] at lf
  nlinarith only [lf,lm,c,sq_nonneg (K:ℝ)]

#print axioms width_positive
#print axioms width_over_K_exp
#print axioms log_factorial_small

end CubicPlain840Growth
