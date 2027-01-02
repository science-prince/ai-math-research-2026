import ConcreteMinorSandwich
import ConcreteLogEndpoint
import CubicPlain840RealLog
import CubicPlain840LogBounds
import Mathlib.Tactic

/- Unrun glue from the actual v3 root packet to uniform per-root small-log
   bounds, using only the already verified symbolic root-window lemmas. -/
noncomputable section
namespace CubicPlain840RootScales

open CubicActualConjugates750 (CubicRoots)
open CubicConcreteMinorSandwich

abbrev Roots (q : Nat) := CubicRoots q Complex.ofReal (fun z : ℂ=>‖z‖)

theorem actual_root_parameter {q : Nat} (roots : Roots q) (large : 592704000≤q) :
    840≤roots.t ∧ (331/50:ℝ)<Real.log (q:ℝ)/3 ∧ Real.log (q:ℝ)=3*Real.log roots.t := by
  have qR : (840:ℝ)^3≤(q:ℝ) := by
    norm_num
    exact_mod_cast large
  have ge : 840≤roots.t := by
    by_contra! bad
    have t0 : 0≤roots.t := by linarith only [roots.tmin]
    have h := CubicRootAndPowerBounds.cube_increasing roots.t 840 t0 (by norm_num) bad
    rw [roots.tCube] at h
    linarith only [qR,h]
  have id : Real.log (q:ℝ)=3*Real.log roots.t := by
    rw [←roots.tCube,Real.log_pow]
    norm_num
  have base := CubicConcreteLogEndpoint.sample_q_log_lower750
  have tlog := (Real.log_le_log (by norm_num : 0<(750:ℝ)) roots.tmin)
  refine ⟨ge,?_,id⟩
  rw [id]
  linarith only [base,tlog]

theorem exact_root_upper_logs {q : Nat} (roots : Roots q)
    (p s : Int) (m : Nat) (qp : (q:Int)<p) (hs : s=1∨s= -1)
    (hm : 14≤m) (he : p*p*p-p+(q:Int)=(q:Int)^m)
    (w : ℂ) (hw : w=roots.x∨w=roots.y∨w=roots.z) :
    ‖ellAt s w‖<(601/200:ℝ)/roots.t ∧
    ‖lambdaAt p (q:Int) m w‖<5*roots.t/(roots.t^m) ∧
    ‖lambdaAt p (q:Int) m w‖<(1/1000:ℝ) := by
  let t := roots.t
  let u := roots.u
  have ht : (750:ℝ)≤t := roots.tmin
  have tpos : 0<t := by linarith only [ht]
  have t1 : 1<t := by linarith only [ht]
  have htu : t<u := roots.tl
  have upos : 0<u := tpos.trans htu
  have qube : t^3=(q:ℝ) := roots.tCube
  have q1 : (1:ℝ)<(q:ℝ) := by
    rw [←qube]
    exact one_lt_pow₀ t1 (by decide)
  have q0 : (0:ℝ)<(q:ℝ) := lt_trans zero_lt_one q1
  have pq : (q:ℝ)<(p:ℝ) := by exact_mod_cast qp
  have pp : (0:ℝ)<(p:ℝ) := q0.trans pq
  have eqC := congrArg (fun n : Int => (n:ℝ)) he
  push_cast at eqC
  have eqR : (p:ℝ)^3-p=(q:ℝ)^m-q := by nlinarith only [eqC]
  obtain ⟨pLo,pHi⟩ := CubicRootAndPowerBounds.cubic_p_window
    (p:ℝ) (q:ℝ) t m tpos q1 pq qube.symm eqR
  have ueq : u^3-u=t^3 := by nlinarith only [roots.uCubic,qube]
  have uLoHi := CubicRootAndPowerBounds.cubic_u_window t u tpos upos ueq
  have ub : u<(1000001/1000000:ℝ)*t := by
    have sq : (750:ℝ)*750≤t*t := mul_le_mul ht ht (by norm_num) tpos.le
    have du : (3*t)⁻¹<(1/1000000:ℝ)*t := by
      rw [inv_eq_one_div]
      apply (div_lt_iff₀ (by positivity : 0<3*t)).mpr
      nlinarith only [sq]
    linarith only [du,uLoHi.2]
  have hcase : ‖w‖=u∨‖w‖*‖w‖=u*u-1 := by
    rcases hw with rfl|rfl|rfl
    · exact Or.inl roots.mag_real_root
    · exact Or.inr roots.mag_upper2
    · exact Or.inr roots.mag_lower2
  have wm := CubicRootAndPowerBounds.root_modulus_window t u ‖w‖ t1 htu (norm_nonneg w) hcase
  have ell := CubicPlain840LogBounds.exact_small_ell_bound s t w hs ht
    (CubicPlain840LogBounds.root_inverse_scale t w ht wm.1)
  let X := t/(t^m)
  have tpow0 : 0<t^m := pow_pos tpos _
  have tpow1 : 1<t^m := one_lt_pow₀ t1 (by omega)
  have X0 : 0<X := div_pos tpos tpow0
  have tpower : t^14≤t^m := pow_le_pow_right₀ t1.le hm
  have xs : X≤1/(750:ℝ)^13 := calc
    _ ≤ t/t^14 := div_le_div_of_nonneg_left tpos.le (pow_pos tpos _) tpower
    _ = 1/(t^13) := by
      rw [show t^14=t^13*t by rw [pow_succ]]
      field_simp [tpos.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) ht _)
  have Xsmall : (1000001/1000000:ℝ)*X≤1/100 := by
    have e := mul_le_mul_of_nonneg_left xs (show (0:ℝ)≤1000001/1000000 by norm_num)
    exact e.trans (by norm_num)
  have wps : ‖w*(p:ℂ)⁻¹‖≤(1000001/1000000:ℝ)*X := by
    rw [norm_mul,norm_inv,Complex.norm_intCast,abs_of_pos pp,←div_eq_mul_inv]
    calc
      _ ≤ ‖w‖/t^m := div_le_div_of_nonneg_left (norm_nonneg _) tpow0 pLo.le
      _ ≤ u/t^m := div_le_div_of_nonneg_right wm.2 tpow0.le
      _ ≤ ((1000001/1000000:ℝ)*t)/t^m := div_le_div_of_nonneg_right ub.le tpow0.le
      _ = _ := by unfold X; ring
  have qpow : (q:ℝ)^m=(t^m)^3 := by
    rw [←qube,←pow_mul,←pow_mul,Nat.mul_comm 3 m]
  have corr_id := correction_norm_matches_root_scale p (q:Int) m t
    (by exact_mod_cast q0) qp (by simpa only [Int.cast_natCast] using qube.symm) he
  have tl : (2:ℝ)<t*t^m := by
    have ee := mul_lt_mul_of_pos_left tpow1 tpos
    rw [mul_one] at ee
    linarith only [ee,ht]
  have c := CubicRootAndPowerBounds.real_correction_bound Real.log
    CubicPlain840RealLog.realLogLaws (p:ℝ) (q:ℝ) t m t1 pLo pHi tpow1 tl q0 pq
    (by rw [←qpow]; exact eqR)
  have c0 : ‖corrAt p (q:Int) m‖≤X := by
    rw [corr_id]
    dsimp only [X]
    rw [div_eq_mul_inv]
    exact c.2.le
  have lam := CubicPlain840LogBounds.exact_small_lambda_bound p (q:Int) m w X X0 wps Xsmall c0
  have lam' : ‖lambdaAt p (q:Int) m w‖<5*t/t^m := by simpa only [X,mul_div_assoc] using lam
  have sm : 5*X<(1/1000:ℝ) := by
    have bb := mul_le_mul_of_nonneg_left xs (show (0:ℝ)≤5 by norm_num)
    exact bb.trans_lt (by norm_num)
  exact ⟨ell,lam',lam.trans sm⟩

#print axioms actual_root_parameter
#print axioms exact_root_upper_logs

end CubicPlain840RootScales
