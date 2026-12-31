import CubicPlain840RootScales
import CubicVerifiedGammaFromRoots
import Mathlib.Tactic

/- Unrun concrete instantiation of the checked symbolic Gamma bridge.
   All root identities refer to the supplied actual root packet. -/
noncomputable section
namespace CubicPlain840Gamma

open CubicPlain840RootScales CubicPlain840LogBounds
open CubicConcreteMinorSandwich CubicConcreteLogAlgebra CubicOrderCore

theorem actual_m_threshold {q : Nat} (roots : Roots q) (p s J : ℤ) (m : Nat)
    (qp : (q:Int)<p) (hs : s=1∨s= -1) (hm : 14≤m) (even : m%2=0)
    (divides : p-s=(q:Int)*J) (he : p*p*p-p+(q:Int)=(q:Int)^m) :
    13300<m := by
  let u := roots.u
  let t := roots.t
  let a : ℝ := -u
  have qt : ((q:Int):ℝ)=t^3 := by simpa only [Int.cast_natCast] using roots.tCube.symm
  have ht : 750≤t := roots.tmin
  have u1 : 1<u := by linarith only [ht,roots.tl]
  have u0 : 0<u := by linarith only [u1]
  have t1 : 1<t := by linarith only [ht]
  have qR : (0:ℝ)<(q:ℝ) := by rw [←roots.tCube]; exact pow_pos (by linarith only [ht]) _
  have qI : (0:Int)<(q:Int) := by exact_mod_cast qR
  have pI : (0:Int)<p := qI.trans qp
  have p0 : (0:ℝ)<(p:ℝ) := by exact_mod_cast pI
  obtain ⟨U,V,unitEq, UV, normU, dU, dV⟩ :=
    integral_unit_packet p (q:Int) s J m qI.ne' he hs divides even
  have ai : a⁻¹= -(u⁻¹) := inv_neg
  have iv : u⁻¹<1 := by rw [inv_eq_one_div,div_lt_iff₀ u0]; simpa only [one_mul] using u1
  have iv0 : 0<u⁻¹ := inv_pos.mpr u0
  have hminus : 0≤1-(s:ℝ)*a⁻¹ := by
    rw [ai]
    rcases hs with e|e <;> rw [e] <;> norm_num <;> linarith only [iv,iv0]
  have hplus : 0≤1+(s:ℝ)*a⁻¹ := by
    rw [ai]
    rcases hs with e|e <;> rw [e] <;> norm_num <;> linarith only [iv,iv0]
  have hP : 0≤1-a*(p:ℝ)⁻¹ := by
    have h : a*(p:ℝ)⁻¹<0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr u0) (inv_pos.mpr p0)
    linarith only [h]
  let l := smallEll Real.log (s:ℝ) a
  let b := smallLambda Real.log (p:ℝ) a (Real.log ((p:ℝ)^3*((q:ℝ)^m)⁻¹))
  have anchor : roots.x=(a:ℂ) := roots.anchored
  have hl : ellAt s roots.x=(l:ℂ) := by rw [anchor]; exact ell_at_real s a hminus hplus
  have hb : lambdaAt p (q:Int) m roots.x=(b:ℂ) := by rw [anchor]; exact lambda_at_real p (q:Int) m a hP
  have hx : roots.x*roots.x*roots.x-roots.x+((q:Int):ℂ)=0 := by
    simpa only [Int.cast_natCast] using roots.rx
  have xr : a*a*a-a+((q:Int):ℝ)=0 := by
    change (-u)*(-u)*(-u)-(-u)+((q:Int):ℝ)=0
    push_cast
    nlinarith only [roots.uCubic]
  have values := embedding_value_at_the_same_unit p (q:Int) s m U roots.x pI qI hs he even hx unitEq
  have real_eval : Complex.ofReal (evalInt U a)=evalInt U roots.x := by
    rw [anchor]
    exact CubicScalarEmbedding.map_evalInt Complex.ofReal CubicConcreteRoots.realEmbedding U a
  have head : Real.exp ((m:ℝ)*l-b)=(evalInt U a)^3 := by
    apply Complex.ofReal_injective
    rw [←CubicConcreteTaylor.exp_on_real,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,←hl,←hb,Complex.ofReal_pow,real_eval]
    simpa only [CubicActualRootValues.alphaOne,evalInt_pow _ _ _ hx] using values.2.2
  have caps := exact_root_upper_logs roots p s m qp hs hm he roots.x (Or.inl rfl)
  have lnorm : |l|<(601/200:ℝ)/t := by
    change |l|<(601/200:ℝ)/roots.t
    rw [←Real.norm_eq_abs,←Complex.norm_real,←hl]
    exact caps.1
  have bnorm : |b|<5*t/t^m := by
    change |b|<5*roots.t/roots.t^m
    rw [←Real.norm_eq_abs,←Complex.norm_real,←hb]
    exact caps.2.1
  have bsmall : |b|<(1/1000:ℝ) := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,←hb]
    exact caps.2.2
  have lU : l<(601:ℝ)*(200:ℝ)⁻¹*t⁻¹ :=
    (le_abs_self l).trans_lt (by simpa only [div_eq_mul_inv] using lnorm)
  have lL : -l<(601:ℝ)*(200:ℝ)⁻¹*t⁻¹ :=
    (neg_le_abs l).trans_lt (by simpa only [div_eq_mul_inv] using lnorm)
  have bU : b≤(1000:ℝ)⁻¹ :=
    (le_abs_self b).trans ((show |b|<(1000:ℝ)⁻¹ by simpa only [one_div] using bsmall).le)
  have bL : -b≤(1000:ℝ)⁻¹ :=
    (neg_le_abs b).trans ((show |b|<(1000:ℝ)⁻¹ by simpa only [one_div] using bsmall).le)
  have bu : b≤5*t*(t^m)⁻¹ :=
    (le_abs_self b).trans ((show |b|<5*t*(t^m)⁻¹ by simpa only [div_eq_mul_inv] using bnorm).le)
  have bl : -b≤5*t*(t^m)⁻¹ :=
    (neg_le_abs b).trans ((show |b|<5*t*(t^m)⁻¹ by simpa only [div_eq_mul_inv] using bnorm).le)
  have v1 : Complex.ofReal (-u)+roots.y+roots.z=0 := by
    rw [←anchor]; exact roots.v1
  have v2 : Complex.ofReal (-u)*roots.y+Complex.ofReal (-u)*roots.z+roots.y*roots.z= -1 := by
    rw [←anchor]; exact roots.v2
  have v3 : Complex.ofReal (-u)*roots.y*roots.z= -((q:Int):ℂ) := by
    rw [←anchor]; simpa only [Int.cast_natCast] using roots.v3
  exact CubicGammaCeilingBridge.m_threshold_from_real_cubic_unit p (q:Int) s m U V u t b roots.y roots.z
    Complex.ofReal CubicConcreteRoots.realEmbedding (fun w : ℂ=>‖w‖) CubicConcreteRoots.complexMagnitude
    Real.log Real.exp CubicPlain840RealLog.realLogLaws CubicPlain840RealLog.realExpTermLaw
    v1 v2 v3 roots.pair xr hs normU UV dU dV unitEq p0 u1 hm even ht qt
    (by simpa only [div_eq_mul_inv] using CubicPlain840RealLog.gamma_exp_endpoint)
    head lU lL bU bL bu bl

#print axioms actual_m_threshold

end CubicPlain840Gamma
