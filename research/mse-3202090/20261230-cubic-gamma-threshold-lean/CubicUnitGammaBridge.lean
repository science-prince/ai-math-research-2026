
namespace CubicUnitGammaBridge

open Lean.Grind Std CubicGamma750 CubicOrderCore CubicScalarEmbedding CubicFiniteMagnitude CubicMagnitudeLimit
  CubicDiscreteLogBounds CubicLogFactorial
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem eval_shift {A : Type} [Field A] (U : C) (s : Int) (x : A) :
    evalInt (sub U (scalar s)) x=evalInt U x-(s:A) := by
  simp only [evalInt,evalAt,sub,scalar,Ring.intCast_sub,Ring.intCast_zero]
  grind only

theorem eval_one {A : Type} [Field A] (x : A) : evalInt (scalar 1) x=1 := by
  simp only [evalInt,evalAt,scalar,Ring.intCast_one,Ring.intCast_zero,Semiring.zero_mul,Semiring.add_zero]

theorem mag_sign (mag : F→E) (hm : Magnitude mag) (s : Int) (hs : s=1∨s= -1) :
    mag (s:F)=1 := by
  rcases hs with eq|eq
  · rw [eq,Ring.intCast_one,hm.one]
  · rw [eq,Ring.intCast_neg,Ring.intCast_one,mag_neg mag hm,hm.one]

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem cubic_norm_with_pair (q : Int) (U : C) (xr : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E)
    (p1 : φ xr+y+z=0) (p2 : φ xr*y+φ xr*z+y*z= -1) (p3 : φ xr*y*z= -(q:F))
    (pair : evalInt U y*evalInt U z=φ (mag (evalInt U y)*mag (evalInt U y))) :
    (norm q U:E)=evalInt U xr*(mag (evalInt U y)*mag (evalInt U y)) := by
  apply hf.inj
  rw [hf.int,hf.mul,map_evalInt φ hf,←pair]
  have t := evalInt_norm q U (φ xr) y z p1 p2 p3
  rw [←Semiring.mul_assoc,t]

theorem actual_unit_norm_cap (q s : Int) (U : C) (r : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (sgn : s=1∨s= -1) (uN : norm q U=1) (dv : q∣norm q (sub U (scalar s)))
    (g1 : 1<evalInt U r) :
    (q:E)<8*evalInt U r := by
  let un := evalInt U r
  let im : F := evalInt U y
  let u : E := mag im
  let v : E := mag (im-(s:F))
  have unorm := cubic_norm_with_pair q U r y z φ hf mag p1 p2 p3 (pair U)
  rw [uN,Ring.intCast_one] at unorm
  have nsv := cubic_norm_with_pair q (sub U (scalar s)) r y z φ hf mag p1 p2 p3
    (pair (sub U (scalar s)))
  rw [eval_shift,eval_shift] at nsv
  have vUpper : v≤1+u := by
    have e := hm.sum_le im (-(s:F))
    rw [mag_neg mag hm,mag_sign mag hm s sgn] at e
    unfold v u
    have id : im-(s:F)=im+(-(s:F)) := by grind only
    rw [id,Semiring.add_comm 1]
    exact e
  have vLower : 1-u≤v := by
    have e := hm.sum_le (-(im-(s:F))) im
    have id : -(im-(s:F))+im=(s:F) := by grind only
    rw [id,mag_sign mag hm s sgn,mag_neg mag hm] at e
    change 1≤v+u at e
    grind only
  have sValue : (s:E)=1∨(s:E)= -1 := by
    rcases sgn with a|a
    · exact Or.inl (by rw [a,Ring.intCast_one])
    · exact Or.inr (by rw [a,Ring.intCast_neg,Ring.intCast_one])
  obtain ⟨lo,hi⟩ := integral_norm_sandwich q (norm q (sub U (scalar s))) un (s:E) u v
    g1 sValue (hm.nonnegative _) unorm.symm vLower vUpper nsv dv
  exact Preorder.lt_of_le_of_lt lo hi

theorem actual_unit_or_inverse_gamma (q s : Int) (U V : C) (r : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : r*r*r-r+(q:E)=0) (sgn : s=1∨s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣norm q (sub U (scalar s))) (dV : q∣norm q (sub V (scalar s)))
    (Up : 0<evalInt U r) (Unt : evalInt U r≠1) :
    ∃ G : E,1<G ∧ (q:E)<8*G ∧ (G=evalInt U r∨G=(evalInt U r)⁻¹) := by
  by_cases l : 1<evalInt U r
  · exact ⟨evalInt U r,l,actual_unit_norm_cap q s U r y z φ hf mag hm p1 p2 p3 pair sgn utu dU l,Or.inl rfl⟩
  · have n := norm_mul q U V
    rw [inv,utu,Int.one_mul] at n
    have nV : norm q V=1 := by
      rw [←n]
      simp only [norm,scalar]
      grind only
    have u1 : evalInt U r<1 := by grind only
    have en := evalInt_mul q U V r rEq
    rw [inv,eval_one] at en
    have b : evalInt V r=(evalInt U r)⁻¹ := by
      have e := Field.mul_inv_cancel (Preorder.ne_of_gt Up)
      grind only
    have v1 : 1<evalInt V r := by
      rw [b]
      have uv := (Field.IsOrdered.lt_mul_inv_iff_mul_lt 1 1 Up).mpr
        (by simpa only [Semiring.one_mul] using u1)
      simpa only [Semiring.one_mul] using uv
    exact ⟨evalInt V r,v1,actual_unit_norm_cap q s V r y z φ hf mag hm p1 p2 p3 pair sgn nV dV v1,Or.inr b⟩

theorem cubic_gamma_actual_m_bound (q s : Int) (m : Nat) (U V : C) (r t ell lam : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E) (hm : Magnitude mag)
    (realLog realExp : E→E) (hL : LogLaws realLog) (hE : ExpTermLaw realLog realExp)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : r*r*r-r+(q:E)=0) (sgn : s=1∨s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣norm q (sub U (scalar s))) (dV : q∣norm q (sub V (scalar s)))
    (Up : 0<evalInt U r) (Unt : evalInt U r≠1) (head : realExp ((m:E)*ell-lam)=(evalInt U r)^3)
    (t750 : (750:E)≤t) (eqt : (q:E)=t^3)
    (endGamma : realExp (889*(50:E)⁻¹)<(750:E)^3*(8:E)⁻¹)
    (ellUpper : ell<601*(200:E)⁻¹*t⁻¹) (ellLower : -ell<601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤(1000:E)⁻¹) (lamLower : -lam≤(1000:E)⁻¹) :
    13300<m := by
  obtain ⟨G,g1,cap,hG⟩ := actual_unit_or_inverse_gamma q s U V r y z φ hf mag hm p1 p2 p3
    pair rEq sgn utu inv dU dV Up Unt
  have logarithm : (m:E)*ell-lam=3*realLog (evalInt U r) := by
    simpa only [hE.log_exp,log_pow realLog hL _ Up 3,Semiring.natCast_eq_ofNat] using congrArg realLog head
  have form : 3*realLog G=(m:E)*ell-lam∨3*realLog G= -((m:E)*ell-lam) := by
    rcases hG with e|e
    · apply Or.inl
      rw [e]
      exact logarithm.symm
    · apply Or.inr
      rw [e,log_inverse realLog hL _ Up,logarithm]
      grind only
  exact m_from_integral_unit_size realLog realExp hL hE m t (q:E) G ell lam t750 eqt g1 cap
    endGamma ellUpper ellLower lamUpper lamLower form

#print axioms eval_shift
#print axioms eval_one
#print axioms mag_sign
#print axioms cubic_norm_with_pair
#print axioms actual_unit_norm_cap
#print axioms actual_unit_or_inverse_gamma
#print axioms cubic_gamma_actual_m_bound

end CubicUnitGammaBridge
