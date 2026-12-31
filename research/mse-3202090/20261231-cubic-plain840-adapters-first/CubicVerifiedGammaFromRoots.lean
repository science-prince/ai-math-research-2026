import CubicVerifiedRoots

/- Unrun bridge candidate: four literal original verified-root blocks.
   They were checked in the original root module, not yet against v4. -/

namespace CubicGamma750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicRootAndPowerBounds
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The size input from the split cubic unit norm. The scalar \`u\` is
    the common modulus of the two nonreal unit values, while \`v\` is
    their common modulus after subtracting the sign. -/
theorem integral_norm_sandwich (q N : Int) (gamma s u v : E)
    (g1 : 1<gamma) (sgn : s=1∨s= -1) (u0 : 0≤u) (un : gamma*(u*u)=1)
    (vlow : 1-u≤v) (vhigh : v≤1+u)
    (rootNorm : (N:E)=(gamma-s)*(v*v)) (divides : q∣N) :
    (q:E)≤(N:E) ∧ (N:E)<8*gamma := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have g0 := Preorder.lt_trans one g1
  have u1 : u<1 := by
    by_cases h : u<1
    · exact h
    · have ul : 1≤u := by grind only
      have a := OrderedRing.mul_le_mul_of_nonneg_right ul u0
      rw [Semiring.one_mul] at a
      have b := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ ul a) (Preorder.le_of_lt g0)
      rw [un,Semiring.mul_one] at b
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le g1 b))
  have v0 : 0<v := by grind only
  have v2 : v<2 := by grind only
  have n0 : 0<gamma-s := by rcases sgn with a|a <;> rw [a] <;> grind only
  have n2 : gamma-s<2*gamma := by rcases sgn with a|a <;> rw [a] <;> grind only
  have vp := OrderedRing.mul_pos v0 v0
  have dv := OrderedRing.mul_lt_mul_of_pos_left v2 v0
  have d2 := OrderedRing.mul_lt_mul_of_pos_right v2 (show (0:E)<2 by grind only)
  have v4 : v*v<4 := by grind only
  have z0 : (0:E)<(N:E) := by rw [rootNorm]; exact OrderedRing.mul_pos n0 vp
  have N0 : (0:Int)<N := OrderedRing.lt_of_intCast_lt_intCast (R:=E) 0 N
    (by simpa only [Ring.intCast_zero] using z0)
  have d := Int.le_of_dvd N0 divides
  have dlo : (q:E)≤(N:E) := by
    have nn : 0≤N-q := by omega
    have toN := Int.toNat_of_nonneg nn
    have pos : (0:E)≤((N-q).toNat:E) := OrderedRing.natCast_nonneg
    rw [←Ring.intCast_natCast,toN,Ring.intCast_sub] at pos
    grind only
  refine ⟨dlo,?_⟩
  rw [rootNorm]
  have a := OrderedRing.mul_lt_mul_of_pos_right n2 vp
  have b := OrderedRing.mul_lt_mul_of_pos_left v4 (OrderedRing.mul_pos (show (0:E)<2 by grind only) g0)
  grind only

theorem real_log_branches_nonzero (log : E→E) (h : LogLaws log) (t u : E)
    (t0 : 0<t) (u1 : 1<u) (u2 : u+1<2*t) :
    t⁻¹ < 2*log (1+u⁻¹)-log (1-u⁻¹) ∧
      t⁻¹ < -(2*log (1-u⁻¹)-log (1+u⁻¹)) := by
  let r := u⁻¹
  have one := OrderedRing.zero_lt_one (R:=E)
  have u0 := Preorder.lt_trans one u1
  have r0 : 0<r := Field.IsOrdered.inv_pos_iff.mpr u0
  have r1 : r<1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right u0).mp
    rw [Field.inv_mul_cancel (Preorder.ne_of_gt u0),Semiring.one_mul]
    exact u1
  have i : r*u=1 := Field.inv_mul_cancel (Preorder.ne_of_gt u0)
  have ir := Field.inv_mul_cancel (Preorder.ne_of_gt t0)
  have a := log_positive_perturbation_lower log h r (Preorder.le_of_lt r0)
  have b := h.sub_one_upper (1-r) (by grind only)
  have bp : log (1-r)≤ -r := by grind only
  have p : 0<1+r := by grind only
  have ap : 0<log (1+r) := Preorder.lt_of_lt_of_le
    (OrderedRing.mul_pos r0 (Field.IsOrdered.inv_pos_iff.mpr p)) a
  have t2 : t⁻¹<2*r*(1+r)⁻¹ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos p
      (OrderedRing.mul_pos t0 u0))).mp
    have j := Field.inv_mul_cancel (Preorder.ne_of_gt p)
    have lhs : t⁻¹*((1+r)*(t*u))=u+1 := by
      calc
        _ = (t⁻¹*t)*(u+r*u) := by grind only
        _ = _ := by rw [ir,i,Semiring.one_mul]
    have rhs : 2*r*(1+r)⁻¹*((1+r)*(t*u))=2*t := by
      calc
        _ = (2*t)*(r*u)*((1+r)⁻¹*(1+r)) := by grind only
        _ = _ := by rw [i,j,Semiring.mul_one,Semiring.mul_one]
    rwa [lhs,rhs]
  have t3 : t⁻¹<2*r := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (OrderedRing.mul_pos t0 u0)).mp
    have lx : t⁻¹*(t*u)=u := by rw [←Semiring.mul_assoc,ir,Semiring.one_mul]
    have rx : 2*r*(t*u)=2*t := by
      calc
        _ = (2*t)*(r*u) := by grind only
        _ = _ := by rw [i,Semiring.mul_one]
    rw [lx,rx]
    grind only
  change t⁻¹ < 2*log (1+r)-log (1-r) ∧ t⁻¹ < -(2*log (1-r)-log (1+r))
  constructor <;> grind only

theorem m_from_integral_unit_size (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (m : Nat) (t q gamma ell lam : E) (t750 : (750:E)≤t) (eqt : q=t^3)
    (g1 : 1<gamma) (normCap : q<8*gamma)
    (endGamma : exp (889*(50:E)⁻¹)<(750:E)^3*(8:E)⁻¹)
    (ellUpper : ell<601*(200:E)⁻¹*t⁻¹) (ellLower : -ell<601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤(1000:E)⁻¹) (lamLower : -lam≤(1000:E)⁻¹)
    (eq : 3*log gamma=(m:E)*ell-lam∨3*log gamma=-((m:E)*ell-lam)) :
    13300<m := by
  let c : E := 889*(50:E)⁻¹
  let d : E := 601*(200:E)⁻¹
  have one := OrderedRing.zero_lt_one (R:=E)
  have eight : (0:E)<8 := by grind only
  have p750 : (0:E)<750 := by grind only
  have t0 := Preorder.lt_of_lt_of_le p750 t750
  have gamma0 := Preorder.lt_trans one g1
  have f50 : (0:E)<50 := by grind only
  have f200 : (0:E)<200 := by grind only
  have f1000 : (0:E)<1000 := by grind only
  have i50 := Field.mul_inv_cancel (Preorder.ne_of_gt f50)
  have i200 := Field.mul_inv_cancel (Preorder.ne_of_gt f200)
  have i1000 := Field.mul_inv_cancel (Preorder.ne_of_gt f1000)
  have tcube : (750:E)^3≤t^3 := by
    rcases PartialOrder.le_iff_lt_or_eq.mp t750 with l|r
    · exact Preorder.le_of_lt (cube_increasing 750 t (Preorder.le_of_lt p750) t0 l)
    · rw [r]
      exact IsPreorder.le_refl _
  have mc := OrderedRing.mul_le_mul_of_nonneg_right tcube
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr eight))
  have nq : q*(8:E)⁻¹<gamma := (Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ eight).mpr
    (by simpa only [CommSemiring.mul_comm gamma 8] using normCap)
  have expG : exp c≤gamma :=
    Preorder.le_of_lt (Preorder.lt_trans (Preorder.lt_of_lt_of_le endGamma mc)
      (by simpa only [eqt] using nq))
  have lc := h.monotone _ _ (he.exp_pos c) expG
  rw [he.log_exp] at lc
  have em : 3*log gamma≤(m:E)*(d*t⁻¹)+(1000:E)⁻¹ := by
    have mn : 0≤(m:E) := OrderedRing.natCast_nonneg
    have hi := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt ellUpper) mn
    have lo := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt ellLower) mn
    rcases eq with p|p <;> rw [p] <;> grind only
  have start : 3*c-(1000:E)⁻¹≤(m:E)*d*t⁻¹ := by grind only
  have coeff : 0<3*c-(1000:E)⁻¹ := by unfold c; grind only
  have v := OrderedRing.mul_le_mul_of_nonneg_right start (Preorder.le_of_lt t0)
  have it := Field.inv_mul_cancel (Preorder.ne_of_gt t0)
  rw [Semiring.mul_assoc, it, Semiring.mul_one] at v
  have w := OrderedRing.mul_le_mul_of_nonneg_left t750 (Preorder.le_of_lt coeff)
  have exactMargin : (13300:E)*d<(3*c-(1000:E)⁻¹)*750 := by
    unfold c d
    grind only
  have fin := Preorder.lt_of_lt_of_le exactMargin (IsPreorder.le_trans _ _ _ w v)
  have d0 : 0<d := OrderedRing.mul_pos (by grind only) (Field.IsOrdered.inv_pos_iff.mpr f200)
  have th := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right d0).mp fin
  exact OrderedRing.lt_of_natCast_lt_natCast (R:=E) 13300 m
    (by simpa only [Semiring.natCast_eq_ofNat 13300] using th)

#print axioms integral_norm_sandwich
#print axioms real_log_branches_nonzero
#print axioms m_from_integral_unit_size
end CubicGamma750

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

namespace CubicRealUnit750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicGamma750 CubicOrderCore CubicConcreteLogAlgebra
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem signed_real_smallEll (log : E→E) (h : LogLaws log) (t u : E) (s : Int)
    (hs : s=1∨s= -1) (t0 : 0<t) (u1 : 1<u) (u2 : u+1<2*t) :
    t⁻¹<smallEll log (s:E) (-u) ∨ t⁻¹< -(smallEll log (s:E) (-u)) := by
  obtain ⟨a,b⟩ := real_log_branches_nonzero log h t u t0 u1 u2
  have eqp : (1:E)-1*(-u)⁻¹=1+u⁻¹ := by rw [Field.inv_neg,Semiring.one_mul]; grind only
  have eqm : (1:E)+1*(-u)⁻¹=1-u⁻¹ := by rw [Field.inv_neg,Semiring.one_mul]; grind only
  rcases hs with p|n
  · apply Or.inl
    unfold smallEll
    rwa [p,Ring.intCast_one,eqp,eqm]
  · apply Or.inr
    have sp : (-1:E)*(-u)⁻¹=u⁻¹ := by rw [Field.inv_neg]; grind only
    unfold smallEll
    rwa [n,Ring.intCast_neg,Ring.intCast_one,sp]

theorem two_power_lower (t : E) (t1 : 1<t) (m : Nat) (m2 : 2≤m) : t*t≤t^m := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have t0 := Preorder.lt_trans one t1
  have grow (n : Nat) : 1≤t^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; exact IsPreorder.le_refl _
    | succ n ih =>
      rw [Semiring.pow_succ]
      have p := OrderedRing.mul_le_mul_of_nonneg_right ih (Preorder.le_of_lt t0)
      rw [Semiring.one_mul] at p
      exact Preorder.lt_of_lt_of_le t1 p |> Preorder.le_of_lt
  have a := OrderedRing.mul_le_mul_of_nonneg_left (grow (m-2)) (OrderedRing.mul_nonneg
    (Preorder.le_of_lt t0) (Preorder.le_of_lt t0))
  rw [Semiring.mul_one] at a
  have i : t*t=t^2 := by simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  rw [i,←Semiring.pow_add,show 2+(m-2)=m by omega] at a
  rwa [←i] at a

theorem real_unit_nontrivial (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (m : Nat) (mh : 14≤m) (t ell lam value : E) (t1 : 1<t)
    (el : t⁻¹<ell∨t⁻¹< -ell) (l1 : lam≤5*t*(t^m)⁻¹) (l2 : -lam≤5*t*(t^m)⁻¹)
    (hU : exp ((m:E)*ell-lam)=value^3) : value≠1 := by
  intro e
  rw [e,Semiring.one_pow] at hU
  have z := congrArg log hU
  rw [he.log_exp,h.one] at z
  have one := OrderedRing.zero_lt_one (R:=E)
  have five : (0:E)<5 := by grind only
  have t0 := Preorder.lt_trans one t1
  have p0 := pow_pos_explicit t t0 m
  have d := two_power_lower t t1 m (by omega)
  have pBound : 5*t*(t^m)⁻¹≤5*t⁻¹ := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p0).mp
    have i := Field.inv_mul_cancel (Preorder.ne_of_gt p0)
    have j := Field.inv_mul_cancel (Preorder.ne_of_gt t0)
    have p : ((5:E)*t⁻¹)*(t*t)≤(5*t⁻¹)*t^m :=
      OrderedRing.mul_le_mul_of_nonneg_left d (Preorder.le_of_lt
        (OrderedRing.mul_pos five (Field.IsOrdered.inv_pos_iff.mpr t0)))
    have f : ((5:E)*t⁻¹)*(t*t)=5*t := by
      calc
        _ = 5*t*(t⁻¹*t) := by grind only
        _ = _ := by rw [j,Semiring.mul_one]
    rw [f] at p
    rw [Semiring.mul_assoc,i,Semiring.mul_one]
    exact p
  have m5 : (5:E)<(m:E) := by
    simpa only [Semiring.natCast_eq_ofNat] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) 5 m (by omega)
  have m0 := Preorder.lt_trans five m5
  have tiny := Preorder.lt_of_le_of_lt pBound
    (OrderedRing.mul_lt_mul_of_pos_right m5 (Field.IsOrdered.inv_pos_iff.mpr t0))
  rcases el with p|p
  · have t := OrderedRing.mul_lt_mul_of_pos_left p m0
    grind only
  · have t := OrderedRing.mul_lt_mul_of_pos_left p m0
    grind only

theorem even_power_pos (x : E) (xn : x≠0) (m : Nat) (even : m%2=0) : 0<x^m := by
  have pn (k : Nat) : x^k≠0 := by
    induction k with
    | zero => rw [Semiring.pow_zero]; exact Ne.symm Field.zero_ne_one
    | succ k ih =>
      rw [Semiring.pow_succ]
      intro e
      exact (Field.of_mul_eq_zero e).elim ih xn
  have split : m=m/2+m/2 := by omega
  have p : x^m=x^(m/2)*x^(m/2) := by rw [←Semiring.pow_add,←split]
  rw [p]
  rcases LinearOrder.trichotomy 0 (x^(m/2)) with a|b|c
  · exact OrderedRing.mul_pos a a
  · exact False.elim (pn _ b.symm)
  · exact OrderedRing.mul_pos_of_neg_of_neg c c

theorem actual_real_unit_positive (p q s : Int) (m : Nat) (U : C) (u : E)
    (u1 : 1<u) (p0 : 0<(p:E)) (s1 : s=1∨s= -1) (even : m%2=0)
    (eq0 : (-u)*(-u)*(-u)-(-u)+(q:E)=0)
    (unit : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    0<evalInt U (-u) := by
  have h := congrArg (fun A=>evalInt A (-u)) unit
  rw [evalInt_mul q _ _ _ eq0,evalInt_pow q _ _ eq0] at h
  have i1 : evalInt ⟨p,-1,0⟩ (-u)=(p:E)+u := by
    simp only [evalInt,evalAt,Ring.intCast_neg,Ring.intCast_one,Ring.intCast_zero]
    grind only
  have i2 : evalInt ⟨-s,1,0⟩ (-u)=-u-(s:E) := by
    simp only [evalInt,evalAt,Ring.intCast_neg,Ring.intCast_one,Ring.intCast_zero]
    grind only
  rw [i1,i2] at h
  have one := OrderedRing.zero_lt_one (R:=E)
  have n : -u-(s:E)<0 := by
    rcases s1 with a|a
    · rw [a,Ring.intCast_one]; grind only
    · rw [a,Ring.intCast_neg,Ring.intCast_one]; grind only
  have ppos := even_power_pos (-u-(s:E)) (Preorder.ne_of_lt n) m even
  rw [←h] at ppos
  have pos : 0<(p:E)+u := by grind only
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left pos).mp
  simpa only [Semiring.mul_zero] using ppos

#print axioms signed_real_smallEll
#print axioms two_power_lower
#print axioms real_unit_nontrivial
#print axioms even_power_pos
#print axioms actual_real_unit_positive

end CubicRealUnit750

namespace CubicGammaCeilingBridge
open Lean.Grind Std CubicGamma750 CubicRealUnit750 CubicUnitGammaBridge CubicRootAndPowerBounds
  CubicDiscreteLogBounds CubicLogFactorial CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude
  CubicConcreteLogAlgebra
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The real positivity, nontriviality, inverse choice, integer norm and
    rational log threshold all use the same ideal-free cubic order unit. -/
theorem m_threshold_from_real_cubic_unit (p q s : Int) (m : Nat) (U V : C) (u t lam : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E) (hm : Magnitude mag)
    (realLog realExp : E→E) (hL : LogLaws realLog) (hE : ExpTermLaw realLog realExp)
    (p1 : φ (-u)+y+z=0) (p2 : φ (-u)*y+φ (-u)*z+y*z= -1) (p3 : φ (-u)*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : (-u)*(-u)*(-u)-(-u)+(q:E)=0) (sgn : s=1∨s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣norm q (sub U (scalar s))) (dV : q∣norm q (sub V (scalar s)))
    (hU : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m)
    (p0 : 0<(p:E)) (u1 : 1<u) (m14 : 14≤m) (even : m%2=0)
    (t750 : (750:E)≤t) (eqt : (q:E)=t^3) 
    (endGamma : realExp (889*(50:E)⁻¹)<(750:E)^3*(8:E)⁻¹)
    (head : realExp ((m:E)*smallEll realLog (s:E) (-u)-lam)=(evalInt U (-u))^3)
    (ellUpper : smallEll realLog (s:E) (-u)<601*(200:E)⁻¹*t⁻¹)
    (ellLower : -(smallEll realLog (s:E) (-u))<601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤(1000:E)⁻¹) (lamLower : -lam≤(1000:E)⁻¹)
    (lamUpReal : lam≤5*t*(t^m)⁻¹) (lamLowReal : -lam≤5*t*(t^m)⁻¹) :
    13300<m := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have t2 : (2:E)<t := Preorder.lt_of_lt_of_le (by grind only) t750
  have t1 : 1<t := Preorder.lt_trans (by grind only) t2
  have t0 := Preorder.lt_trans one t1
  have u0 := Preorder.lt_trans one u1
  have eu : u^3-u=t^3 := by
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at eqt ⊢
    grind only
  have uU := (cubic_u_window t u t0 u0 eu).2
  have three : (0:E)<3 := by grind only
  have z0 := OrderedRing.mul_pos three t0
  have w1 : 1<(3:E)*t := by grind only
  have w2 : ((3:E)*t)⁻¹<1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right z0).mp
    rwa [Field.inv_mul_cancel (Preorder.ne_of_gt z0),Semiring.one_mul]
  have ux : u+1<2*t := by grind only
  have ell := signed_real_smallEll realLog hL t u s sgn t0 u1 ux
  have ut0 := actual_real_unit_positive p q s m U u u1 p0 sgn even rEq hU
  have ut1 := real_unit_nontrivial realLog realExp hL hE m m14 t _ lam _ t1 ell lamUpReal lamLowReal head
  exact cubic_gamma_actual_m_bound q s m U V (-u) t _ lam y z φ hf mag hm realLog realExp hL hE
    p1 p2 p3 pair rEq sgn utu inv dU dV ut0 ut1 head t750 eqt endGamma ellUpper ellLower lamUpper lamLower

#print axioms m_threshold_from_real_cubic_unit
end CubicGammaCeilingBridge
