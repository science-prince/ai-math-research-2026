import CubicVerifiedGammaFromRoots

namespace CubicGamma750

open Lean.Grind Std
attribute [local instance] Lean.Grind.Ring.intCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The norm is bounded twice. The coarse bound makes the exact unit
    circle coordinate < 1/4, giving a stronger second pass without sqrt. -/
theorem integral_norm_sandwich_two (q N : Int) (gamma s u v : E)
    (q128 : (128:E)≤(q:E))
    (g1 : 1<gamma) (sgn : s=1∨s= -1) (u0 : 0≤u) (un : gamma*(u*u)=1)
    (vlow : 1-u≤v) (vhigh : v≤1+u)
    (rootNorm : (N:E)=(gamma-s)*(v*v)) (divides : q∣N) :
    (q:E)≤(N:E) ∧ (N:E)<2*gamma := by
  obtain ⟨lo,coarse⟩ := integral_norm_sandwich q N gamma s u v
    g1 sgn u0 un vlow vhigh rootNorm divides
  have g16 : (16:E)<gamma := by grind only
  have g0 : 0<gamma := Preorder.lt_trans OrderedRing.zero_lt_one g1
  have u4 : (4:E)*u<1 := by
    by_cases h : (4:E)*u<1
    · exact h
    · have h1 : (1:E)≤(4:E)*u := by grind only
      have m := OrderedRing.mul_le_mul_of_nonneg_right h1
        (OrderedRing.mul_nonneg (show (0:E)≤4 by grind only) u0)
      rw [Semiring.one_mul] at m
      have m2 : (1:E)≤(4*u)*(4*u) := IsPreorder.le_trans _ _ _ h1 m
      have b := OrderedRing.mul_le_mul_of_nonneg_left m2 (Preorder.le_of_lt g0)
      rw [Semiring.mul_one] at b
      have e : gamma*((4*u)*(4*u))=(16:E)*(gamma*(u*u)) := by grind only
      rw [e,un,Semiring.mul_one] at b
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le g16 b))
  have v0 : 0<v := by grind only
  have v4 : (4:E)*v<5 := by
    have e := OrderedRing.mul_le_mul_of_nonneg_left vhigh (show (0:E)≤4 by grind only)
    grind only
  have a : 16*(v*v)<(25:E) := by
    have p : 0<(4:E)*v := OrderedRing.mul_pos (by grind only) v0
    have v5 := OrderedRing.mul_lt_mul_of_pos_right v4 p
    have f := OrderedRing.mul_lt_mul_of_pos_left v4 (show (0:E)<5 by grind only)
    grind only
  have gm : 0<gamma-s := by rcases sgn with x|x <;> rw [x] <;> grind only
  have gp : gamma-s≤gamma+1 := by rcases sgn with x|x <;> rw [x] <;> grind only
  have u := OrderedRing.mul_lt_mul_of_pos_left a gm
  have u' := OrderedRing.mul_le_mul_of_nonneg_left gp (show (0:E)≤25 by grind only)
  have upper : (16:E)*(N:E)<16*(2*gamma) := by rw [rootNorm]; grind only
  exact ⟨lo,(Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show (0:E)<16 by grind only)).mp upper⟩

#print axioms integral_norm_sandwich_two

end CubicGamma750

namespace CubicUnitGammaBridge

open Lean.Grind Std CubicGamma750 CubicOrderCore CubicScalarEmbedding CubicFiniteMagnitude CubicMagnitudeLimit
  CubicDiscreteLogBounds CubicLogFactorial
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem actual_unit_norm_cap_two (q s : Int) (U : C) (r : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (q128 : (128:E)≤(q:E))
    (sgn : s=1∨s= -1) (uN : norm q U=1) (dv : q∣norm q (sub U (scalar s)))
    (g1 : 1<evalInt U r) :
    (q:E)<2*evalInt U r := by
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
  obtain ⟨lo,hi⟩ := integral_norm_sandwich_two q (norm q (sub U (scalar s))) un (s:E) u v q128
    g1 sValue (hm.nonnegative _) unorm.symm vLower vUpper nsv dv
  exact Preorder.lt_of_le_of_lt lo hi

theorem actual_unit_or_inverse_gamma_two (q s : Int) (U V : C) (r : E) (y z : F)
    (φ : E→F) (hf : Embedding φ) (mag : F→E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : r*r*r-r+(q:E)=0) (q128 : (128:E)≤(q:E)) (sgn : s=1∨s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣norm q (sub U (scalar s))) (dV : q∣norm q (sub V (scalar s)))
    (Up : 0<evalInt U r) (Unt : evalInt U r≠1) :
    ∃ G : E,1<G ∧ (q:E)<2*G ∧ (G=evalInt U r∨G=(evalInt U r)⁻¹) := by
  by_cases l : 1<evalInt U r
  · exact ⟨evalInt U r,l,actual_unit_norm_cap_two q s U r y z φ hf mag hm p1 p2 p3 pair q128 sgn utu dU l,Or.inl rfl⟩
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
    exact ⟨evalInt V r,v1,actual_unit_norm_cap_two q s V r y z φ hf mag hm p1 p2 p3 pair q128 sgn nV dV v1,Or.inr b⟩

#print axioms actual_unit_norm_cap_two
#print axioms actual_unit_or_inverse_gamma_two
end CubicUnitGammaBridge
