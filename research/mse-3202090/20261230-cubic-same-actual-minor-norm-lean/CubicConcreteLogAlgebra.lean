
namespace CubicConcreteLogAlgebra

open Lean.Grind CubicActualRootValues CubicOrderCore CubicExponentialCentering
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Field F]

theorem exp_value_nonzero (exp : F→F) (he : ExpLaws exp) (u : F) : exp u≠0 := by
  have e : u+(-u)=0 := by grind only
  have h := he.add u (-u)
  rw [e,he.zero] at h
  intro z
  rw [z,Semiring.zero_mul] at h
  exact Field.zero_ne_one h.symm

theorem exp_minus (exp : F→F) (he : ExpLaws exp) (u : F) : exp (-u)=(exp u)⁻¹ := by
  have e : u+(-u)=0 := by grind only
  have h := he.add u (-u)
  rw [e,he.zero] at h
  have c := Field.mul_inv_cancel (exp_value_nonzero exp he u)
  grind only

theorem exp_diff (exp : F→F) (he : ExpLaws exp) (u v : F) : exp (u-v)=exp u*(exp v)⁻¹ := by
  have e : u-v=u+(-v) := by grind only
  rw [e,he.add,exp_minus exp he]

def smallEll (log : F→F) (s x : F) : F :=
  2*log (1-s*x⁻¹)-log (1+s*x⁻¹)

def smallLambda (log : F→F) (p x correction : F) : F :=
  3*log (1-x*p⁻¹)+correction

theorem explode_small_ell (exp log : F→F) (he : ExpLaws exp) (s x : F)
    (hl1 : exp (log (1-s*x⁻¹))=1-s*x⁻¹)
    (hl2 : exp (log (1+s*x⁻¹))=1+s*x⁻¹) :
    exp (smallEll log s x)=(1-s*x⁻¹)^2*(1+s*x⁻¹)⁻¹ := by
  unfold smallEll
  rw [exp_diff exp he,Semiring.ofNat_eq_natCast 2,←pow_exp exp he,hl1,hl2]

theorem root_shifts_nonzero (q s : Int) (x : F) (hq : (q:F)≠0)
    (hs : s=1∨s= -1) (hx : x*x*x-x+(q:F)=0) :
    x≠0 ∧ x-(s:F)≠0 ∧ x+(s:F)≠0 := by
  have ss : (s:F)*(s:F)=1 := by
    rcases hs with e|e
    · rw [e,Ring.intCast_one,Semiring.one_mul]
    · rw [e,Ring.intCast_neg,Ring.intCast_one]
      grind only
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [e] at hx
    exact hq (by grind only)
  · intro e
    have ex : x=(s:F) := by grind only
    rw [ex] at hx
    exact hq (by grind only)
  · intro e
    have ex : x= -(s:F) := by grind only
    rw [ex] at hx
    exact hq (by grind only)

theorem log_unit_second_equals_alpha (q s : Int) (x : F)
    (hq : (q:F)≠0) (hs : s=1∨s= -1) (hx : x*x*x-x+(q:F)=0)
    (exp log : F→F) (he : ExpLaws exp)
    (hl1 : exp (log (1-(s:F)*x⁻¹))=1-(s:F)*x⁻¹)
    (hl2 : exp (log (1+(s:F)*x⁻¹))=1+(s:F)*x⁻¹) :
    exp (smallEll log (s:F) x)=alphaTwo q s x := by
  obtain ⟨x0,xm,xp⟩ := root_shifts_nonzero q s x hq hs hx
  have X := Field.mul_inv_cancel x0
  have e := alpha_two_cross q s x hs hx hq
  rw [evalInt_mul _ _ _ _ hx,evalInt_pow _ _ _ hx,eval_int_linear,eval_int_linear,eval_int_linear,
    Ring.intCast_zero,AddCommMonoid.zero_add,Ring.intCast_neg] at e
  have cross : alphaTwo q s x*(x*(x+(s:F)))=(x-(s:F))^2 := by
    have hpp : (s:F)+x=x+(s:F) := by grind only
    have hmp : -(s:F)+x=x-(s:F) := by grind only
    rwa [hpp,hmp] at e
  have h1 : (1-(s:F)*x⁻¹)*x=x-(s:F) := by grind only
  have h2 : (1+(s:F)*x⁻¹)*x=x+(s:F) := by grind only
  have lm : 1+(s:F)*x⁻¹≠0 := by
    intro z
    rw [z,Semiring.zero_mul] at h2
    exact xp h2.symm
  have L := Field.mul_inv_cancel lm
  rw [explode_small_ell exp log he _ _ hl1 hl2]
  have m : (1-(s:F)*x⁻¹)^2*(1+(s:F)*x⁻¹)⁻¹*(x*(x+(s:F)))=(x-(s:F))^2 := by
    rw [←h2,←h1,CommSemiring.mul_pow]
    grind only
  have ne : x*(x+(s:F))≠0 := fun e=>(Field.of_mul_eq_zero e).elim x0 xp
  have p := Field.mul_inv_cancel ne
  grind only

theorem log_error_equals_alpha_error (p q : Int) (m : Nat) (x c : F) (p0 : (p:F)≠0)
    (exp log : F→F) (he : ExpLaws exp)
    (hl : exp (log (1-x*(p:F)⁻¹))=1-x*(p:F)⁻¹)
    (hc : exp c=(p:F)^3*((q:F)^m)⁻¹) :
    exp (smallLambda log (p:F) x c)=alphaError p q m x := by
  unfold smallLambda alphaError
  rw [he.add,Semiring.ofNat_eq_natCast 3,←pow_exp exp he,hl,hc]
  have P := Field.mul_inv_cancel p0
  have t : (1-x*(p:F)⁻¹)*(p:F)=(p:F)-x := by grind only
  rw [←Semiring.mul_assoc,←CommSemiring.mul_pow,t]

theorem log_ratio_equals_alpha_one (p q s : Int) (m : Nat) (U : C) (x ell lam : F)
    (exp : F→F) (he : ExpLaws exp) (hx : x*x*x-x+(q:F)=0) (even : m%2=0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m)
    (h1 : exp ell=alphaTwo q s x) (h2 : exp lam=alphaError p q m x) :
    exp ((m:F)*ell-lam)=alphaOne q U x := by
  rw [exp_diff exp he,←pow_exp exp he,h1,h2]
  have h := ratio_connects_alpha_one p q s m U x hx even hu
  have q := Field.mul_inv_cancel (exp_value_nonzero exp he lam)
  rw [h2] at q
  grind only

#print axioms exp_value_nonzero
#print axioms exp_minus
#print axioms exp_diff
#print axioms explode_small_ell
#print axioms root_shifts_nonzero
#print axioms log_unit_second_equals_alpha
#print axioms log_error_equals_alpha_error
#print axioms log_ratio_equals_alpha_one

end CubicConcreteLogAlgebra
