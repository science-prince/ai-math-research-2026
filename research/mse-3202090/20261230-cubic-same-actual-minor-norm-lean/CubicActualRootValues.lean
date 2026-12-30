
namespace CubicActualRootValues

open Lean.Grind CubicOrderCore CubicFiniteMagnitude
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F : Type} [Field F]

theorem eval_int_linear (a : Int) (x : F) : evalInt ⟨a,1,0⟩ x=(a:F)+x := by
  simp only [evalInt,evalAt,Ring.intCast_one,Ring.intCast_zero,
    Semiring.one_mul,Semiring.zero_mul,Semiring.add_zero]

theorem eval_int_p_minus (p : Int) (x : F) : evalInt ⟨p,-1,0⟩ x=(p:F)-x := by
  simp only [evalInt,evalAt,Ring.intCast_neg,Ring.intCast_one,Ring.intCast_zero,
    Semiring.zero_mul,Semiring.add_zero]
  grind only

theorem inverse_nat_power (x : F) (n : Nat) : (x⁻¹)^n=(x^n)⁻¹ := by
  induction n with
  | zero => simp only [Semiring.pow_zero,Field.inv_one]
  | succ n ih => simp only [Semiring.pow_succ,Field.inv_mul,ih]

def alphaOne (q : Int) (U : C) (x : F) : F := evalInt (pow q U 3) x
def alphaTwo (q s : Int) (x : F) : F := (x-(s:F))^3*(-(q:F))⁻¹
def alphaError (p q : Int) (m : Nat) (x : F) : F := ((p:F)-x)^3*((q:F)^m)⁻¹

theorem alpha_two_cross (q s : Int) (x : F)
    (hs : s=1∨s= -1) (hx : x*x*x-x+(q:F)=0) (hq : (q:F)≠0) :
    alphaTwo q s x*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) x=evalInt (pow q ⟨-s,1,0⟩ 2) x := by
  have ss : (s:F)^2=1 := by
    rcases hs with e|e
    · rw [e,Ring.intCast_one,Semiring.one_pow]
    · rw [e,Ring.intCast_neg,Ring.intCast_one]
      grind only
  have xsign : ((-s:Int):F)+x=x-(s:F) := by rw [Ring.intCast_neg]; grind only
  rw [evalInt_mul _ _ _ _ hx,evalInt_pow _ _ _ hx,eval_int_linear,eval_int_linear,
    eval_int_linear, Ring.intCast_zero,AddCommMonoid.zero_add,xsign]
  have prod : (x-(s:F))*(x*((s:F)+x))= -(q:F) := by grind only
  have em : ((-(q:F))⁻¹)*(-(q:F))=1 := Field.inv_mul_cancel (by intro e; apply hq; grind only)
  unfold alphaTwo
  calc
    _ = (x-(s:F))^2*(((-(q:F))⁻¹)*((x-(s:F))*(x*((s:F)+x)))) := by grind only
    _ = _ := by rw [prod,em,Semiring.mul_one]

theorem unit_at_root (q p s : Int) (m : Nat) (U : C) (x : F)
    (hx : x*x*x-x+(q:F)=0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    (((p:F)-x)*evalInt U x)=(x-(s:F))^m := by
  rw [←eval_int_p_minus p x,←evalInt_mul _ _ _ _ hx,hu,evalInt_pow _ _ _ hx,eval_int_linear,
    Ring.intCast_neg]
  have e : -(s:F)+x=x-(s:F) := by grind only
  rw [e]

theorem unit_quotient_at_root (q p s : Int) (m : Nat) (U : C) (x : F)
    (hx : x*x*x-x+(q:F)=0) (hn : (p:F)-x≠0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    evalInt U x=(x-(s:F))^m*((p:F)-x)⁻¹ := by
  have h := unit_at_root q p s m U x hx hu
  have c := Field.mul_inv_cancel hn
  grind only

theorem norm_alpha_one_values (q : Int) (U : C) (x y z : F)
    (hU : norm q U=1)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F)) :
    alphaOne q U x*alphaOne q U y*alphaOne q U z=1 := by
  have p := evalInt_norm q (pow q U 3) x y z h1 h2 h3
  rw [norm_pow,hU,Int.one_pow,Ring.intCast_one] at p
  exact p

theorem norm_alpha_two_values (q s : Int) (x y z : F) (hs : s=1∨s= -1)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hq : (q:F)≠0) :
    alphaTwo q s x*alphaTwo q s y*alphaTwo q s z=1 := by
  have ss : -s=1∨ -s= -1 := by rcases hs with e|e <;> rw [e] <;> decide
  have p := evalInt_norm q ⟨-s,1,0⟩ x y z h1 h2 h3
  rw [norm_beta_sign q (-s) ss,Ring.intCast_neg,eval_int_linear,eval_int_linear,eval_int_linear,
    Ring.intCast_neg] at p
  have e : ∀ u : F, -(s:F)+u=u-(s:F) := by intro u; grind only
  simp only [e] at p
  have hx : (-(q:F))*( -(q:F))⁻¹=1 := Field.mul_inv_cancel (by intro h; apply hq; grind only)
  unfold alphaTwo
  calc
    _ = ((x-(s:F))*(y-(s:F))*(z-(s:F)))^3*((-(q:F))⁻¹)^3 := by
      simp only [CommSemiring.mul_pow]
      grind only
    _ = _ := by rw [←CommSemiring.mul_pow,p,hx,Semiring.one_pow]

theorem ratio_connects_alpha_one (p q s : Int) (m : Nat) (U : C) (x : F)
    (hx : x*x*x-x+(q:F)=0) (hm : m%2=0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    alphaOne q U x*alphaError p q m x=(alphaTwo q s x)^m := by
  have powS := congrArg (fun t:F=>t^3) (unit_at_root q p s m U x hx hu)
  rw [CommSemiring.mul_pow] at powS
  have sign := congrArg (fun t : Int=>(t:F)) (neg_pow_even q m hm)
  rw [Ring.intCast_pow,Ring.intCast_neg,Ring.intCast_pow] at sign
  unfold alphaOne alphaError alphaTwo
  rw [evalInt_pow _ _ _ hx,CommSemiring.mul_pow,inverse_nat_power,sign]
  have e : ((x-(s:F))^m)^3=((x-(s:F))^3)^m := by
    rw [←integer_power_mul,←integer_power_mul,Nat.mul_comm m 3]
  rw [←e,←powS]
  grind only

theorem real_alpha_ratio_cross (q s : Int) (u : F)
    (h : (-u)*(-u)*(-u)-(-u)+(q:F)=0) (hs : s=1∨s= -1) (hq : (q:F)≠0) :
    alphaTwo q s (-u)*(u*(u-(s:F)))=(u+(s:F))*(u+(s:F)) := by
  have e := alpha_two_cross q s (-u) hs h hq
  rw [evalInt_mul _ _ _ _ h,evalInt_pow _ _ _ h,eval_int_linear,eval_int_linear,eval_int_linear,
    Ring.intCast_zero,AddCommMonoid.zero_add,Ring.intCast_neg] at e
  grind only

theorem no_ideal_unit_with_values (p q s H : Int) (m : Nat)
    (hq : q≠0) (he : p*p*p-p+q=q^m) (hs : s=1∨s= -1)
    (hd : p-s=q*H) (hm : m%2=0) :
    ∃ U V : C, mul q U V=scalar 1 ∧ norm q U=1 ∧ norm q V=1 ∧
      (q∣ norm q (sub U (scalar s))) ∧ (q∣ norm q (sub V (scalar s))) ∧
      ∀ x : F, x*x*x-x+(q:F)=0 →
        (((p:F)-x)*evalInt U x=(x-(s:F))^m) ∧
        evalInt U x*evalInt V x=1 ∧
        alphaOne q U x*alphaError p q m x=(alphaTwo q s x)^m := by
  obtain ⟨U,V, hu,huv,nU,rU,rV⟩ := integral_unit_packet p q s H m hq he hs hd hm
  have z := congrArg (norm q) huv
  rw [norm_mul,nU,Int.one_mul] at z
  have nV : norm q V=1 := by simpa [norm,scalar] using z
  refine ⟨U,V,huv,nU,nV,rU,rV,?_⟩
  intro x hx
  have qv := congrArg (fun v=>evalInt v x) huv
  rw [evalInt_mul _ _ _ _ hx,evalInt_scalar,Ring.intCast_one] at qv
  exact ⟨unit_at_root q p s m U x hx hu,qv,ratio_connects_alpha_one p q s m U x hx hm hu⟩

#print axioms eval_int_linear
#print axioms eval_int_p_minus
#print axioms inverse_nat_power
#print axioms alpha_two_cross
#print axioms unit_at_root
#print axioms unit_quotient_at_root
#print axioms norm_alpha_one_values
#print axioms norm_alpha_two_values
#print axioms ratio_connects_alpha_one
#print axioms real_alpha_ratio_cross
#print axioms no_ideal_unit_with_values

end CubicActualRootValues
