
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
