import Init

namespace Cubic645TailScalingAlgebra
open Lean.Grind Std
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem anchor_linear (u A B t : F) (A1 : 1≤A) (AB : A≤B) (t1 : 1≤t)
    (lu : u<A+t-1) : u<B*t := by
  have st : 0≤t-1 := by grind only
  have sA : 0≤A-1 := by grind only
  have a0 := OrderedRing.mul_nonneg sA st
  have id : A*t-(A+t-1)=(A-1)*(t-1) := by grind only
  have h : A+t-1≤A*t := by grind only
  have ht : 0≤t := by grind only
  exact Preorder.lt_of_lt_of_le lu
    (IsPreorder.le_trans _ _ _ h (OrderedRing.mul_le_mul_of_nonneg_right AB ht))

theorem two_from_anchor (u B t x : F) (B4 : 4≤B) (t1 : 1≤t)
    (eq : x=B*t) (lu : u<t+1) : 2*u<x := by
  have t0 : 0≤t := by grind only
  have q := OrderedRing.mul_le_mul_of_nonneg_right B4 t0
  rw [←eq] at q
  grind only

theorem scaled_log_sum_negative (x t a b c : F)
    (xp : 0≤x) (xt : 6469≤1000*x) (t1 : 1≤t)
    (aB : 50*a<77*x*t) (bB : b<x) (cB : c<3) :
    500*(a+b+c)+(3951+(500-3350*t)*x)<0 := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right t1 xp
  rw [Semiring.one_mul] at h
  have ee : x*t=t*x := CommSemiring.mul_comm _ _
  rw [←ee] at h
  have e : 500*(a+b+c)+(3951+(500-3350*t)*x)=
      10*(50*a)+(500*b)+(500*c)+3951+500*x-3350*(x*t) := by grind only
  rw [e]
  grind only

theorem tail_exp_cap (exp ln : F→F)
    (exp0 : exp 0=1) (exp_add : ∀ a b, exp (a+b)=exp a*exp b)
    (exp_pos : ∀ a,0<exp a)
    (exp_lt : ∀ {a b},a<b→exp a<exp b)
    (exp_ln : ∀ t,0<t→exp (ln t)=t)
    (a b g c s : F) (hp : 0<c)
    (hsize : s*g<c) (hlog : a+b+ln c<0) :
    exp a*(s*exp b)*g<1 := by
  calc
    _ = exp (a+b)*(s*g) := by rw [exp_add]; grind only
    _ < exp (a+b)*c := OrderedRing.mul_lt_mul_of_pos_left hsize (exp_pos _)
    _ = exp (a+b+ln c) := by rw [exp_add (a+b) (ln c),exp_ln c hp]
    _ < exp 0 := exp_lt hlog
    _ = 1 := exp0

#print axioms anchor_linear
#print axioms two_from_anchor
#print axioms scaled_log_sum_negative
#print axioms tail_exp_cap
end Cubic645TailScalingAlgebra
