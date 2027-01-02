import Init
set_option maxHeartbeats 3500000

namespace CubicDiscreteLogBounds

open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

structure LogLaws (log : E→E) : Prop where
  one : log 1=0
  multiply : ∀ x y,0<x→0<y→log (x*y)=log x+log y
  monotone : ∀ x y,0<x→x≤y→log x≤log y
  sub_one_upper : ∀ x,0<x→log x≤x-1

theorem log_inverse (log : E→E) (h : LogLaws log) (x : E) (x0 : 0<x) :
    log x⁻¹= -(log x) := by
  have c := Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have s := h.multiply x x⁻¹ x0 (Field.IsOrdered.inv_pos_iff.mpr x0)
  rw [c,h.one] at s
  grind only

theorem log_quotient (log : E→E) (h : LogLaws log) (x y : E) (x0 : 0<x) (y0 : 0<y) :
    log (x*y⁻¹)=log x-log y := by
  rw [h.multiply x y⁻¹ x0 (Field.IsOrdered.inv_pos_iff.mpr y0),log_inverse log h y y0]
  grind only

theorem log_line_upper (log : E→E) (h : LogLaws log) (x y : E) (x0 : 0<x) (y0 : 0<y) :
    log x≤log y+(x-y)*y⁻¹ := by
  have t := h.sub_one_upper (x*y⁻¹)
    (OrderedRing.mul_pos x0 (Field.IsOrdered.inv_pos_iff.mpr y0))
  rw [log_quotient log h x y x0 y0] at t
  have cy := Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  grind only

theorem log_ratio_upper_from_one (log : E→E) (h : LogLaws log)
    (x y : E) (y0 : 0<y) (yx : y≤x) (logy : 1≤log y) :
    log x≤(x*y⁻¹)*log y := by
  have x0 := Preorder.lt_of_lt_of_le y0 yx
  have t := log_line_upper log h x y x0 y0
  have cy := Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  have kpos := OrderedRing.mul_nonneg (by grind only : 0≤x-y)
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr y0))
  have e := OrderedRing.mul_le_mul_of_nonneg_left logy kpos
  rw [Semiring.mul_one] at e
  have v := OrderedAdd.add_le_add (IsPreorder.le_refl (log y)) e
  have w : log y+(x-y)*y⁻¹*log y=(x*y⁻¹)*log y := by
    clear t e v kpos h
    grind only
  rw [w] at v
  exact IsPreorder.le_trans _ _ _ t v

theorem log_ratio_monotone_tail (log : E→E) (h : LogLaws log) (x y : E)
    (y0 : 0<y) (yx : y≤x) (logy : 1≤log y) :
    log x*x⁻¹≤log y*y⁻¹ := by
  have x0 := Preorder.lt_of_lt_of_le y0 yx
  have t := log_ratio_upper_from_one log h x y y0 yx logy
  have b := OrderedRing.mul_le_mul_of_nonneg_right t
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr x0))
  have cx := Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have e : x*y⁻¹*log y*x⁻¹=log y*y⁻¹ := by
    calc
      x*y⁻¹*log y*x⁻¹ = (x*x⁻¹)*(log y*y⁻¹) := by grind only
      _ = _ := by rw [cx,Semiring.one_mul]
  rwa [e] at b

theorem two_log_upper_from_anchor (log : E→E) (h : LogLaws log) (x y : E)
    (y2 : 2<y) (yx : y≤x) (base : 2*log y<y) :
    2*log x<x := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have htwo : (0:E)<2 := by grind only
  have y0 : 0<y := Preorder.lt_trans htwo y2
  have x0 : 0<x := Preorder.lt_of_lt_of_le y0 yx
  have t := log_line_upper log h x y x0 y0
  have cv := Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  have e := OrderedRing.mul_lt_mul_of_pos_right y2 (Field.IsOrdered.inv_pos_iff.mpr y0)
  rw [cv] at e
  have e2 := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt e) (by grind only : 0≤x-y)
  grind only

theorem log_positive_perturbation_lower (log : E→E) (h : LogLaws log) (x : E) (x0 : 0≤x) :
    x*(1+x)⁻¹≤log (1+x) := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have a : 0<(1:E)+x := by grind only
  have t := h.sub_one_upper ((1+x)⁻¹) (Field.IsOrdered.inv_pos_iff.mpr a)
  rw [log_inverse log h (1+x) a] at t
  have c := Field.mul_inv_cancel (Preorder.ne_of_gt a)
  grind only

def potential (log : E→E) (x : E) : E :=
  ((2:E)⁻¹*x*x)*log x-(4:E)⁻¹*x*x

/-- Direct finite-step proof of the integral comparison for x log x. -/
theorem potential_increment_sharp (log : E→E) (h : LogLaws log) (x : E) (x1 : 1≤x) :
    potential log (x+1)-potential log x≤(x+(2:E)⁻¹)*log (x+1)-(4:E)⁻¹ := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have x0 :0<x := Preorder.lt_of_lt_of_le one x1
  have y0 : 0<x+1 := by grind only
  have y1 : (1:E)≤x+1 := by grind only
  have two0 : (0:E)<2 := by grind only
  have four0 : (0:E)<4 := by grind only
  have ti := Field.mul_inv_cancel (Preorder.ne_of_gt two0)
  have fi := Field.mul_inv_cancel (Preorder.ne_of_gt four0)
  have xi := Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have eq : potential log (x+1)-potential log x=
      (x+((2:E)⁻¹))*log (x+1)+
      (((2:E)⁻¹*x*x)*(log (x+1)-log x))-
      ((2*x+1)*(4:E)⁻¹) := by unfold potential; grind only
  rw [eq]
  have lelog := log_line_upper log h (x+1) x y0 x0
  have d : log (x+1)-log x≤x⁻¹ := by grind only
  have nn : 0≤(2:E)⁻¹*x*x := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr two0)) (Preorder.le_of_lt x0))
    (Preorder.le_of_lt x0)
  have bound := OrderedRing.mul_le_mul_of_nonneg_left d nn
  have hA := OrderedAdd.add_le_add (IsPreorder.le_refl ((x+((2:E)⁻¹))*log (x+1))) bound
  have hB := OrderedAdd.add_le_add hA (IsPreorder.le_refl (-((2*x+1)*(4:E)⁻¹)))
  have hD : (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*x⁻¹-((2*x+1)*(4:E)⁻¹) =
      (x+(2:E)⁻¹)*log (x+1)-(4:E)⁻¹ := by grind only
  have hB' : (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*(log (x+1)-log x)-((2*x+1)*(4:E)⁻¹) ≤
      (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*x⁻¹-((2*x+1)*(4:E)⁻¹) := by
    simpa only [Ring.sub_eq_add_neg] using hB
  rwa [hD] at hB'

theorem potential_increment_le (log : E→E) (h : LogLaws log) (x : E) (x1 : 1≤x) :
    potential log (x+1)-potential log x≤(x+1)*log (x+1) := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have y1 : (1:E)≤x+1 := by grind only
  have ly := h.monotone 1 (x+1) one y1
  rw [h.one] at ly
  have two0 : (0:E)<2 := by grind only
  have four0 : (0:E)<4 := by grind only
  have ti := Field.mul_inv_cancel (Preorder.ne_of_gt two0)
  have invfour : (0:E)≤(4:E)⁻¹ := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr four0)
  have half : (2:E)⁻¹≤1 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left two0).mp
    rw [ti,Semiring.mul_one]
    grind only
  have z := OrderedRing.mul_le_mul_of_nonneg_right (show x+(2:E)⁻¹≤x+1 by grind only) ly
  have t := potential_increment_sharp log h x x1
  grind only

#print axioms log_inverse
#print axioms log_quotient
#print axioms log_line_upper
#print axioms log_ratio_upper_from_one
#print axioms log_ratio_monotone_tail
#print axioms two_log_upper_from_anchor
#print axioms log_positive_perturbation_lower
#print axioms potential_increment_sharp
#print axioms potential_increment_le

end CubicDiscreteLogBounds

namespace CubicLogFactorial
open Lean.Grind Std CubicDiscreteLogBounds
attribute [local instance] Lean.Grind.Semiring.natCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- A prefix sum over indices strictly below n. -/
def nsum (f : Nat→E) (n : Nat) : E := ((List.range n).map f).sum

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem sum_append (xs ys : List E) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.sum_nil]; grind only
  | cons x xs ih =>
    simp only [List.cons_append,List.sum_cons,ih]
    grind only

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem nsum_zero (f : Nat→E) : nsum f 0=0 := rfl

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem nsum_succ (f : Nat→E) (n : Nat) : nsum f (n+1)=nsum f n+f n := by
  unfold nsum
  simp only [List.range_succ,List.map_append,sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Semiring.add_zero]

theorem cast_one_le (n : Nat) (hn : 1≤n) : (1:E)≤(n:E) := by
  simpa only [Semiring.natCast_one] using OrderedRing.natCast_le_natCast_of_le (R:=E) 1 n hn

theorem potential_prefix (log : E→E) (h : LogLaws log) (n : Nat) (hn : 0<n) :
    potential log (n:E)+(4:E)⁻¹≤nsum (fun j=>(j:E)*log (j:E)) (n+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases n0 : n=0
    · subst n
      rw [nsum_succ,nsum_succ,nsum_zero]
      simp only [Nat.zero_add,Semiring.natCast_zero,Semiring.zero_mul,Semiring.natCast_one,h.one,potential,
        Semiring.mul_one,Semiring.mul_zero]
      grind only
    · have npos : 0<n := by omega
      have x1 := cast_one_le (E:=E) n (by omega)
      have v := potential_increment_le log h (n:E) x1
      have ih' := ih npos
      rw [nsum_succ]
      change potential log (((n+1):Nat):E)+(4:E)⁻¹ ≤
        nsum (fun j => (j:E)*log (j:E)) (n+1) + (((n+1):Nat):E)*log (((n+1):Nat):E)
      simp only [Semiring.natCast_add,Semiring.natCast_one]
      grind only

/-- Use the extra half-log in the last step. This is why the error in
    the normalized factorial estimate has denominator K, not K-1. -/
theorem potential_sharp_prefix (log : E→E) (h : LogLaws log) (n : Nat) (hn : 0<n) :
    potential log (((n+1:Nat):E))+(4:E)⁻¹-((n:E)+(2:E)⁻¹)*log (((n+1:Nat):E))≤
      nsum (fun j=>(j:E)*log (j:E)) (n+1) := by
  have prev := potential_prefix log h n hn
  have step := potential_increment_sharp log h (n:E) (cast_one_le n (by omega))
  simp only [Semiring.natCast_add,Semiring.natCast_one]
  have four : (0:E)<4 := by have t := OrderedRing.zero_lt_one (R:=E); grind only
  have f := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr four)
  grind only

omit [LawfulOrderLT E] in
theorem pow_pos_explicit (x : E) (h : 0<x) (n : Nat) : 0<x^n := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using OrderedRing.zero_lt_one (R:=E)
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_pos ih h

omit [LawfulOrderLT E] in
theorem log_pow (log : E→E) (h : LogLaws log) (x : E) (hx : 0<x) (n : Nat) :
    log (x^n)=(n:E)*log x := by
  induction n with
  | zero => simp only [Semiring.pow_zero,h.one,Semiring.natCast_zero,Semiring.zero_mul]
  | succ n ih =>
    rw [Semiring.pow_succ,h.multiply _ _ (pow_pos_explicit x hx n) hx,ih]
    simp only [Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul]

def fac : Nat→Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem fac_pos (n : Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Only the positive single Taylor-term lower bound for exp is needed. -/
structure ExpTermLaw (log exp : E→E) : Prop where
  exp_pos : ∀ x,0<exp x
  log_exp : ∀ x,log (exp x)=x
  term_le : ∀ x,0≤x→∀ j : Nat,x^j*((fac j:E)⁻¹)≤exp x

theorem log_fac_term (log exp : E→E) (h : LogLaws log) (he : ExpTermLaw log exp) (n : Nat) :
    (n:E)*log (n:E)-(n:E)≤log (fac n:E) := by
  by_cases e : n=0
  · subst n
    simp only [fac,Semiring.natCast_zero,Semiring.natCast_one,h.one,Semiring.zero_mul]
    grind only
  · have one := OrderedRing.zero_lt_one (R:=E)
    have xn := cast_one_le (E:=E) n (by omega)
    have yn := cast_one_le (E:=E) (fac n) (fac_pos n)
    have xp := Preorder.lt_of_lt_of_le one xn
    have yp := Preorder.lt_of_lt_of_le one yn
    have pp := pow_pos_explicit (n:E) xp n
    have trm := he.term_le (n:E) (Preorder.le_of_lt xp) n
    have lp := h.monotone _ _ (OrderedRing.mul_pos pp (Field.IsOrdered.inv_pos_iff.mpr yp)) trm
    rw [log_quotient log h _ _ pp yp,he.log_exp,log_pow log h _ xp n] at lp
    grind only

omit [LawfulOrderLT E] in
theorem nsum_mono (u v : Nat→E) (n : Nat) (h : ∀ i,i<n→u i≤v i) :
    nsum u n≤nsum v n := by
  induction n with
  | zero => exact IsPreorder.le_refl _
  | succ n ih =>
    rw [nsum_succ,nsum_succ]
    exact OrderedAdd.add_le_add (ih (fun i hi=>h i (by omega))) (h n (by omega))

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem nsum_sub (u v : Nat→E) (n : Nat) :
    nsum (fun j=>u j-v j) n=nsum u n-nsum v n := by
  induction n with
  | zero => simp only [nsum_zero]; grind only
  | succ n ih => rw [nsum_succ,nsum_succ,nsum_succ,ih]; grind only

theorem twice_degree_sum (n : Nat) : (2:E)*nsum (fun j=>(j:E)) n=(n:E)*((n:E)-1) := by
  induction n with
  | zero => simp only [nsum_zero]; grind only
  | succ n ih => rw [nsum_succ]; simp only [Semiring.natCast_succ]; grind only

#print axioms sum_append
#print axioms nsum_zero
#print axioms nsum_succ
#print axioms cast_one_le
#print axioms potential_prefix
#print axioms potential_sharp_prefix
#print axioms pow_pos_explicit
#print axioms log_pow
#print axioms fac_pos
#print axioms log_fac_term
#print axioms nsum_mono
#print axioms nsum_sub
#print axioms twice_degree_sum

/-- The factorial correction as an exact finite sum; no integral, derivative
    or axiom about Stirling asymptotics is used. -/
theorem factorial_prefix_normalized (log exp : E→E) (h : LogLaws log)
    (he : ExpTermLaw log exp) (n : Nat) (hn : 0<n) :
    log (((n+1:Nat):E))-3*(2:E)⁻¹-(log (((n+1:Nat):E))+(2:E)⁻¹)*(((n+1:Nat):E)⁻¹) ≤
      (2*nsum (fun j=>log (fac j:E)) (n+1))*((((n+1:Nat):E)*(n:E))⁻¹) := by
  let x : E := ((n+1:Nat):E)
  let y : E := (n:E)
  change log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹ ≤
      (2*nsum (fun j=>log (fac j:E)) (n+1))*((x*y)⁻¹)
  have xy : x=y+1 := by simp only [x,y,Semiring.natCast_succ]
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have four : (0:E)<4 := by grind only
  have y0 : 0<y := Preorder.lt_of_lt_of_le one (cast_one_le n hn)
  have x0 : 0<x := by grind only
  have hprod := OrderedRing.mul_pos x0 y0
  have inv2 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have inv4 := Field.mul_inv_cancel (Preorder.ne_of_gt four)
  have invx := Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have a := potential_sharp_prefix log h n hn
  change potential log x+(4:E)⁻¹-(y+(2:E)⁻¹)*log x≤
    nsum (fun j=>(j:E)*log (j:E)) (n+1) at a
  have b := twice_degree_sum (E:=E) (n+1)
  change (2:E)*nsum (fun j=>(j:E)) (n+1)=x*(x-1) at b
  have c := nsum_mono (fun j => (j:E)*log (j:E)-(j:E)) (fun j=>log (fac j:E)) (n+1)
    (fun j _ => log_fac_term log exp h he j)
  rw [nsum_sub] at c
  have z : potential log x+(4:E)⁻¹-(y+(2:E)⁻¹)*log x-
    nsum (fun j=>(j:E)) (n+1) ≤ nsum (fun j=>log (fac j:E)) (n+1) := by grind only
  have w := OrderedRing.mul_le_mul_of_nonneg_left z (Preorder.le_of_lt two)
  have ident : (2:E)*(potential log x+(4:E)⁻¹-(y+(2:E)⁻¹)*log x-
    nsum (fun j=>(j:E)) (n+1)) = (log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹)*(x*y) := by
    unfold potential
    clear a c z w h he hprod y0 x0 one two four
    grind only
  rw [ident] at w
  exact (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hprod).mpr w

theorem inv_le_inv (x y : E) (y0 : 0<y) (yx : y≤x) : x⁻¹≤y⁻¹ := by
  have xpos := Preorder.lt_of_lt_of_le y0 yx
  have mul := OrderedRing.mul_le_mul_of_nonneg_left yx
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr xpos))
  rw [Field.inv_mul_cancel (Preorder.ne_of_gt xpos)] at mul
  simpa only [Semiring.one_mul] using (Field.IsOrdered.le_mul_inv_iff_mul_le (x⁻¹) 1 y0).mpr mul

theorem log_plus_inv_tail (log : E→E) (h : LogLaws log) (x y c : E)
    (y0 : 0<y) (yx : y≤x) (logy : 1≤log y) (c0 : 0≤c) :
    (log x+c)*x⁻¹≤(log y+c)*y⁻¹ := by
  rw [Semiring.right_distrib,Semiring.right_distrib]
  exact OrderedAdd.add_le_add (log_ratio_monotone_tail log h x y y0 yx logy)
    (OrderedRing.mul_le_mul_of_nonneg_left (inv_le_inv x y y0 yx) c0)

theorem log_ge_one_of_four (log : E→E) (h : LogLaws log) (x : E) (hx : (4:E)≤x) :
    1≤log x := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have four : (0:E)<4 := by grind only
  have inv2 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have a := log_positive_perturbation_lower log h (1:E) (Preorder.le_of_lt one)
  have b := h.multiply (2:E) 2 two two
  have b' : (2:E)*2=4 := by grind only
  rw [b'] at b
  have c := h.monotone (4:E) x four hx
  have a' : (1:E)+(1:E)=2 := by grind only
  rw [a',Semiring.one_mul] at a
  grind only

theorem factorial_correction_750 (log exp : E→E) (h : LogLaws log)
    (he : ExpTermLaw log exp) (n : Nat) (hn : 11100≤n+1)
    (endlog : log (11100:E)<47*(5:E)⁻¹) :
    log (((n+1:Nat):E))-1501*(1000:E)⁻¹ <
      (2*nsum (fun j=>log (fac j:E)) (n+1))*((((n+1:Nat):E)*(n:E))⁻¹) := by
  let x : E := ((n+1:Nat):E)
  change log x-1501*(1000:E)⁻¹ <
        (2*nsum (fun j=>log (fac j:E)) (n+1))*((x*(n:E))⁻¹)
  have stem := factorial_prefix_normalized log exp h he n (by omega)
  change log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹≤
        (2*nsum (fun j=>log (fac j:E)) (n+1))*((x*(n:E))⁻¹) at stem
  have yx : (11100:E)≤x := by
    simpa only [Semiring.natCast_eq_ofNat,x] using OrderedRing.natCast_le_natCast_of_le (R:=E) 11100 (n+1) hn
  have one := OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)<2 := by grind only
  have five : (0:E)<5 := by grind only
  have thousand : (0:E)<1000 := by grind only
  have y0 : (0:E)<11100 := by grind only
  have four : (4:E)≤11100 := by grind only
  have ly := log_ge_one_of_four log h 11100 four
  have half : (0:E)≤(2:E)⁻¹ := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr two)
  have t := log_plus_inv_tail log h x 11100 ((2:E)⁻¹) y0 yx ly half
  have i2 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have i5 := Field.mul_inv_cancel (Preorder.ne_of_gt five)
  have i1000 := Field.mul_inv_cancel (Preorder.ne_of_gt thousand)
  have eps : (log (11100:E)+(2:E)⁻¹)*(11100:E)⁻¹<(1000:E)⁻¹ := by
    apply (Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ y0).mpr
    have ar : (47:E)*(5:E)⁻¹+(2:E)⁻¹<(1000:E)⁻¹*11100 := by grind only
    grind only
  have combine := Preorder.lt_of_le_of_lt t eps
  have s : log x-1501*(1000:E)⁻¹ <
    log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹ := by grind only
  exact Preorder.lt_of_lt_of_le s stem

#print axioms factorial_prefix_normalized
#print axioms inv_le_inv
#print axioms log_plus_inv_tail
#print axioms log_ge_one_of_four
#print axioms factorial_correction_750

end CubicLogFactorial

namespace CubicRootAndPowerBounds
open Lean.Grind Std CubicLogFactorial CubicDiscreteLogBounds
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem cube_increasing (x y : E) (hx : 0≤x) (hy : 0<y) (lt : x<y) : x^3<y^3 := by
  have u := OrderedRing.mul_nonneg hx hx
  have v := OrderedRing.mul_nonneg hx (Preorder.le_of_lt hy)
  have w := OrderedRing.mul_pos hy hy
  have pos : 0<y*y+y*x+x*x := by grind only
  have d : 0<y-x := by grind only
  have h := OrderedRing.mul_pos d pos
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  grind only

theorem lt_of_cube_lt (x y : E) (_hx : 0≤x) (hy : 0≤y) (lt : x^3<y^3) : x<y := by
  rcases LinearOrder.trichotomy x y with l|e|g
  · exact l
  · rw [e] at lt
    exact False.elim (Preorder.lt_irrefl _ lt)
  · have p := cube_increasing y x hy (Preorder.lt_of_le_of_lt hy g) g
    exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans p lt))

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem cube_pow (t : E) (n : Nat) : (t^3)^n=(t^n)^3 := by
  induction n with
  | zero => simp only [Semiring.pow_zero,Semiring.one_pow]
  | succ n ih =>
    calc
      _ = (t^3)^n*t^3 := Semiring.pow_succ _ _
      _ = (t^n)^3*t^3 := by rw [ih]
      _ = (t^n*t)^3 := (CommSemiring.mul_pow (t^n) t 3).symm
      _ = _ := by rw [Semiring.pow_succ t n]

theorem cubic_p_window (p q t : E) (m : Nat) (tp : 0<t) (qp : 1<q) (pq : q<p)
    (qt : q=t^3) (eqn : p^3-p=q^m-q) : t^m<p ∧ p<t^m+1 := by
  have tPow := pow_pos_explicit t tp m
  have one := OrderedRing.zero_lt_one (R:=E)
  have p1 := Preorder.lt_trans qp pq
  have p0 := Preorder.lt_trans one p1
  have pe : p^3=(t^m)^3+(p-q) := by rw [qt,cube_pow] at eqn; grind only
  have lower : (t^m)^3<p^3 := by grind only
  have hLower := lt_of_cube_lt (t^m) p (Preorder.le_of_lt tPow) (Preorder.le_of_lt p0) lower
  have d1 : 0<p-1 := by grind only
  have d2 : 0<3*p-1 := by grind only
  have pcalc := OrderedRing.mul_pos d1 d2
  have q0 := Preorder.lt_trans one qp
  have upper : (p-1)^3<(t^m)^3 := by
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at pe ⊢
    grind only
  have hUpper := lt_of_cube_lt (p-1) (t^m) (Preorder.le_of_lt d1) (Preorder.le_of_lt tPow) upper
  exact ⟨hLower,by grind only⟩

theorem cubic_u_window (t u : E) (tp : 0<t) (up : 0<u) (e : u^3-u=t^3) :
    t<u ∧ u<t+(3*t)⁻¹ := by
  have lower : t^3<u^3 := by grind only
  have lt := lt_of_cube_lt t u (Preorder.le_of_lt tp) (Preorder.le_of_lt up) lower
  have d : 0<u-t := by grind only
  have h := OrderedRing.mul_pos d (OrderedRing.mul_pos d d)
  have three : (0:E)<3 := by have o := OrderedRing.zero_lt_one (R:=E); grind only
  have pos := OrderedRing.mul_pos three tp
  have ht : (u-t)*(3*t)<1 := by
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at e
    have c : (u-t)*(3*t)*u<u := by grind only
    exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right up).mp
      (by simpa only [Semiring.one_mul] using c)
  have hh := (Field.IsOrdered.lt_mul_inv_iff_mul_lt (u-t) 1 pos).mpr ht
  rw [Semiring.one_mul] at hh
  exact ⟨lt,by grind only⟩

theorem root_modulus_window (t u v : E) (t1 : 1<t) (tu : t<u) (v0 : 0≤v)
    (hv : v=u∨v*v=u*u-1) : t-t⁻¹<v ∧ v≤u := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have tp := Preorder.lt_trans one t1
  have up := Preorder.lt_trans tp tu
  have inv := Field.mul_inv_cancel (Preorder.ne_of_gt tp)
  have it := Field.IsOrdered.inv_pos_iff.mpr tp
  have tt := OrderedRing.mul_lt_mul_of_pos_right t1 tp
  have small : t⁻¹<1 := by
    have c := (Field.IsOrdered.mul_inv_lt_iff_lt_mul 1 1 tp).mpr
      (by simpa only [Semiring.one_mul] using t1)
    simpa only [Semiring.one_mul] using c
  have tsub : 0<t-t⁻¹ := by grind only
  have u2 : t*t<u*u := by
    have a := OrderedRing.mul_lt_mul_of_pos_left tu tp
    have b := OrderedRing.mul_lt_mul_of_pos_right tu up
    exact Preorder.lt_trans a b
  rcases hv with rfl|eq
  · exact ⟨by grind only,IsPreorder.le_refl _⟩
  · have cut : (t-t⁻¹)*(t-t⁻¹)<v*v := by
      have v := OrderedRing.mul_lt_mul_of_pos_right small it
      grind only
    have lo : t-t⁻¹<v := by
      by_cases hv : t-t⁻¹<v
      · exact hv
      · have h : v≤t-t⁻¹ := by grind only
        have a := OrderedRing.mul_le_mul_of_nonneg_right h v0
        have b := OrderedRing.mul_le_mul_of_nonneg_left h (Preorder.le_of_lt tsub)
        exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le cut (IsPreorder.le_trans _ _ _ a b)))
    have hi : v≤u := by
      by_cases hv : v≤u
      · exact hv
      · have h : u<v := by grind only
        have a := OrderedRing.mul_lt_mul_of_pos_left h up
        have b := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt h) v0
        have c := Preorder.lt_of_lt_of_le a b
        grind only
    exact ⟨lo,hi⟩

/-- The real correction is especially small because p is the first integer
    above the real cubic-root scale t^m, not a coarse multiple of it. -/
theorem real_correction_bound (log : E→E) (h : LogLaws log) (p q t : E) (m : Nat)
    (_t1 : 1<t) (_pt : t^m<p) (pt' : p<t^m+1) (tpow : 1<t^m)
    (tlarge : (2:E)<t*t^m) (qp : 0<q) (pq : q<p) (eqn : p^3-p=(t^m)^3-q) :
    0≤log (p^3*((t^m)^3)⁻¹) ∧ log (p^3*((t^m)^3)⁻¹)<t*(t^m)⁻¹ := by
  let P := t^m
  have one := OrderedRing.zero_lt_one (R:=E)
  have P0 : 0<P := Preorder.lt_trans one tpow
  have P3 := pow_pos_explicit P P0 3
  have i := Field.mul_inv_cancel (Preorder.ne_of_gt P3)
  have ip := Field.mul_inv_cancel (Preorder.ne_of_gt P0)
  have zpos := Field.IsOrdered.inv_pos_iff.mpr P3
  have an : 0<(p-q)*((P^3)⁻¹) := OrderedRing.mul_pos (by grind only) zpos
  have rel : p^3*((P^3)⁻¹)=1+(p-q)*((P^3)⁻¹) := by
    have e : p^3=P^3+(p-q) := by change p^3-p=P^3-q at eqn; grind only
    rw [e,Semiring.right_distrib,i]
  have low : (1:E)<p^3*((P^3)⁻¹) := by rw [rel]; grind only
  have a := h.monotone _ _ one (Preorder.le_of_lt low)
  rw [h.one] at a
  have b := h.sub_one_upper _ (Preorder.lt_trans one low)
  rw [rel] at b
  have pB : p-q<2*P := by
    change p<P+1 at pt'
    change 1<P at tpow
    grind only
  have cc := OrderedRing.mul_lt_mul_of_pos_right pB zpos
  have d : 2*P*((P^3)⁻¹)<t*P⁻¹ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right P3).mp
    have ll : 2*P*((P^3)⁻¹)*(P^3)=2*P := by
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt P3),Semiring.mul_one]
    have jl : t*P⁻¹*(P^3)=(t*P)*P := by
      simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
      grind only
    rw [ll,jl]
    exact OrderedRing.mul_lt_mul_of_pos_right tlarge P0
  have b' : log (1+(p-q)*((P^3)⁻¹))≤(p-q)*((P^3)⁻¹) := by grind only
  rw [←rel] at b'
  exact ⟨a,Preorder.lt_trans (Preorder.lt_of_le_of_lt b' cc) d⟩

#print axioms cube_increasing
#print axioms lt_of_cube_lt
#print axioms cube_pow
#print axioms cubic_p_window
#print axioms cubic_u_window
#print axioms root_modulus_window
#print axioms real_correction_bound
end CubicRootAndPowerBounds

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

namespace CubicFiniteMagnitude
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast
variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]
structure Magnitude (mag : F→E) : Prop where
  zero : mag 0=0
  one : mag 1=1
  nonnegative : ∀ z,0≤mag z
  sum_le : ∀ z w,mag (z+w)≤mag z+mag w
  multiply : ∀ z w,mag (z*w)=mag z*mag w
  inverse : ∀ z,mag z⁻¹=(mag z)⁻¹
  naturals : ∀ n : Nat,mag (n:F)=(n:E)

end CubicFiniteMagnitude

namespace CubicMagnitudeLimit
open CubicFiniteMagnitude
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast
variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]
theorem mag_neg (mag : F→E) (hm : Magnitude mag) (x : F) : mag (-x)=mag x := by
  have m := hm.multiply (-1) (-1)
  have e : (-1:F)*(-1)=1 := by grind only
  rw [e,hm.one] at m
  have p := hm.nonnegative (-1)
  have h1 := OrderedRing.zero_lt_one (R:=E)
  have nz : mag (-1)+1≠0 := by grind only
  have eq := Field.mul_inv_cancel nz
  have c : mag (-1)=1 := by grind only
  have t : -x=(-1:F)*x := by grind only
  rw [t,hm.multiply,c,Semiring.one_mul]

end CubicMagnitudeLimit

namespace CubicOrderCore
structure C where
  a : Int
  b : Int
  c : Int

def scalar (n : Int) : C := ⟨n, 0, 0⟩

def add (z w : C) : C := ⟨z.a + w.a, z.b + w.b, z.c + w.c⟩

def sub (z w : C) : C := ⟨z.a - w.a, z.b - w.b, z.c - w.c⟩

def mul (q : Int) (z w : C) : C :=
  ⟨z.a*w.a - q*(z.b*w.c + z.c*w.b),
   z.a*w.b + z.b*w.a + z.b*w.c + z.c*w.b - q*z.c*w.c,
   z.a*w.c + z.b*w.b + z.c*w.a + z.c*w.c⟩

def norm (q : Int) (z : C) : Int :=
  z.a * ((z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b)
  + q*z.c*(z.b*(z.a+z.c) - (z.b-q*z.c)*z.c)
  - q*z.b*(z.b*z.b - (z.a+z.c)*z.c)

theorem eq_fields {x y : C} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) :
    x=y := by
  cases x
  cases y
  congr <;> assumption

theorem norm_mul (q : Int) (x y : C) :
    norm q (mul q x y) = norm q x * norm q y := by
  simp only [norm,mul]
  grind

section ConjugateBridge

variable {F : Type} [Lean.Grind.CommRing F]
attribute [local instance] Lean.Grind.Ring.intCast

def evalAt (a b c x : F) : F := a+b*x+c*x*x

def symmNorm (a b c s1 s2 s3 : F) : F :=
  a*a*a
  +a*a*(b*s1+c*(s1*s1-2*s2))
  +a*(b*b*s2+b*c*(s1*s2-3*s3)+c*c*(s2*s2-2*s1*s3))
  +s3*(b*b*b+b*b*c*s1+b*c*c*s2+c*c*c*s3)

theorem product_eval_symmetric (a b c x y z : F) :
    evalAt a b c x * evalAt a b c y * evalAt a b c z =
      symmNorm a b c (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  unfold evalAt symmNorm
  grind only

def normFormula (q a b c : F) : F :=
  a*((a+c)*(a+c)-(b-q*c)*b)
  +q*c*(b*(a+c)-(b-q*c)*c)
  -q*b*(b*b-(a+c)*c)

theorem product_eval_cubic (q a b c x y z : F)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -q) :
    evalAt a b c x * evalAt a b c y * evalAt a b c z = normFormula q a b c := by
  rw [product_eval_symmetric,h1,h2,h3]
  unfold symmNorm normFormula
  grind only

theorem eval_mul_generic (q a b c d e f x : F) (h : x*x*x-x+q=0) :
    evalAt (a*d-q*(b*f+c*e)) (a*e+b*d+b*f+c*e-q*c*f)
      (a*f+b*e+c*d+c*f) x = evalAt a b c x * evalAt d e f x := by
  have G :
      evalAt (a*d-q*(b*f+c*e)) (a*e+b*d+b*f+c*e-q*c*f)
        (a*f+b*e+c*d+c*f) x - evalAt a b c x * evalAt d e f x
        = -(b*f+c*e+c*f*x)*(x*x*x-x+q) := by unfold evalAt; grind only
  rw [h,Lean.Grind.Semiring.mul_zero] at G
  grind only

def evalInt (z : C) (x : F) : F :=
  evalAt (z.a:F) (z.b:F) (z.c:F) x

theorem evalInt_mul (q : Int) (z w : C) (x : F) (h : x*x*x-x+(q:F)=0) :
    evalInt (mul q z w) x=evalInt z x * evalInt w x := by
  simp only [evalInt,mul,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_add]
  exact eval_mul_generic _ _ _ _ _ _ _ _ h

theorem evalInt_norm (q : Int) (a : C) (x y z : F)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F)) :
    evalInt a x * evalInt a y * evalInt a z = (norm q a : F) := by
  simp only [evalInt,norm,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_add]
  exact product_eval_cubic _ _ _ _ _ _ _ h1 h2 h3

end ConjugateBridge
end CubicOrderCore

namespace CubicScalarEmbedding
open Lean.Grind CubicOrderCore
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {E F : Type} [Field E] [Field F]
structure Embedding (φ : E→F) : Prop where
  inj : Function.Injective φ
  zero : φ 0=0
  one : φ 1=1
  add : ∀ a b,φ (a+b)=φ a+φ b
  mul : ∀ a b,φ (a*b)=φ a*φ b
  sub : ∀ a b,φ (a-b)=φ a-φ b
  nat : ∀ n : Nat,φ (n:E)=(n:F)
  int : ∀ n : Int,φ (n:E)=(n:F)

theorem map_evalInt (φ : E→F) (hf : Embedding φ) (C : C) (x : E) :
    φ (evalInt C x)=evalInt C (φ x) := by
  simp only [evalInt,evalAt,hf.add,hf.mul,hf.int]

end CubicScalarEmbedding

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

namespace CubicOrderCore
def pow (q : Int) (z : C) : Nat → C
  | 0 => scalar 1
  | n+1 => mul q z (pow q z n)

section FieldBridge
variable {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Ring.intCast
theorem evalInt_scalar (a : Int) (x : F) : evalInt (scalar a) x=(a:F) := by
  simp only [evalInt,evalAt,scalar,Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]

theorem evalInt_pow (q : Int) (z : C) (x : F) (hx : x*x*x-x+(q:F)=0) (n : Nat) :
    evalInt (pow q z n) x=(evalInt z x)^n := by
  induction n with
  | zero => simp only [pow,evalInt_scalar,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero]
  | succ n ih =>
    rw [pow,evalInt_mul q _ _ _ hx,ih,Lean.Grind.Semiring.pow_succ]
    grind only

end FieldBridge
end CubicOrderCore

namespace CubicConcreteLogAlgebra
open Lean.Grind
variable {F : Type} [Field F]
def smallEll (log : F→F) (s x : F) : F :=
  2*log (1-s*x⁻¹)-log (1+s*x⁻¹)

def smallLambda (log : F→F) (p x correction : F) : F :=
  3*log (1-x*p⁻¹)+correction

end CubicConcreteLogAlgebra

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

namespace CubicCardano750
open Lean.Grind Std CubicLogFactorial CubicRootAndPowerBounds
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- Only elementary positive real radicals are needed, not an IVT
    or an algebraic-number-field construction. -/
structure RealRadicals : Prop where
  sqrt : ∀ x : E,0≤x→∃ a : E,0≤a∧a*a=x
  cbrt : ∀ x : E,0≤x→∃ a : E,0≤a∧a*a*a=x

theorem cardano_positive (rad : RealRadicals (E:=E)) (q : E) (q1 : 1≤q) :
    ∃ u : E,0<u∧u*u*u-u=q := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have Q0 := Preorder.lt_of_lt_of_le one q1
  have two : (0:E)<2 := by grind only
  have three : (0:E)<3 := by grind only
  have d27 : (0:E)<27 := by grind only
  have p2 := Field.IsOrdered.inv_pos_iff.mpr two
  have i2 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have i27 := Field.mul_inv_cancel (Preorder.ne_of_gt d27)
  have q2 := OrderedRing.mul_le_mul_of_nonneg_right q1 (Preorder.le_of_lt Q0)
  rw [Semiring.one_mul] at q2
  let D : E := q*q-4*(27:E)⁻¹
  have D0 : 0<D := by unfold D; grind only
  obtain ⟨d,d0,de⟩ := rad.sqrt D (Preorder.le_of_lt D0)
  let A := (q+d)*(2:E)⁻¹
  let B := (q-d)*(2:E)⁻¹
  have ap : 0<A := by unfold A; exact OrderedRing.mul_pos (by grind only) p2
  obtain ⟨a,a0,ae⟩ := rad.cbrt A (Preorder.le_of_lt ap)
  have aPos : 0<a := by
    by_cases z : a=0
    · rw [z,Semiring.zero_mul,Semiring.zero_mul] at ae
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ae] at ap))
    · grind only
  let denominator := 3*a
  let b := denominator⁻¹
  have den0 : 0<denominator := OrderedRing.mul_pos three aPos
  have b0 : 0<b := Field.IsOrdered.inv_pos_iff.mpr den0
  have i := Field.mul_inv_cancel (Preorder.ne_of_gt den0)
  have i' := Field.inv_mul_cancel (Preorder.ne_of_gt den0)
  have eqAB : A*B=(27:E)⁻¹ := by unfold A B D at *; grind only
  have denB : (denominator*denominator*denominator)*B=1 := by
    have pp : (denominator*denominator*denominator)*B=(27:E)*(A*B) := by
      unfold denominator
      rw [←ae]
      grind only
    rwa [pp,eqAB] 
  have denb : (denominator*denominator*denominator)*(b*b*b)=1 := by
    calc
      _ = (denominator*b)*(denominator*b)*(denominator*b) := by grind only
      _ = 1 := by
        change (denominator*denominator⁻¹)*(denominator*denominator⁻¹)*(denominator*denominator⁻¹)=1
        simp only [i,Semiring.mul_one]
  have bCube : b*b*b=B := by
    have n := Preorder.ne_of_gt (OrderedRing.mul_pos (OrderedRing.mul_pos den0 den0) den0)
    have p := Field.inv_mul_cancel n
    have e := denb.trans denB.symm
    grind only
  have e : (3:E)*a*b=1 := i
  have c : A+B=q := by unfold A B; grind only
  let u := a+b
  have u0 : 0<u := by unfold u; grind only
  refine ⟨u,u0,?_⟩
  have uu : u*u*u-u=a*a*a+b*b*b+(3*a*b-1)*(a+b) := by unfold u; grind only
  rw [uu,ae,bCube,e,c]
  grind only

theorem obtain_positive_scales (rad : RealRadicals (E:=E)) (q : E) (q750 : (750:E)^3≤q) :
    ∃ t u v : E, (750:E)≤t ∧ t<u ∧ 0<v ∧ t^3=q ∧ u*u*u-u=q ∧ v*v=3*u*u-4 := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have q1 : (1:E)≤q := by
    have e : (1:E)≤(750:E)^3 := by
      simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
      grind only
    exact IsPreorder.le_trans _ _ _ e q750
  have q0 := Preorder.lt_of_lt_of_le one q1
  obtain ⟨t,t0,te⟩ := rad.cbrt q (Preorder.le_of_lt q0)
  obtain ⟨u,u0,ue⟩ := cardano_positive rad q q1
  have t3 : t^3=q := by simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using te
  have th : (750:E)≤t := by
    by_cases tf : (750:E)≤t
    · exact tf
    · have e : t<750 := by grind only
      have s := cube_increasing t 750 t0 (by grind only) e
      rw [t3] at s
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt q750 s))
  have tPos : 0<t := Preorder.lt_of_lt_of_le (by grind only) th
  have eu : u^3-u=t^3 := by simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,t3] using ue
  have ut := (cubic_u_window t u tPos u0 eu).1
  have u2 : (2:E)<u := Preorder.lt_of_lt_of_le (by grind only) (Preorder.le_of_lt
    (Preorder.lt_of_le_of_lt th ut))
  have big := OrderedRing.mul_lt_mul_of_pos_right u2 u0
  have V0 : 0<3*u*u-4 := by grind only
  obtain ⟨v,v0,ve⟩ := rad.sqrt (3*u*u-4) (Preorder.le_of_lt V0)
  have vv : 0<v := by
    by_cases r : v=0
    · rw [r,Semiring.zero_mul] at ve
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ve] at V0))
    · grind only
  exact ⟨t,u,v,th,ut,vv,t3,ue,ve⟩

#print axioms cardano_positive
#print axioms obtain_positive_scales

end CubicCardano750

namespace CubicOrderCore
open Lean.Grind
variable {F : Type} [Field F]
theorem explicit_cubic_symmetric (q u v w : F)
    (hc : u*u*u-u=q) (hs : v+w=u) (hp : v*w=u*u-1) :
    (-u)+v+w=0 ∧ (-u)*v+(-u)*w+v*w= -1 ∧ (-u)*v*w= -q := by
  grind only

end CubicOrderCore

namespace CubicScalarEmbedding
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E F : Type} [Field E] [Field F]
theorem map_inverse (φ : E→F) (hf : Embedding φ) (x : E) : φ x⁻¹=(φ x)⁻¹ := by
  by_cases x0 : x=0
  · rw [x0,Field.inv_zero,hf.zero,Field.inv_zero]
  · have b : φ x≠0 := fun e=>x0 (hf.inj (e.trans hf.zero.symm))
    have e := congrArg φ (Field.mul_inv_cancel x0)
    rw [hf.mul,hf.one] at e
    have p := Field.mul_inv_cancel b
    grind only

theorem map_neg (φ : E→F) (hf : Embedding φ) (x : E) : φ (-x)= -(φ x) := by
  have e : -x=0-x := by grind only
  rw [e,hf.sub,hf.zero]
  grind only

end CubicScalarEmbedding

namespace CubicSpecificRoots
open Lean.Grind Std CubicOrderCore
attribute [local instance] Lean.Grind.Semiring.natCast
variable {F : Type} [Field F]
def upperRoot (u v I : F) : F := (u+I*v)*(2:F)⁻¹
def lowerRoot (u v I : F) : F := (u-I*v)*(2:F)⁻¹

theorem split_pair (u v I : F) (two : (2:F)≠0) (hI : I*I= -1) (hv : v*v=3*u*u-4) :
    upperRoot u v I+lowerRoot u v I=u ∧ upperRoot u v I*lowerRoot u v I=u*u-1 := by
  have I2 := Field.mul_inv_cancel two
  constructor
  · unfold upperRoot lowerRoot
    grind only
  · unfold upperRoot lowerRoot
    have inv4 : (4:F)*((2:F)⁻¹*(2:F)⁻¹)=1 := by grind only
    grind only

theorem vieta_implies_root (q x y z : F) (h1 : x+y+z=0)
    (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -q) :
    x*x*x-x+q=0 ∧ y*y*y-y+q=0 ∧ z*z*z-z+q=0 := by
  have e (t : F) : (t-x)*(t-y)*(t-z)=t*t*t-t+q := by grind only
  constructor
  · have h := e x
    have d : x-x=0 := by grind only
    rw [d,Semiring.zero_mul,Semiring.zero_mul] at h
    exact h.symm
  · constructor
    · have h := e y
      have d : y-y=0 := by grind only
      rw [d,Semiring.mul_zero,Semiring.zero_mul] at h
      exact h.symm
    · have h := e z
      have d : z-z=0 := by grind only
      rw [d,Semiring.mul_zero] at h
      exact h.symm

theorem actual_cubic_split (q u v I : F)
    (two : (2:F)≠0) (hI : I*I= -1) (hC : u*u*u-u=q) (hv : v*v=3*u*u-4) :
    let x := -u
    let y := upperRoot u v I
    let z := lowerRoot u v I
    x+y+z=0 ∧ x*y+x*z+y*z= -1 ∧ x*y*z= -q ∧
    x*x*x-x+q=0 ∧ y*y*y-y+q=0 ∧ z*z*z-z+q=0 := by
  obtain ⟨s,p⟩ := split_pair u v I two hI hv
  obtain ⟨a,b,c⟩ := explicit_cubic_symmetric q u _ _ hC s p
  exact ⟨a,b,c,vieta_implies_root q _ _ _ a b c⟩

end CubicSpecificRoots

namespace CubicActualConjugates750
open Lean.Grind Std CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude CubicMagnitudeLimit CubicSpecificRoots
  CubicCardano750
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E F : Type} [Field E] [Field F] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- The interface needed from the ordinary complex field, restricted to
    real scalars, complex conjugation, and the standard norm square. -/
structure ComplexOps (φ : E→F) (conj : F→F) (mag : F→E) (J : F) : Prop where
  iSquare : J*J= -1
  iConj : conj J= -J
  realConj : ∀ x,conj (φ x)=φ x
  conj_add : ∀ a b,conj (a+b)=conj a+conj b
  conj_mul : ∀ a b,conj (a*b)=conj a*conj b
  conj_inv : ∀ a,conj a⁻¹=(conj a)⁻¹
  norm_conj : ∀ a,mag (conj a)=mag a
  multiply_conj : ∀ a,a*conj a=φ (mag a*mag a)
  real_positive_mag : ∀ x,0≤x→mag (φ x)=x

theorem cast_two_embedding (φ : E→F) (hf : Embedding φ) : φ (2:E)=(2:F) := by
  simpa only [Semiring.natCast_eq_ofNat] using hf.nat 2

theorem cast_three_embedding (φ : E→F) (hf : Embedding φ) : φ (3:E)=(3:F) := by
  simpa only [Semiring.natCast_eq_ofNat] using hf.nat 3

theorem cast_four_embedding (φ : E→F) (hf : Embedding φ) : φ (4:E)=(4:F) := by
  simpa only [Semiring.natCast_eq_ofNat] using hf.nat 4

theorem complex_two_nonzero (φ : E→F) (hf : Embedding φ) : (2:F)≠0 := by
  intro e
  rw [←cast_two_embedding φ hf,←hf.zero] at e
  have f := hf.inj e
  have one := OrderedRing.zero_lt_one (R:=E)
  grind only

theorem conj_eval_int (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (J : F)
    (cx : ComplexOps φ conj mag J) (A : C) (z : F) :
    conj (evalInt A z)=evalInt A (conj z) := by
  have cast (n : Int) : conj (n:F)=(n:F) := by
    rw [←hf.int n,cx.realConj]
  simp only [evalInt,evalAt,cx.conj_add,cx.conj_mul,cast]

theorem conj_actual_upper (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (J : F)
    (cx : ComplexOps φ conj mag J) (u v : E) :
    conj (upperRoot (φ u) (φ v) J)=lowerRoot (φ u) (φ v) J := by
  have c2 : conj (2:F)=2 := by rw [←cast_two_embedding φ hf,cx.realConj]
  simp only [upperRoot,lowerRoot,cx.conj_mul,cx.conj_add,cx.conj_inv,cx.realConj,cx.iConj,c2]
  grind only

structure CubicRoots (q : Nat) (φ : E→F) (mag : F→E) where
  t : E
  u : E
  x : F
  y : F
  z : F
  tmin : (750:E)≤t
  tl : t<u
  tCube : t^3=(q:E)
  uCubic : u*u*u-u=(q:E)
  anchored : x=φ (-u)
  v1 : x+y+z=0
  v2 : x*y+x*z+y*z= -1
  v3 : x*y*z= -(q:F)
  rx : x*x*x-x+(q:F)=0
  ry : y*y*y-y+(q:F)=0
  rz : z*z*z-z+(q:F)=0
  mag_real_root : mag x=u
  mag_upper2 : mag y*mag y=u*u-1
  mag_lower2 : mag z*mag z=u*u-1
  pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y))

/-- A real radical existence interface and ordinary complex operations
    actually construct the entire conjugate packet, including the
    common norm identity for every cubic order element. -/
theorem construct_cubic_packet (rad : RealRadicals (E:=E)) (q : Nat) (q750 : (750:E)^3≤(q:E))
    (φ : E→F) (hf : Embedding φ) (conj : F→F) (mag : F→E) (hm : Magnitude mag) (J : F)
    (cx : ComplexOps φ conj mag J) : Nonempty (CubicRoots q φ mag) := by
  obtain ⟨t,u,v,t750,tu,v0,tEq,uEq,vEq⟩ := obtain_positive_scales rad (q:E) q750
  let x := φ (-u)
  let y := upperRoot (φ u) (φ v) J
  let z := lowerRoot (φ u) (φ v) J
  have hU := congrArg φ uEq
  rw [hf.sub,hf.mul,hf.mul,hf.nat] at hU
  have hV := congrArg φ vEq
  rw [hf.mul,hf.sub,hf.mul,hf.mul,cast_three_embedding φ hf,cast_four_embedding φ hf] at hV
  have r := actual_cubic_split (q:F) (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hU hV
  rw [←map_neg φ hf] at r
  change x+y+z=0 ∧ x*y+x*z+y*z= -1 ∧ x*y*z= -(q:F) ∧
    x*x*x-x+(q:F)=0 ∧ y*y*y-y+(q:F)=0 ∧ z*z*z-z+(q:F)=0 at r
  obtain ⟨v1,v2,v3,rx,ry,rz⟩ := r
  have u0 : 0<u := by
    have one := OrderedRing.zero_lt_one (R:=E)
    grind only
  have mReal : mag x=u := by
    unfold x
    rw [map_neg φ hf,mag_neg mag hm,cx.real_positive_mag _ (Preorder.le_of_lt u0)]
  have cy : conj y=z := conj_actual_upper φ hf conj mag J cx u v
  have yz : y*z=φ (u*u-1) := by
    rw [hf.sub,hf.mul,hf.one]
    exact (split_pair (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hV).2
  have mY : mag y*mag y=u*u-1 := by
    have p := cx.multiply_conj y
    rw [cy,yz] at p
    exact (hf.inj p).symm
  have mZ : mag z*mag z=u*u-1 := by
    rw [←cy,cx.norm_conj,mY]
  refine ⟨⟨t,u,x,y,z,t750,tu,tEq,uEq,rfl,v1,v2,v3,rx,ry,rz,mReal,mY,mZ,?_⟩⟩
  intro A
  have h : conj (evalInt A y)=evalInt A z := by rw [conj_eval_int φ hf conj mag J cx,cy]
  have p := cx.multiply_conj (evalInt A y)
  rwa [h] at p

#print axioms cast_two_embedding
#print axioms cast_three_embedding
#print axioms cast_four_embedding
#print axioms complex_two_nonzero
#print axioms conj_eval_int
#print axioms conj_actual_upper
#print axioms construct_cubic_packet

end CubicActualConjugates750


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
