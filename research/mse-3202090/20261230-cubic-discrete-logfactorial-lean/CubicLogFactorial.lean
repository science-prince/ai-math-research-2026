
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
