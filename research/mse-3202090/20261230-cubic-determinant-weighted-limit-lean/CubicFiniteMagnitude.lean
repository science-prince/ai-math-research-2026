
namespace CubicFiniteMagnitude

open Lean.Grind Std CubicFactorialCauchy
open CubicDeterminantConstants (fac)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E]
  [IsLinearOrder E] [OrderedRing E]

structure Magnitude (mag : F→E) : Prop where
  zero : mag 0=0
  one : mag 1=1
  nonnegative : ∀ z,0≤mag z
  sum_le : ∀ z w,mag (z+w)≤mag z+mag w
  multiply : ∀ z w,mag (z*w)=mag z*mag w
  inverse : ∀ z,mag z⁻¹=(mag z)⁻¹
  naturals : ∀ n : Nat,mag (n:F)=(n:E)

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem magnitude_pow (mag : F→E) (hm : Magnitude mag) (z : F) (n : Nat) :
    mag (z^n)=(mag z)^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,hm.one]
  | succ n ih => simp only [Semiring.pow_succ,hm.multiply,ih]

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem magnitude_ecoef (mag : F→E) (hm : Magnitude mag) (z : F) (n : Nat) :
    mag (ecoef z n)=ecoef (mag z) n := by
  simp only [ecoef,hm.multiply,hm.inverse,hm.naturals,magnitude_pow mag hm]

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem magnitude_shift_ecoef (mag : F→E) (hm : Magnitude mag) (z : F) (k d : Nat) :
    mag (shift k (ecoef z) d)=shift k (ecoef (mag z)) d := by
  by_cases h : k≤d <;> simp only [shift,h,if_true,if_false,hm.zero,magnitude_ecoef mag hm]

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem magnitude_prod {I : Type} (mag : F→E) (hm : Magnitude mag)
    (xs : List I) (f : I→F) :
    mag ((xs.map f).prod)=(xs.map (fun i=>mag (f i))).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,hm.one]
  | cons a xs ih => simp only [List.map_cons,List.prod_cons,hm.multiply,ih]

omit [LawfulOrderLT E] in
theorem sum_order {I : Type} (s : List I) (f g : I→E) (h : ∀ x∈s,f x≤g x) :
    (s.map f).sum≤(s.map g).sum := by
  induction s with
  | nil => exact IsPreorder.le_refl _
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact OrderedAdd.add_le_add (h a List.mem_cons_self) (ih (fun x hx=>h x (List.mem_cons_of_mem a hx)))

omit [LawfulOrderLT E] in
theorem magnitude_sum {I : Type} (mag : F→E) (hm : Magnitude mag)
    (xs : List I) (f : I→F) :
    mag ((xs.map f).sum)≤(xs.map (fun i=>mag (f i))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,hm.zero]; exact IsPreorder.le_refl _
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact IsPreorder.le_trans _ _ _ (hm.sum_le _ _) (OrderedAdd.add_le_add (IsPreorder.le_refl _) ih)

theorem integer_power_mul {A : Type} [Field A] (x : A) (u v : Nat) :
    x^(u*v)=(x^u)^v := by
  induction v with
  | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
  | succ v ih => rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_succ]

theorem pow_le_of_one_lt (x : E) (hx : 1<x) (u v : Nat) (h : u≤v) : x^u≤x^v := by
  rcases Nat.lt_or_eq_of_le h with h|h
  · exact Preorder.le_of_lt (CubicOrderedAlgebra.powers_strict_inc x hx u v h)
  · subst v
    exact IsPreorder.le_refl _

def rectSum {A : Type} [Field A] (xs ys : List Nat) (f : Nat→Nat→A) : A :=
  (xs.map (fun d=>(ys.map (f d)).sum)).sum

omit [LawfulOrderLT E] in
theorem rect_sum_order (xs ys : List Nat) (f g : Nat→Nat→E)
    (h : ∀ d∈xs,∀ c∈ys,f d c≤g d c) :
    rectSum xs ys f≤rectSum xs ys g := by
  apply sum_order
  intro d hd
  exact sum_order ys _ _ (h d hd)

omit [LawfulOrderLT E] in
theorem magnitude_rect_sum (mag : F→E) (hm : Magnitude mag) (xs ys : List Nat)
    (f : Nat→Nat→F) :
    mag (rectSum xs ys f)≤rectSum xs ys (fun d c=>mag (f d c)) := by
  unfold rectSum
  apply IsPreorder.le_trans _ _ _ (magnitude_sum mag hm xs _)
  apply sum_order
  intro d hd
  exact magnitude_sum mag hm ys (f d)

theorem rect_sum_const_left {A : Type} [Field A] (xs ys : List Nat) (a : A)
    (f : Nat→Nat→A) :
    a*rectSum xs ys f=rectSum xs ys (fun d c=>a*f d c) := by
  simp only [rectSum,CubicDeterminantListLaws.sum_map_mul_left]

theorem rect_sum_exchange {A I : Type} [Field A] (xs ys : List Nat) (is : List I)
    (f : Nat→Nat→I→A) :
    rectSum xs ys (fun d c=>(is.map (f d c)).sum) =
      (is.map (fun i=>rectSum xs ys (fun d c=>f d c i))).sum := by
  unfold rectSum
  have e : (xs.map (fun d=>(ys.map (fun c=>(is.map (f d c)).sum)).sum)).sum =
      (xs.map (fun d=>(is.map (fun i=>(ys.map (fun c=>f d c i)).sum)).sum)).sum := by
    apply congrArg (fun p : List A=>p.sum)
    apply List.map_congr_left
    intro d hd
    exact CubicDeterminantListLaws.sum_exchange ys is (f d)
  rw [e,CubicDeterminantListLaws.sum_exchange]

/-- The single integer radius comparison: the exact finite weighted gap
    gives a lower radius factor for every nonzero weight. -/
theorem rect_norm_gap (mag : F→E) (hm : Magnitude mag) (xs ys : List Nat)
    (f : Nat→Nat→F) (w : Nat→Nat→Nat) (scale : E) (s1 : 1<scale) (H : Nat)
    (zero_low : ∀ d∈xs,∀ c∈ys,w d c<H→f d c=0) :
    scale^H*mag (rectSum xs ys f)≤
      rectSum xs ys (fun d c=>scale^(w d c)*mag (f d c)) := by
  have hs : 0≤scale^H :=
    Preorder.le_of_lt (CubicOrderedAlgebra.power_positive scale
      (Preorder.lt_trans OrderedRing.zero_lt_one s1) H)
  have h := OrderedRing.mul_le_mul_of_nonneg_left (magnitude_rect_sum mag hm xs ys f) hs
  rw [rect_sum_const_left] at h
  apply IsPreorder.le_trans _ _ _ h
  apply rect_sum_order
  intro d hd c hc
  by_cases low : w d c<H
  · simp only [zero_low d hd c hc low,hm.zero,Semiring.mul_zero]
    exact IsPreorder.le_refl _
  · exact OrderedRing.mul_le_mul_of_nonneg_right (pow_le_of_one_lt scale s1 H _ (by omega))
      (hm.nonnegative _)

#print axioms magnitude_pow
#print axioms magnitude_ecoef
#print axioms magnitude_shift_ecoef
#print axioms magnitude_prod
#print axioms sum_order
#print axioms magnitude_sum
#print axioms integer_power_mul
#print axioms pow_le_of_one_lt
#print axioms rect_sum_order
#print axioms magnitude_rect_sum
#print axioms rect_sum_const_left
#print axioms rect_sum_exchange
#print axioms rect_norm_gap

end CubicFiniteMagnitude
