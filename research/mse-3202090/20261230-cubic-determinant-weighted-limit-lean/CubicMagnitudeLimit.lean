
namespace CubicMagnitudeLimit

open Lean.Grind Std CubicFiniteMagnitude
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E]
  [IsLinearOrder E] [OrderedRing E]

def Approaches (mag : F→E) (f : Nat→F) (x : F) : Prop :=
  ∀ ε : E,0<ε→∃ N : Nat,∀ n≥N,mag (f n-x)<ε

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

theorem mag_sub_reverse (mag : F→E) (hm : Magnitude mag) (x y : F) :
    mag (x-y)=mag (y-x) := by
  have z : x-y=-(y-x) := by grind only
  rw [z,mag_neg mag hm]

omit [LE E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem approaches_after_index_shift (mag : F→E) (f : Nat→F) (x : F) (P : Nat)
    (h : Approaches mag f x) : Approaches mag (CubicFactorialCauchy.shift P f) x := by
  intro ε he
  obtain ⟨T,hT⟩ := h ε he
  refine ⟨P+T,?_⟩
  intro n hn
  have p : P≤n := by omega
  simpa only [CubicFactorialCauchy.shift,p,if_true] using hT (n-P) (by omega)

omit [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem approaches_constant (mag : F→E) (hm : Magnitude mag) (x : F) :
    Approaches mag (fun _=>x) x := by
  intro ε he
  refine ⟨0,?_⟩
  intro n hn
  have t : x-x=0 := by grind only
  simpa only [t,hm.zero] using he

theorem approaches_add (mag : F→E) (hm : Magnitude mag) (f g : Nat→F) (x y : F)
    (hf : Approaches mag f x) (hg : Approaches mag g y) :
    Approaches mag (fun n=>f n+g n) (x+y) := by
  intro ε he
  have two : (0:E)<2 := by have h := OrderedRing.zero_lt_one (R:=E); grind only
  have u : (2:E)*2⁻¹=1 := Field.mul_inv_cancel (Preorder.ne_of_gt two)
  let d := ε*(2:E)⁻¹
  have d0 : 0<d := OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr two)
  have da : d+d=ε := by unfold d; grind only
  obtain ⟨A,hA⟩ := hf d d0
  obtain ⟨B,hB⟩ := hg d d0
  refine ⟨max A B,?_⟩
  intro n hn
  have fa := hA n (Nat.le_trans (Nat.le_max_left A B) hn)
  have gb := hB n (Nat.le_trans (Nat.le_max_right A B) hn)
  have r : f n+g n-(x+y)=(f n-x)+(g n-y) := by grind only
  rw [r,←da]
  exact Preorder.lt_of_le_of_lt (hm.sum_le _ _) (OrderedAdd.add_lt_add fa gb)

omit [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem perturbation_ball (mag : F→E) (hm : Magnitude mag) (x z : F) :
    mag z≤mag x+mag (z-x) := by
  have e : z=x+(z-x) := by grind only
  have h := hm.sum_le x (z-x)
  simpa only [←e] using h

theorem approaches_mul (mag : F→E) (hm : Magnitude mag) (f g : Nat→F) (x y : F)
    (hf : Approaches mag f x) (hg : Approaches mag g y) :
    Approaches mag (fun n=>f n*g n) (x*y) := by
  intro ε he
  have one := OrderedRing.zero_lt_one (R:=E)
  let B1 := 2+mag x
  let B2 := 1+mag y
  have b1 : 0<B1 := by
    have hx := hm.nonnegative x
    unfold B1
    grind only
  have b2 : 0<B2 := by
    have hy := hm.nonnegative y
    unfold B2
    grind only
  have b0 : 0<B1+B2 := by grind only
  have bli := Field.mul_inv_cancel (Preorder.ne_of_gt b0)
  let d := ε*(B1+B2)⁻¹
  have d0 : 0<d := OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr b0)
  have db : B1*d+B2*d=ε := by unfold d; grind only
  obtain ⟨T,hT⟩ := hf 1 one
  obtain ⟨U,hU⟩ := hf d d0
  obtain ⟨V,hV⟩ := hg d d0
  refine ⟨max T (max U V),?_⟩
  intro n hn
  have hb := hT n (by omega)
  have hu := hU n (by omega)
  have hv := hV n (by omega)
  have bx : mag (f n)≤B1 := by
    have u := perturbation_ball mag hm x (f n)
    unfold B1
    grind only
  have by' : mag y≤B2 := by unfold B2; grind only
  have e : f n*g n-x*y=f n*(g n-y)+(f n-x)*y := by grind only
  have a := hm.sum_le (f n*(g n-y)) ((f n-x)*y)
  rw [hm.multiply,hm.multiply] at a
  have d1 := OrderedRing.mul_le_mul_of_nonneg_right bx (hm.nonnegative (g n-y))
  have d2 := OrderedRing.mul_le_mul_of_nonneg_left by' (hm.nonnegative (f n-x))
  have da1 := OrderedRing.mul_lt_mul_of_pos_left hv b1
  have da2 := OrderedRing.mul_lt_mul_of_pos_right hu b2
  rw [CommSemiring.mul_comm d B2] at da2
  rw [e,←db]
  exact Preorder.lt_of_le_of_lt
    (IsPreorder.le_trans _ _ _ a (OrderedAdd.add_le_add d1 d2)) (OrderedAdd.add_lt_add da1 da2)

theorem approaches_sum {I : Type} (mag : F→E) (hm : Magnitude mag) (xs : List I)
    (f : I→Nat→F) (x : I→F) (h : ∀ i∈xs,Approaches mag (f i) (x i)) :
    Approaches mag (fun n=>(xs.map (fun i=>f i n)).sum) (xs.map x).sum := by
  induction xs with
  | nil => exact approaches_constant mag hm 0
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact approaches_add mag hm (f a) _ (x a) _ (h a List.mem_cons_self)
      (ih (fun i hi=>h i (List.mem_cons_of_mem a hi)))

theorem norm_upper_of_approaches (mag : F→E) (hm : Magnitude mag) (f : Nat→F) (x : F)
    (lim : Approaches mag f x) (a M : E) (a0 : 0<a) (h : ∀ n,a*mag (f n)≤M) :
    a*mag x≤M := by
  apply Classical.byContradiction
  intro bad
  have gap : 0<a*mag x-M := by grind only
  let ε := (a*mag x-M)*a⁻¹
  have ε0 : 0<ε := OrderedRing.mul_pos gap (Field.IsOrdered.inv_pos_iff.mpr a0)
  have aε : a*ε=a*mag x-M := by
    unfold ε
    have c := Field.mul_inv_cancel (Preorder.ne_of_gt a0)
    grind only
  obtain ⟨T,hT⟩ := lim ε ε0
  have ht := hT T (Nat.le_refl _)
  have hx := perturbation_ball mag hm (f T) x
  rw [mag_sub_reverse mag hm x (f T)] at hx
  have ha := OrderedRing.mul_le_mul_of_nonneg_left hx (Preorder.le_of_lt a0)
  have he := OrderedRing.mul_lt_mul_of_pos_left ht a0
  have hT' := h T
  grind only

#print axioms mag_neg
#print axioms mag_sub_reverse
#print axioms approaches_after_index_shift
#print axioms approaches_constant
#print axioms approaches_add
#print axioms perturbation_ball
#print axioms approaches_mul
#print axioms approaches_sum
#print axioms norm_upper_of_approaches

end CubicMagnitudeLimit
