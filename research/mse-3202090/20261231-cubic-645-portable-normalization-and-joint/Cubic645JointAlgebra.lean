import Init

namespace Cubic645JointAlgebra
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

structure ExpLaws (exp ln : F→F) : Prop where
  exp_zero : exp 0 = 1
  exp_add : ∀ x y, exp (x+y)=exp x*exp y
  exp_positive : ∀ x,0<exp x
  exp_order : ∀ {x y}, x≤y→exp x≤exp y
  exp_ln : ∀ x,0<x→exp (ln x)=x

private theorem pow_nonneg (x : F) (hx : 0≤x) (k : Nat) : 0≤x^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; grind only
  | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hx

private theorem zero_pow (k : Nat) (h : k≠0) : (0:F)^k=0 := by
  cases k with
  | zero => exact (h rfl).elim
  | succ k => rw [Semiring.pow_succ,Semiring.mul_zero]

private theorem exp_nat_mul {exp ln : F→F} (L : ExpLaws exp ln) (a : F) (k : Nat) :
    exp ((k:F)*a)=(exp a)^k := by
  induction k with
  | zero => rw [Semiring.natCast_zero,Semiring.zero_mul,L.exp_zero,Semiring.pow_zero]
  | succ k ih =>
    rw [Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul,L.exp_add,ih,Semiring.pow_succ]

theorem point_joint_factor {exp ln : F→F} (L : ExpLaws exp ln)
    (K k : Nat) (a h v τ I w A C : F)
    (Kp : 0<K) (hp : 0≤h) (vp : 0≤v) (tp : 0≤τ) (wp : 0≤w)
    (scale : a*h≤((K:F)*(2:F)⁻¹)*A)
    (potential : (v=0→k=0) → 2*((k:F)*(K:F)⁻¹)*ln v+A*τ*v-C*v^2≤I) :
    ((h*v)^k*w)*exp (a*h*τ*v) ≤ (h^k*w)*exp (((K:F)*(2:F)⁻¹)*(I+C*v^2)) := by
  let D : F := (K:F)*(2:F)⁻¹
  change ((h*v)^k*w)*exp (a*h*τ*v) ≤ (h^k*w)*exp (D*(I+C*v^2))
  have basep : 0≤h^k*w := OrderedRing.mul_nonneg (pow_nonneg h hp k) wp
  by_cases bad : v=0 ∧ k≠0
  · rw [bad.1,Semiring.mul_zero,zero_pow k bad.2,Semiring.zero_mul,Semiring.zero_mul]
    exact OrderedRing.mul_nonneg basep (Preorder.le_of_lt (L.exp_positive _))
  · have no : v=0→k=0 := by
      intro ev
      by_cases ek : k=0
      · exact ek
      · exact (bad ⟨ev,ek⟩).elim
    have pv : v^k=exp ((k:F)*ln v) := by
      by_cases ev : v=0
      · rw [no ev,Semiring.pow_zero,Semiring.natCast_zero,Semiring.zero_mul,L.exp_zero]
      · have pp : 0<v := by grind only
        rw [exp_nat_mul L,L.exp_ln v pp]
    have kp := OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 K Kp
    rw [Semiring.natCast_zero] at kp
    have Dp : 0<D := OrderedRing.mul_pos kp
      (Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0:F)<2))
    have kcancel := Field.inv_mul_cancel (Preorder.ne_of_gt kp)
    have twocancel := Field.inv_mul_cancel (by grind only : (2:F)≠0)
    have e : D*(2*((k:F)*(K:F)⁻¹))=(k:F) := by
      dsimp only [D]
      grind only
    have B := OrderedRing.mul_le_mul_of_nonneg_left (potential no) (Preorder.le_of_lt Dp)
    have cost := OrderedRing.mul_le_mul_of_nonneg_right
      (OrderedRing.mul_le_mul_of_nonneg_right scale tp) vp
    change a*h*τ*v≤D*A*τ*v at cost
    have distrib :
        D*(2*((k:F)*(K:F)⁻¹)*ln v+A*τ*v-C*v^2) =
          (k:F)*ln v+D*A*τ*v-D*C*v^2 := by
      calc
        _ = (D*(2*((k:F)*(K:F)⁻¹)))*ln v+D*A*τ*v-D*C*v^2 := by grind only
        _ = _ := by rw [e]
    rw [distrib] at B
    have m := OrderedAdd.add_le_add B (IsPreorder.le_refl (D*C*v^2))
    have ml : ((k:F)*ln v+D*A*τ*v-D*C*v^2)+(D*C*v^2)=(k:F)*ln v+D*A*τ*v := by grind only
    have mr : D*I+(D*C*v^2)=D*(I+C*v^2) := by grind only
    rw [ml,mr] at m
    have m' := OrderedAdd.add_le_add (IsPreorder.le_refl ((k:F)*ln v)) cost
    have bound := IsPreorder.le_trans _ _ _ m' m
    calc
      _ = (h^k*w)*exp ((k:F)*ln v+a*h*τ*v) := by
        rw [CommSemiring.mul_pow,pv,L.exp_add]
        grind only
      _ ≤ _ := OrderedRing.mul_le_mul_of_nonneg_left (L.exp_order bound) basep

private theorem product_nonneg {T : Type} (xs : List T) (f : T→F)
    (h : ∀ i,0≤f i) : 0≤(xs.map f).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil]; grind only
  | cons i is ih =>
    simp only [List.map_cons,List.prod_cons]
    exact OrderedRing.mul_nonneg (h i) ih

private theorem product_compare {T : Type} (xs : List T) (f g : T→F)
    (hf : ∀ i,0≤f i) (hfg : ∀ i,f i≤g i) : (xs.map f).prod≤(xs.map g).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil]; exact IsPreorder.le_refl _
  | cons i is ih =>
    simp only [List.map_cons,List.prod_cons]
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (hfg i) (product_nonneg is f hf)
    have hg : 0≤g i := IsPreorder.le_trans _ _ _ (hf i) (hfg i)
    exact IsPreorder.le_trans _ _ _ h₁ (OrderedRing.mul_le_mul_of_nonneg_left ih hg)

private theorem product_split {T : Type} (xs : List T) (f g : T→F) :
    (xs.map (fun i=>f i*g i)).prod=(xs.map f).prod*(xs.map g).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,Semiring.one_mul]
  | cons i is ih => simp only [List.map_cons,List.prod_cons,ih]; grind only

private theorem exp_sum {T : Type} {exp ln : F→F} (L : ExpLaws exp ln)
    (xs : List T) (f : T→F) : exp (xs.map f).sum=(xs.map (fun i=>exp (f i))).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,L.exp_zero]
  | cons i is ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,L.exp_add,ih]

theorem joint_of_products {T : Type} {exp ln : F→F} (L : ExpLaws exp ln)
    (xs : List T) (f g E B : T→F) (arg cap : F)
    (fp : ∀ i,0≤f i)
    (prof : ∀ i, f i*exp (E i)≤g i*exp (B i))
    (argbound : arg≤(xs.map E).sum)
    (capbound : (xs.map B).sum≤cap) :
    (xs.map f).prod*exp arg≤(xs.map g).prod*exp cap := by
  have f0 := product_nonneg xs f fp
  have g0 (i : T) : 0≤g i := by
    have h : 0≤f i*exp (E i) := OrderedRing.mul_nonneg (fp i)
      (Preorder.le_of_lt (L.exp_positive _))
    have j := IsPreorder.le_trans _ _ _ h (prof i)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (L.exp_positive (B i))).mp
    rw [Semiring.zero_mul]
    exact j
  calc
    _ ≤ (xs.map f).prod*exp (xs.map E).sum :=
      OrderedRing.mul_le_mul_of_nonneg_left (L.exp_order argbound) f0
    _ = (xs.map (fun i=>f i*exp (E i))).prod := by rw [exp_sum L,product_split]
    _ ≤ (xs.map (fun i=>g i*exp (B i))).prod := product_compare xs _ _
      (fun i=>OrderedRing.mul_nonneg (fp i) (Preorder.le_of_lt (L.exp_positive _))) prof
    _ = (xs.map g).prod*exp (xs.map B).sum := by rw [exp_sum L,product_split]
    _ ≤ _ := OrderedRing.mul_le_mul_of_nonneg_left (L.exp_order capbound) (product_nonneg xs g g0)

#print axioms point_joint_factor
#print axioms joint_of_products
end Cubic645JointAlgebra
