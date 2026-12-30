
namespace CubicFieldBandProduct

open Lean.Grind Std CubicArchArgumentBridge CubicActualMajorant CubicExponentialCentering
attribute [local instance] Lean.Grind.Semiring.natCast

def startBand (a w : Nat) : Nat := max 2 ((20*a+w-1)/w)

theorem ceil_cross_iff (a w h : Nat) (hw : 0<w) :
    (20*a+w-1)/w≤h ↔ 20*a≤h*w := by
  have c := Nat.div_lt_iff_lt_mul (x:=20*a+w-1) (y:=h+1) hw
  rw [Nat.add_mul,Nat.one_mul] at c
  exact Iff.trans Nat.lt_succ_iff.symm (Iff.trans c (by omega))

theorem band_threshold (a w h : Nat) (hw : 0<w) (hh : 2≤h) :
    startBand a w≤h ↔ 20*a≤h*w := by
  unfold startBand
  rw [Nat.max_le,ceil_cross_iff a w h hw]
  simp only [hh,true_and]

theorem band_in_range (a w : Nat) (hw : 0<w) (ha : a≤w) :
    2≤startBand a w ∧ startBand a w≤20 := by
  exact ⟨Nat.le_max_left _ _,(band_threshold a w 20 hw (by decide)).mpr (Nat.mul_le_mul_left 20 ha)⟩

theorem band_cross_own (a w : Nat) (hw : 0<w) : 20*a≤startBand a w*w :=
  (band_threshold a w (startBand a w) hw (Nat.le_max_left _ _)).mp (Nat.le_refl _)


variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def ratio (d w : Nat) : E := (d:E)*(w:E)⁻¹
def price (h : Nat) : E := ratio h (h+1)
def tailEnergy (j : Nat) : E :=
  ((List.range' j (20-j)).map (fun h=>((h+1:Nat):E)⁻¹)).sum

theorem nat_pos {n : Nat} (hn : 0<n) : (0:E)<(n:E) := by
  have h : ((0:Nat):E)<(n:E) := cast_nat_strict hn
  rwa [Semiring.natCast_zero] at h

theorem nat_le_cast {a b : Nat} (h : a≤b) : (a:E)≤(b:E) := by
  rcases Nat.lt_or_eq_of_le h with h|h
  · exact Preorder.le_of_lt (cast_nat_strict h)
  · exact h ▸ IsPreorder.le_refl _

theorem ratio_nonnegative (d w : Nat) : (0:E)≤ratio d w :=
  OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (Field.IsOrdered.inv_nonneg_iff.mpr OrderedRing.natCast_nonneg)

theorem ratio_le_cross (d w j z : Nat) (hw : 0<w) (hz : 0<z) (cross : d*z≤j*w) :
    (ratio d w:E)≤ratio j z := by
  have w0 : (0:E)<(w:E) := nat_pos hw
  have z0 : (0:E)<(z:E) := nat_pos hz
  have p := OrderedRing.mul_pos w0 z0
  have wz := Field.mul_inv_cancel (Preorder.ne_of_gt w0)
  have zz := Field.mul_inv_cancel (Preorder.ne_of_gt z0)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
  have a : (ratio d w:E)*((w:E)*(z:E))=(d:E)*(z:E) := by unfold ratio; grind only
  have b : (ratio j z:E)*((w:E)*(z:E))=(j:E)*(w:E) := by unfold ratio; grind only
  rw [a,b,←Semiring.natCast_mul,←Semiring.natCast_mul]
  exact nat_le_cast cross

theorem price_tail_telescope (j n : Nat) (h : 0<j) :
    ((List.range' j n).map (price (E:=E))).prod=ratio j (j+n) := by
  induction n generalizing j with
  | zero =>
    simp only [List.range'_zero,List.map_nil,List.prod_nil,Nat.add_zero,ratio]
    exact (Field.mul_inv_cancel (Preorder.ne_of_gt (nat_pos (E:=E) h))).symm
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,List.prod_cons,ih (j+1) (by omega)]
    have e : j+1+n=j+(n+1) := by omega
    rw [e]
    have h' : (0:E)<((j+1:Nat):E) := nat_pos (by omega)
    have jn := Field.mul_inv_cancel (Preorder.ne_of_gt h')
    unfold price ratio
    grind only

theorem price_pos_lower (h : Nat) (exp : E→E) (hOne : ∀ t : E,1-t≤exp (-t)) :
    price h≤exp (-(((h+1:Nat):E)⁻¹)) := by
  have z : (0:E)<((h+1:Nat):E) := nat_pos (by omega)
  have c := Field.mul_inv_cancel (Preorder.ne_of_gt z)
  have e : (price h:E)=1-((h+1:Nat):E)⁻¹ := by
    unfold price ratio
    rw [Semiring.natCast_succ] at c ⊢
    grind only
  rw [e]
  exact hOne _

theorem prod_nonnegative {I : Type} (s : List I) (f : I→E) (hf : ∀ x∈s,0≤f x) :
    0≤(s.map f).prod := by
  induction s with
  | nil => exact Preorder.le_of_lt OrderedRing.zero_lt_one
  | cons a s ih =>
    simp only [List.map_cons,List.prod_cons]
    exact OrderedRing.mul_nonneg (hf a List.mem_cons_self) (ih (fun x hx=>hf x (List.mem_cons_of_mem a hx)))

theorem prod_order {I : Type} (s : List I) (f g : I→E) (hf : ∀ x∈s,0≤f x)
    (hg : ∀ x∈s,f x≤g x) : (s.map f).prod≤(s.map g).prod := by
  induction s with
  | nil => exact IsPreorder.le_refl _
  | cons a s ih =>
    simp only [List.map_cons,List.prod_cons]
    have t := hg a List.mem_cons_self
    have tail := prod_nonnegative s f (fun x hx=>hf x (List.mem_cons_of_mem a hx))
    have step1 := OrderedRing.mul_le_mul_of_nonneg_right t tail
    have step2 := OrderedRing.mul_le_mul_of_nonneg_left
      (ih (fun x hx=>hf x (List.mem_cons_of_mem a hx)) (fun x hx=>hg x (List.mem_cons_of_mem a hx)))
      (IsPreorder.le_trans _ _ _ (hf a List.mem_cons_self) t)
    exact IsPreorder.le_trans _ _ _ step1 step2

theorem pow_order (x y : E) (hx : 0≤x) (h : x≤y) (n : Nat) : x^n≤y^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact IsPreorder.le_refl (1:E)
  | succ n ih =>
    simp only [Semiring.pow_succ]
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right ih hx)
      (OrderedRing.mul_le_mul_of_nonneg_left h (power_nonnegative y (IsPreorder.le_trans _ _ _ hx h) n))

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem sum_negative {I : Type} (s : List I) (f : I→E) :
    (s.map (fun i=> -(f i))).sum= -(s.map f).sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil]; grind only
  | cons a s ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem relative_band_row (a w k : Nat) (hw : 0<w) (ha : a≤w)
    (exp : E→E) (he : ExpLaws exp) (hOne : ∀ t : E,1-t≤exp (-t)) :
    (ratio a w:E)^k≤exp (-((k:E)*tailEnergy (startBand a w))) := by
  let j := startBand a w
  let s := List.range' j (20-j)
  have bounds := band_in_range a w hw ha
  have h : j+(20-j)=20 := by omega
  have cross : a*20≤j*w := by
    rw [Nat.mul_comm a 20]
    exact band_cross_own a w hw
  have a1 : (ratio a w:E)≤(s.map price).prod := by
    dsimp only [s]
    rw [price_tail_telescope _ _ (by omega),h]
    exact ratio_le_cross a w j 20 hw (by decide) cross
  have a2 := prod_order s price (fun j=>exp (-(((j+1:Nat):E)⁻¹)))
    (fun t ht=>ratio_nonnegative t (t+1)) (fun t ht=>price_pos_lower t exp hOne)
  rw [exp_sum exp he,sum_negative] at a2
  have a3 := pow_order _ _ (ratio_nonnegative a w) (IsPreorder.le_trans _ _ _ a1 a2) k
  rw [pow_exp exp he] at a3
  have e : (k:E)*(-tailEnergy j)= -((k:E)*tailEnergy j) := by grind only
  change (ratio a w:E)^k≤exp ((k:E)*(-tailEnergy j)) at a3
  rwa [e] at a3

theorem relative_polynomial_gain {I : Type} (xs : List I) (D k : I→Nat)
    (W : Nat) (hW : 0<W) (bound : ∀ i∈xs,D i≤W)
    (exp : E→E) (he : ExpLaws exp) (hOne : ∀ t : E,1-t≤exp (-t)) :
    (xs.map (fun i=>(ratio (D i) W:E)^(k i))).prod ≤
      exp (-((xs.map (fun i=>(k i:E)*tailEnergy (startBand (D i) W))).sum)) := by
  have a := prod_order xs (fun i=>(ratio (D i) W:E)^(k i))
    (fun i=>exp (-((k i:E)*tailEnergy (startBand (D i) W))))
    (fun i hi=>power_nonnegative (ratio (D i) W) (ratio_nonnegative (D i) W) (k i))
    (fun i hi=>relative_band_row (D i) W (k i) hW (bound i hi) exp he hOne)
  rwa [exp_sum exp he,sum_negative] at a

#print axioms ceil_cross_iff
#print axioms band_threshold
#print axioms band_in_range
#print axioms band_cross_own
#print axioms ratio_le_cross
#print axioms price_tail_telescope
#print axioms price_pos_lower
#print axioms prod_nonnegative
#print axioms prod_order
#print axioms pow_order
#print axioms sum_negative
#print axioms relative_band_row
#print axioms relative_polynomial_gain

end CubicFieldBandProduct
