import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace A023393AngleTick6
noncomputable section
def D (a b z : ℝ) : ℝ := a^2+b^2-2*a*b*z

end
end A023393AngleTick6
namespace A023393M5
noncomputable section
def rad (k : ℕ) : ℝ := (k:ℝ)/1000

theorem rad_mono : Monotone rad := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem rad_min (a b : ℕ) : rad (min a b) = min (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (rad_mono h)]
  · rw [min_eq_right h,min_eq_right (rad_mono h)]

theorem rad_max (a b : ℕ) : rad (max a b) = max (rad a) (rad b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (rad_mono h)]
  · rw [max_eq_left h,max_eq_left (rad_mono h)]


end
end A023393M5
namespace A023393ClippedCorner
noncomputable section
def cosarg (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

def angular (a b : ℝ) : ℝ := Real.arccos (max 0 (cosarg a b))


end
end A023393ClippedCorner
namespace A023393HighestIntegerEvaluator
structure RadialBox where
  lo : Nat→Nat
  hi : Nat→Nat
end A023393HighestIntegerEvaluator
namespace A023393HighestChartCosts
abbrev Recipe := Int × List Nat

def pair (a b : Nat) : Nat := 8*min a b+max a b
def turn (b : Bool) : Int := if b then 1000000 else 0
def step (n : Nat) : Int := (n:Int)*127850
def atom (c : Int) (l : List Nat) : Recipe :=
  (c,l.mergeSort (fun a b => decide (a≤ b)))
def direct (b : Nat→Nat) (i j : Nat) : Recipe :=
  if i=j then atom 0 []
  else atom (-(turn (decide (j< i)))) [pair (b i) (b j)]

def fromAnchor (b s : Nat→Nat) (j : Nat) : Recipe :=
  atom (step (s j)) [pair 6 7,pair (b j) 7]
def toAnchor (b s : Nat→Nat) (i : Nat) : Recipe :=
  atom (step (5-s i)-1000000) [pair 6 7,pair (b i) 7]
def cross (b s : Nat→Nat) (i j : Nat) : Recipe :=
  atom (step (s j-s i-1)) [pair (b i) 7,pair (b j) 7]

def detour (b g : Nat→Nat) (i j a c : Nat) : Recipe :=
  atom (-(turn (decide (g a< i)) + turn (decide (j≤ g c)) + turn (decide (g c< g a))))
    ([pair (b i) a,pair c (b j)] ++ if a=c then [] else [pair a c])

def admissible (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) : List Recipe :=
  [direct b i j] ++
  ((if i=0 ∧ 0 < j then [fromAnchor b s j] else []) ++
  ((if j=0 ∧ 0 < i then [toAnchor b s i] else []) ++
  ((if 0 < i ∧ 0 < j ∧ s i < s j then [cross b s i j] else []) ++
  (match G with
   | none => []
   | some g => (List.range 2).flatMap (fun a => (List.range 2).map (detour b g i j a))))))


end A023393HighestChartCosts

namespace A023393FastPackedGraph
open A023393HighestChartCosts

def atomFast (c : Int) (l : List Nat) : Recipe :=
  (c,l.insertionSort (fun a b => a≤ b))

theorem atomFast_eq (c : Int) (l : List Nat) : atomFast c l=atom c l := by
  unfold atomFast atom
  rw [List.mergeSort_eq_insertionSort (fun a b : Nat => a≤ b)]

def directFast (b : Nat→Nat) (i j : Nat) : Recipe :=
  if i=j then atomFast 0 []
  else atomFast (-(turn (decide (j< i)))) [pair (b i) (b j)]

def fromAnchorFast (b s : Nat→Nat) (j : Nat) : Recipe :=
  atomFast (step (s j)) [pair 6 7,pair (b j) 7]
def toAnchorFast (b s : Nat→Nat) (i : Nat) : Recipe :=
  atomFast (step (5-s i)-1000000) [pair 6 7,pair (b i) 7]
def crossFast (b s : Nat→Nat) (i j : Nat) : Recipe :=
  atomFast (step (s j-s i-1)) [pair (b i) 7,pair (b j) 7]

def detourFast (b g : Nat→Nat) (i j a c : Nat) : Recipe :=
  atomFast (-(turn (decide (g a< i)) + turn (decide (j≤ g c)) + turn (decide (g c< g a))))
    ([pair (b i) a,pair c (b j)] ++ if a=c then [] else [pair a c])

def admissibleFast (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) : List Recipe :=
  [directFast b i j] ++
  ((if i=0 ∧ 0 < j then [fromAnchorFast b s j] else []) ++
  ((if j=0 ∧ 0 < i then [toAnchorFast b s i] else []) ++
  ((if 0 < i ∧ 0 < j ∧ s i < s j then [crossFast b s i j] else []) ++
  (match G with
   | none => []
   | some g => (List.range 2).flatMap (fun a => (List.range 2).map (detourFast b g i j a))))))


theorem directFast_eq (b : Nat→Nat) (i j : Nat) : directFast b i j=direct b i j := by
  simp only [directFast,direct,atomFast_eq]
theorem fromAnchorFast_eq (b s : Nat→Nat) (j : Nat) : fromAnchorFast b s j=fromAnchor b s j := by
  simp only [fromAnchorFast,fromAnchor,atomFast_eq]
theorem toAnchorFast_eq (b s : Nat→Nat) (i : Nat) : toAnchorFast b s i=toAnchor b s i := by
  simp only [toAnchorFast,toAnchor,atomFast_eq]
theorem crossFast_eq (b s : Nat→Nat) (i j : Nat) : crossFast b s i j=cross b s i j := by
  simp only [crossFast,cross,atomFast_eq]
theorem detourFast_eq (b g : Nat→Nat) (i j a c : Nat) : detourFast b g i j a c=detour b g i j a c := by
  simp only [detourFast,detour,atomFast_eq]

theorem admissibleFast_eq (b s : Nat→Nat) (G : Option (Nat→Nat)) (i j : Nat) :
    admissibleFast b s G i j=admissible b s G i j := by
  cases G with
  | none => simp only [admissibleFast,admissible,directFast_eq,fromAnchorFast_eq,toAnchorFast_eq,crossFast_eq]
  | some g =>
    have H : (List.range 2).flatMap
          (fun a => (List.range 2).map (detourFast b g i j a)) =
        (List.range 2).flatMap
          (fun a => (List.range 2).map (detour b g i j a)) :=
      List.flatMap_congr (fun a _ => List.map_congr_left (fun c _ => detourFast_eq b g i j a c))
    simp only [admissibleFast,admissible,directFast_eq,fromAnchorFast_eq,toAnchorFast_eq,crossFast_eq,H]

#print axioms atomFast_eq
#print axioms admissibleFast_eq
end A023393FastPackedGraph

namespace A023393FastPackedConcreteControl
open A023393HighestChartCosts A023393FastPackedGraph

def b (i : Nat) : Nat := (#[6,4,2,3,5] : Array Nat)[i]?.getD 0
def s (i : Nat) : Nat := (#[0,0,2,3,5] : Array Nat)[i]?.getD 0
def g (flip : Bool) (i : Nat) : Nat := if i=0 then 2 else if flip then 4 else 0
def r (i : Nat) : Recipe :=
  ((#[(0,[20]),(0,[2,3]),(0,[29]),((-1000000),[12,13]),(0,[19]),(127850,[31,47])] :
    Array Recipe)[i]?.getD (0,[]))
def test (flip : Bool) (i j e : Nat) : Bool :=
  (admissibleFast b s (some (g flip)) i j).any (fun x => decide (x=r e))
theorem six_recipes_reduce :
    ∀ flip : Bool,
      test flip 1 2 0=true ∧ test flip 2 3 1=true ∧ test flip 3 4 2=true ∧
      test flip 4 1 3=true ∧ test flip 2 3 4=true ∧ test flip 3 4 5=true := by decide +kernel
#print axioms six_recipes_reduce
end A023393FastPackedConcreteControl

namespace A023393ExactRadialBounds
open A023393M5 A023393AngleTick6 A023393HighestIntegerEvaluator
noncomputable section

def InRealBox (B : RadialBox) (r : Fin 8→ℝ) : Prop :=
  ∀ i,rad (B.lo i.val)≤ r i ∧ r i≤ rad (B.hi i.val)

def ChangeLower (B : RadialBox) (k : Fin 8) (n : Nat) : RadialBox :=
  ⟨(fun j => if j=k.val then max (B.lo j) n else B.lo j),B.hi⟩

def ChangeUpper (B : RadialBox) (k : Fin 8) (n : Nat) : RadialBox :=
  ⟨B.lo,(fun j => if j=k.val then min (B.hi j) n else B.hi j)⟩

theorem lower_safe {B r} (h : InRealBox B r) {k n} (hn : rad n≤ r k) :
    InRealBox (ChangeLower B k n) r := by
  intro j
  by_cases H : j=k
  · subst j
    exact ⟨by simpa [ChangeLower,rad_max] using max_le (h k).1 hn,(h k).2⟩
  · have V : j.val≠k.val := fun C => H (Fin.ext C)
    simpa only [ChangeLower,if_neg V] using h j

theorem upper_safe {B r} (h : InRealBox B r) {k n} (hn : r k≤ rad n) :
    InRealBox (ChangeUpper B k n) r := by
  intro j
  by_cases H : j=k
  · subst j
    exact ⟨(h k).1,by simpa [ChangeUpper,rad_min] using le_min (h k).2 hn⟩
  · have V : j.val≠k.val := fun C => H (Fin.ext C)
    simpa only [ChangeUpper,if_neg V] using h j

theorem covers_split {B r} (h : InRealBox B r) (k : Fin 8) (n : Nat) :
    InRealBox (ChangeUpper B k n) r ∨ InRealBox (ChangeLower B k n) r := by
  rcases le_total (r k) (rad n) with A | C
  · exact Or.inl (upper_safe h A)
  · exact Or.inr (lower_safe h C)

theorem square_sum_from_signed {a b z : ℝ} (h : 4≤ D a b z ∧ 4≤ D a b (-z)) :
    4≤ a^2+b^2 := by
  unfold D at h
  nlinarith only [h.1,h.2]

theorem sqrt_floor_bound {a b : ℝ} (ha : 0≤ a) (hb : 0≤ b) (H : Nat)
    (hB : b≤ rad H) (hf : 4≤ a^2+b^2) :
    rad (Nat.sqrt (4000000-H^2))≤ a := by
  by_cases h : 4000000≤ H^2
  · simpa only [Nat.sub_eq_zero_of_le h,Nat.sqrt_zero,rad,Nat.cast_zero,zero_div] using ha
  · let s := Nat.sqrt (4000000-H^2)
    have C0 : s^2≤ 4000000-H^2 := by
      rw [pow_two s]
      exact Nat.sqrt_le (4000000-H^2)
    have C1 : s^2+H^2≤ 4000000 := by omega
    have C2 : (s:ℝ)^2+(H:ℝ)^2≤ 4000000 := by exact_mod_cast C1
    have C3 : (rad s)^2+(rad H)^2≤ 4 := by
      unfold rad
      nlinarith only [C2]
    have C4 : b^2≤ (rad H)^2 := pow_le_pow_left₀ hb hB 2
    have C5 : (rad s)^2≤ a^2 := by linarith only [C3,C4,hf]
    exact (sq_le_sq₀ (by unfold rad; positivity) ha).mp C5

theorem tighten_from_squared_pair {B r} (h : InRealBox B r) {i j : Fin 8}
    (hNN : ∀ k,0≤ r k) (hS : 4≤ (r i)^2+(r j)^2) :
    InRealBox (ChangeLower B i (Nat.sqrt (4000000-(B.hi j.val)^2))) r :=
  lower_safe h (sqrt_floor_bound (hNN i) (hNN j) (B.hi j.val) (h j).2 hS)

theorem ordered_lower {B r} (h : InRealBox B r) (hM : Monotone r) {i j : Fin 8} (hij : i≤ j) :
    InRealBox (ChangeLower B j (B.lo i.val)) r :=
  lower_safe h ((h i).1.trans (hM hij))

theorem ordered_upper {B r} (h : InRealBox B r) (hM : Monotone r) {i j : Fin 8} (hij : i≤ j) :
    InRealBox (ChangeUpper B i (B.hi j.val)) r :=
  upper_safe h ((hM hij).trans (h j).2)

#print axioms covers_split
#print axioms square_sum_from_signed
#print axioms sqrt_floor_bound
#print axioms tighten_from_squared_pair
#print axioms ordered_lower
#print axioms ordered_upper
end
end A023393ExactRadialBounds

namespace A023393OrderedTwoCorner
open Set A023393ClippedCorner
noncomputable section

/-- On the ordered triangle, independently varying the second point
leads to the diagonal or the top. A concave minorant on the diagonal
avoids using the unrealistic opposite-order corner. -/
theorem positive_triangle (F : ℝ→ℝ→ℝ) (D : ℝ→ℝ)
    {L U x y : ℝ} (hx : L≤ x) (hxy : x≤ y) (hy : y≤ U)
    (hrow : ∀ a∈Icc L U,ConcaveOn ℝ (Icc L U) (F a))
    (htop : ConcaveOn ℝ (Icc L U) (fun t => F t U))
    (hdiag : ConcaveOn ℝ (Icc L U) D)
    (lower : ∀ a∈Icc L U,D a≤ F a a)
    (hL : 0< D L) (hU : 0< D U) (hX : 0< F L U) : 0< F x y := by
  have LU : L≤ U := hx.trans (hxy.trans hy)
  have LL : L∈Icc L U := ⟨le_rfl,LU⟩
  have UU : U∈Icc L U := ⟨LU,le_rfl⟩
  have xx : x∈Icc L U := ⟨hx,hxy.trans hy⟩
  have yy : y∈Icc x U := ⟨hxy,hy⟩
  have Utop : 0< F U U := hU.trans_le (lower _ UU)
  have d0 : 0< F x x :=
    ((lt_min_iff.mpr ⟨hL,hU⟩).trans_le (hdiag.min_le_of_mem_Icc LL UU xx)).trans_le
      (lower _ xx)
  have t0 : 0< F x U :=
    (lt_min_iff.mpr ⟨hX,Utop⟩).trans_le (htop.min_le_of_mem_Icc LL UU xx)
  exact (lt_min_iff.mpr ⟨d0,t0⟩).trans_le ((hrow _ xx).min_le_of_mem_Icc xx UU yy)

theorem diag_cosarg (a : ℝ) (ha : 0< a) :
    cosarg a a=1-2/a^2 := by
  unfold cosarg
  field_simp [ha.ne']; ring

theorem diag_anti {a b : ℝ} (ha : 0< a) (h : a≤ b) :
    angular b b≤ angular a a := by
  have hb : 0< b := ha.trans_le h
  have H : a^2≤ b^2 := pow_le_pow_left₀ ha.le h 2
  have W : 2/b^2≤ (2:ℝ)/a^2 :=
    (div_le_div_iff₀ (pow_pos hb 2) (pow_pos ha 2)).mpr (by linarith only [H])
  unfold angular
  apply Real.arccos_le_arccos
  rw [diag_cosarg _ ha,diag_cosarg _ hb]
  exact max_le_max le_rfl (by linarith only [W])

/-- The equal-radius edge is decreasing along the diagonal. Freezing
this edge at its largest common radius preserves the lower bound and
leaves a sum of two concave terms. -/
theorem diag_frozen_minorant (f g : ℝ→ℝ) {L U c w : ℝ}
    (hw : 0≤ w) (hf : ConcaveOn ℝ (Icc L U) f)
    (hg : ConcaveOn ℝ (Icc L U) g) :
    ConcaveOn ℝ (Icc L U) (fun t => f t+g t+(c+w*angular (Real.exp U) (Real.exp U))) ∧
    ∀ t∈Icc L U,
      f t+g t+(c+w*angular (Real.exp U) (Real.exp U)) ≤
      f t+g t+(c+w*angular (Real.exp t) (Real.exp t)) := by
  constructor
  · exact (hf.add hg).add_const (c+w*angular (Real.exp U) (Real.exp U))
  · intro t ht
    have H := diag_anti (Real.exp_pos t) (Real.exp_le_exp.mpr ht.2)
    exact add_le_add (le_refl (f t+g t)) (add_le_add (le_refl c) (mul_le_mul_of_nonneg_left H hw))

example : ∀ (x y : ℝ),0≤ x → x≤ y → y≤ 1 → 0<1+y-x := by
  intro x y hx hxy hy
  linarith only [hxy]

#print axioms positive_triangle
#print axioms diag_anti
#print axioms diag_frozen_minorant
end
end A023393OrderedTwoCorner
