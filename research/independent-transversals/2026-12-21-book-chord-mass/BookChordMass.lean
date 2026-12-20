import Std
namespace BookChordMass
set_option linter.unusedVariables false
def capSq (s : Rat) : Rat := if s ≤ 2 then s ^ 2 else 4+(s-2)^2

theorem capSqStep (x s : Rat) (hx : 0 ≤ x) (hx2 : x ≤ 2) (hs : 0 ≤ s) :
    x^2 + capSq s ≤ capSq (x+s) := by
  unfold capSq
  split <;> split
  · have hm := Rat.mul_nonneg hx hs
    grind
  · have hm := Rat.mul_nonneg (show 0 ≤ 2-x by grind) (show 0 ≤ 2-s by grind)
    grind
  · grind
  · have hm := Rat.mul_nonneg hx (show 0 ≤ s-2 by grind)
    grind

theorem nonnegativeSum (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simpa only [List.sum_cons] using Rat.add_nonneg (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem capSqList (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 2) :
    (xs.map (fun x => x^2)).sum ≤ capSq xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs (a : Rat) (ha : a ∈ xs) := h a (List.mem_cons_of_mem x ha)
    have hs := nonnegativeSum xs (fun a ha => (hxs a ha).1)
    have hstep := capSqStep x xs.sum hx.1 hx.2 hs
    have h' : x^2 + (xs.map (fun y => y^2)).sum ≤ x^2 + capSq xs.sum :=
      Rat.add_le_add_left.mpr (ih hxs)
    simpa only [List.map_cons, List.sum_cons] using Rat.le_trans h' hstep

theorem chordPoint (a b : Rat) (ha : a ≤ 1) (hb : b ≤ 1) :
    a+b ≤ 1+a*b := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1-b by grind)
  grind

theorem smallChord (m i a d : Rat) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hi : i ≤ m^2) (ha : 4+2*m+m^2-2*i ≤ a) (hd : d ≤ 1+(1-m)^2) :
    2+4*m-2*m^2 ≤ a-d := by grind

theorem largeChord (m i a d : Rat) (hm : 1 ≤ m) (hm2 : m ≤ 2)
    (hi : i ≤ m) (ha : 4+2*m+m^2-2*i ≤ a) (hd : d ≤ (2-m)^2) :
    4*m ≤ a-d := by grind

theorem sharpBranches (m : Rat) :
       (4+2*m-m^2)-(1+(1-m)^2) = 2+4*m-2*m^2
     ∧ (4+m^2)-(2-m)^2=4*m := by constructor <;> grind

theorem equalityGapSmall (m i s : Rat) (hi : i ≤ m^2) (hs : 0 ≤ s) :
    2*(m^2-i)+s=0 → i=m^2 ∧ s=0 := by grind
theorem equalityGapLarge (m i s : Rat) (hi : i ≤ m) (hs : 0 ≤ s) :
    2*(m-i)+s=0 → i=m ∧ s=0 := by grind

#print axioms capSqList
#print axioms chordPoint
#print axioms smallChord
#print axioms largeChord
#print axioms sharpBranches
#print axioms equalityGapSmall
#print axioms equalityGapLarge
end BookChordMass
