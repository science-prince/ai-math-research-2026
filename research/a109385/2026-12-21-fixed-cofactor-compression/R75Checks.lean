import Std

namespace R75

def energy (x y z : Int) : Int := x^2+y^2+z^2

theorem splitWeights (f g t s m : Int) :
 energy (f+t) (g+s-f-t) (m-g-s) =
 energy f (g-f) (m-g) + 2*f*(2*t-s) + 2*g*(2*s-t) +
   t^2 + (s-t)^2 + s^2 - 2*m*s := by
  unfold energy
  grind

theorem completeFullEnergy (f g m d : Int) :
 energy f (g-f) (m-g) + 2*d*f + d^2 =
 energy (f+d) (g-f) (m-g) := by
  unfold energy
  grind

theorem sqMinusSelf (a : Int) : 0 ≤ a^2-a := by
  by_cases h : a ≤ 0
  · have h' : 0 ≤ a*a := Int.mul_nonneg_of_nonpos_of_nonpos h h
    grind
  · have h1 : 0 ≤ a := by omega
    have h2 : 0 ≤ a-1 := by omega
    have h' := Int.mul_nonneg h1 h2
    grind

theorem sumBalance (a b c k r : Int) (hs : a+b+c = 3*k+r) :
    3*k^2+2*k*r+r ≤ energy a b c := by
  have ha := sqMinusSelf (a-k)
  have hb := sqMinusSelf (b-k)
  have hc := sqMinusSelf (c-k)
  unfold energy
  have hident : a^2+b^2+c^2-(3*k^2+2*k*r+r) =
    ((a-k)^2-(a-k))+((b-k)^2-(b-k))+((c-k)^2-(c-k)) := by
    have hi : k*(a+b+c) = k*(3*k+r) := congrArg (fun t => k*t) hs
    grind
  omega

theorem splitConditional (ft fs gt gs f g d : Rat)
    (h1 : 2*fs = ft) (h2 : 2*gt = d*g+gs) :
    2*(2*ft-fs)+2*(2*gs-gt) =
      2*d*f + 3*(ft-(2*d/3)*f) + 3*(gs-(d/3)*g) := by
  grind

#print axioms splitWeights
#print axioms completeFullEnergy
#print axioms sqMinusSelf
#print axioms sumBalance
#print axioms splitConditional

theorem signedPoint (p c delta : Rat)
    (h : (delta ≤ 0 ∧ c ≤ p) ∨ (0 ≤ delta ∧ p ≤ c)) :
    p*delta ≤ c*delta := by
  rcases h with h | h
  · have hn : 0 ≤ -delta := by grind
    have hh := Rat.mul_le_mul_of_nonneg_right h.2 hn
    grind
  · exact Rat.mul_le_mul_of_nonneg_right h.2 h.1

theorem fractionLayer (c : Rat) (xs : List (Rat × Rat))
    (h : ∀ t ∈ xs, (t.2 ≤ 0 ∧ c ≤ t.1) ∨ (0 ≤ t.2 ∧ t.1 ≤ c)) :
    (xs.map (fun t => t.1*t.2)).sum ≤ c*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    have ht := signedPoint t.1 c t.2 (h t (by simp))
    have ih' := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons, Rat.mul_add]
    grind

theorem wholeOrNone (c z : Rat) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c*z ≤ max 0 z := by
  rcases (Rat.le_total : (0 : Rat) ≤ z ∨ z ≤ 0) with h | h
  · have hh := Rat.mul_le_mul_of_nonneg_right hc1 h
    have hh' : c*z ≤ z := by grind
    rw [Rat.max_def, if_pos h]
    exact hh'
  · have hn : 0 ≤ -z := by grind
    have hh := Rat.mul_nonneg hc0 hn
    have hh' : c*z ≤ 0 := by grind
    rw [Rat.max_def]
    split
    · rename_i hz
      have he : z = 0 := by grind
      grind
    · exact hh'

theorem reassignedLayer (c : Rat) (xs : List (Rat × Rat))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : ∀ t ∈ xs, (t.2 ≤ 0 ∧ c ≤ t.1) ∨ (0 ≤ t.2 ∧ t.1 ≤ c)) :
    (xs.map (fun t => t.1*t.2)).sum ≤ max 0 (xs.map Prod.snd).sum :=
  Rat.le_trans (fractionLayer c xs h) (wholeOrNone c _ hc0 hc1)

#print axioms signedPoint
#print axioms fractionLayer
#print axioms wholeOrNone
#print axioms reassignedLayer

end R75
