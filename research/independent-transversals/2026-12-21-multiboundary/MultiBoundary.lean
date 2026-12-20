import Std

namespace MultiBoundary

def phi (s : Rat) : Rat := (2-s/2)*(1-s/2)

theorem pairTrim (r t : Rat) (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 2) :
    phi (4-r-t) ≤ t*(r-1) := by
  have E : t*(r-1)-phi (4-r-t) = (r-t)*(2+t-r)/4 := by
    unfold phi
    grind
  have H := Rat.mul_nonneg (show 0 ≤ r-t by grind) (show 0 ≤ 2+t-r by grind)
  grind

theorem phiRatio (s u : Rat) (hs : 0 ≤ s) (hS : s ≤ 1)
    (hu : 0 ≤ u) (hU : u ≤ 1/2) :
    phi (s+u) ≤ (1-(11/16)*u)*phi s := by
  have hs2 : s*s ≤ s := by
    have H := Rat.mul_le_mul_of_nonneg_left hS hs
    grind
  have E : phi (s+u)-(1-(11/16)*u)*phi s =
      u*((u/4-1/8) + (11/64)*(s*s) - (17/32)*s) := by unfold phi; grind
  have H : (u/4-1/8) + (11/64)*(s*s) - (17/32)*s ≤ 0 := by grind
  have M := Rat.mul_le_mul_of_nonneg_left H hu
  grind

theorem chordRatioCoeff (q : Rat) (hq : q ≤ 1/4) :
    1 ≤ (4/3:Rat)*(1-q) := by grind

theorem gapBetween (u : Rat) (hu : 0 ≤ u) :
    1-(11/16:Rat)*u ≤ 1-(2/3)*u := by grind

theorem reciprocalChord (q : Rat) (hq : 0 ≤ q) :
    (1-q)*(1+q+q^2) ≤ 1 := by
  have hs := Rat.mul_nonneg hq hq
  have ht := Rat.mul_nonneg hs hq
  have E : (1-q)*(1+q+q^2)=1-q^3 := by grind
  grind

theorem uniformBound :
    phi (24/25) * (1+6/25+18/625) = (391742:Rat)/390625 ∧
    1 < (391742:Rat)/390625 := by
  constructor
  · unfold phi
    grind
  · grind

theorem fourCoreFactor :
    phi (24/25) = (192968750:Rat)/191102976 * (24/25)^6 ∧
    1 < (192968750:Rat)/191102976 := by
  constructor
  · unfold phi
    grind
  · grind

theorem listNonneg (xs : List Rat) (H : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := H a (by simp)
    have h0 := ih (by intro x hx; exact H x (by simp [hx]))
    change 0 ≤ a+xs.sum
    grind

theorem productUnion (xs : List Rat) (H : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    1-xs.sum ≤ (xs.map (fun x => 1-x)).prod := by
  induction xs with
  | nil => simp; grind
  | cons a xs ih =>
    have ha := H a (by simp)
    have htail : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      exact H x (by simp [hx])
    have hs := listNonneg xs (by intro x hx; exact (htail x hx).1)
    have hm := Rat.mul_le_mul_of_nonneg_left (ih htail) (show 0 ≤ 1-a by grind)
    have hcross := Rat.mul_nonneg ha.1 hs
    change 1-(a+xs.sum) ≤ (1-a)*(xs.map (fun x => 1-x)).prod
    grind

#print axioms productUnion
#print axioms pairTrim
#print axioms phiRatio
#print axioms chordRatioCoeff
#print axioms gapBetween
#print axioms reciprocalChord
#print axioms uniformBound
#print axioms fourCoreFactor
end MultiBoundary
