import Std

namespace Green21MixedCosets

theorem positive_inside {a h : Int} (ha : 0 < a) (hl : -a < h) (hu : h < a) :
    a < 2*a+h ∧ 2*a+h < 3*a ∧ 3*a < 4*a ∧
    4*a < 9*a ∧ 9*a < 10*a-h ∧ 10*a-h < 11*a := by omega

theorem negative_inside {a h : Int} (ha : a < 0) (hl : a < h) (hu : h < -a) :
    11*a < 10*a-h ∧ 10*a-h < 9*a ∧ 9*a < 4*a ∧
    4*a < 3*a ∧ 3*a < 2*a+h ∧ 2*a+h < a := by omega

theorem perturb_sum (a h : Int) : (2*a+h) + (10*a-h) = 3*(4*a) := by omega

theorem disjoint_positive {a b : Int} (ha : 0 < a) (hb : 12*a ≤ b) :
    11*a < b := by omega

theorem disjoint_negative {a b : Int} (ha : a < 0) (hb : b ≤ 12*a) :
    b < 11*a := by omega

theorem wrap_margin {t p : Int} (ht : 0 ≤ t) (hb : 24*t < p) : 2*(11*t) < p := by omega

theorem survivor_budget {p scale bad : Nat}
    (hs : 8*scale ≤ p) (hb : 8*bad ≤ p + 8*scale) :
    4*bad ≤ p := by omega

#print axioms positive_inside
#print axioms negative_inside
#print axioms perturb_sum
#print axioms disjoint_positive
#print axioms disjoint_negative
#print axioms wrap_margin
#print axioms survivor_budget
end Green21MixedCosets
