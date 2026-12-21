import Std

namespace OddStarMatchingCut

theorem wide_cut (a b q : Nat)
    (hab : a ≤ b) (hn : 2 * q - 1 ≤ a + b) : q ≤ b := by omega

theorem wedge_positions (p h : Nat) (_hp : 2 ≤ p) (hh : 1 ≤ h) (hfit : 2 * h ≤ p) :
    1 ≤ 2 * h - 1 ∧ 2 * h - 1 < p ∧ 2 ≤ p + 1 - h ∧
      (2 ≤ h → 3 ≤ p + 1 - h) := by omega

theorem wedge_tail (p h a b q : Nat)
    (_hh : 1 ≤ h) (hfit : 2 * h ≤ p) (ha : a + h = p + 1)
    (hq : p + 4 ≤ q) (hN : q + 2 * p + 1 ≤ a + b) :
    3 * h ≤ b ∧ (q - 2 * h) + p ≤ b - 3 * h := by omega

theorem five_tail (p a b q : Nat)
    (hp : 4 ≤ p) (ha : a + 1 = p) (hq : p + 4 ≤ q)
    (hN : q + 2 * p + 1 ≤ a + b) :
    5 ≤ b ∧ (q - 3) + p ≤ b - 5 := by omega

theorem red_residual (p h a b q removed : Nat)
    (hh : 1 ≤ h) (ha : a + h = p + 1) (hr : removed ≤ h - 1)
    (hN : q + 2 * p + 1 ≤ a + b) :
    q + p + 1 ≤ b - removed := by omega

theorem matching_bad_slots (n m p : Nat)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hp : 2 ≤ p) :
    max (n + 1) (m + 1) ≤ n + m + p - 2 := by omega

theorem two_bad_slots (n m p : Nat)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hp : 4 ≤ p) :
    p ≤ (n + m + p) - 4 ∧ n + m + 2 ≤ n + m + p - 2 := by omega

#print axioms wide_cut
#print axioms wedge_positions
#print axioms wedge_tail
#print axioms five_tail
#print axioms red_residual
#print axioms matching_bad_slots
#print axioms two_bad_slots

end OddStarMatchingCut
