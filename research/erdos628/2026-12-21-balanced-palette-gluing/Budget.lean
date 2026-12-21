import Std

namespace Erdos628Balanced

theorem mixed {a t left right : Nat}
    (ht : t ≤ 2*a+1) (h : 2*(left+right) ≤ t)
    (hl : 1 ≤ left) (hr : 1 ≤ right) :
    left ≤ a-1 ∧ right ≤ a-1 := by omega

theorem largeStarContradiction {a t : Nat}
    (ha : 2 ≤ a) (ht : t ≤ 2*a+1) (h : 3*a ≤ t) : False := by omega

theorem glueBudget {a b k r : Nat}
    (ha : 3 ≤ a) (h : a+b = k+1) (hr : r+1 = b) :
    r+(a-1) = k-1 ∧ r+2 ≤ k-1 := by omega

theorem threshold {a b t : Nat}
    (h : t ≤ b → 2*a+2 ≤ t) : min (2*a+2) (b+1) ≤ t := by
  by_cases hb : t ≤ b
  · exact Nat.le_trans (Nat.min_le_left ..) (h hb)
  · exact Nat.le_trans (Nat.min_le_right ..) (by omega)

theorem criticalEdgeCaseBudget {a b k q : Nat}
    (h : a+b = k+1) (hq : q < a) (hb : 1 ≤ b) :
    q+(b+1-2) ≤ k-1 := by omega

example : min (2*3+2) (6+1) = (7 : Nat) := by decide
example : (6+1 : Nat) ≤ 2*3+1 := by decide

#print axioms mixed
#print axioms largeStarContradiction
#print axioms glueBudget
#print axioms threshold
#print axioms criticalEdgeCaseBudget

end Erdos628Balanced
