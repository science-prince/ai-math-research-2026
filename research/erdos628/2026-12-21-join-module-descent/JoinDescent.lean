import Std

namespace Erdos628Join

/-- Splitting the join side's optimal palette leaves these two exact budgets. -/
theorem allocation {a b c r s t : Nat}
    (h : a + b = c + r + 1) (hH : s + t = c + 1)
    (hs : s ≤ a) (ht : t ≤ b) :
    a - s + (b - t) = r ∧ s + (a - s) = a ∧ t + (b - t) = b := by
  omega

/-- If a clique range is available at its seed, the rainbow growth step reaches the target. -/
theorem promote {a c r : Nat} (hc : 1 ≤ c) (ha : 1 ≤ a)
    (hbudget : a ≤ c + r) (P : Nat → Prop)
    (hseed : P (max 1 (a - r)))
    (hstep : ∀ j, 1 ≤ j → a - r ≤ j → j ≤ a → j < c → P j → P (j + 1)) :
    P (min a c) := by
  let m := max 1 (a - r)
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm2 : a - r ≤ m := by dsimp [m]; omega
  have hmA : m ≤ a := by
    dsimp [m]
    omega
  have hmC : m ≤ c := by
    dsimp [m]
    omega
  have hm : m ≤ min a c := by omega
  have hA : min a c ≤ a := by omega
  have hC : min a c ≤ c := by omega
  have step : ∀ x, m + x ≤ min a c → P (m + x) := by
    intro x
    induction x with
    | zero =>
      intro _
      simpa using hseed
    | succ x ih =>
      intro hx
      have hj : m + x ≤ min a c := by omega
      have : P (m + x + 1) :=
        hstep (m + x) (by omega) (by omega) (by omega) (by omega) (ih hj)
      simpa [Nat.add_assoc] using this
  have heq : m + (min a c - m) = min a c := by omega
  rw [← heq]
  exact step _ (by omega)

/-- During the max-clique swap, forced absence of one interior witness leaves outside room. -/
theorem swap_room {a c m i j inside : Nat}
    (ha : a ≤ m) (hi : m + i = c) (hj : j ≤ i)
    (hinside : inside + 1 ≤ m - a + j) :
    inside < c - a := by
  omega

/-- The untouched part of the original clique has precisely the new large-side size. -/
theorem swap_remainder {a c m i : Nat} (hi : m + i = c)
    (ha : a ≤ m) (hi' : i + 1 ≤ a) :
    m - (a - (i + 1)) = c + 1 - a := by
  omega

theorem smaller_parameters {a b c r : Nat}
    (hgap : 2*a + 2 ≤ c) (h : a + b = c + r + 1)
    (hr : 1 ≤ r) :
    let b' := c + 1 - a
    a + 3 ≤ b' ∧ a + b' = c + 1 ∧ b' < b ∧ b' - 1 = c - a := by
  dsimp
  omega

theorem boundary_no_join {a c r : Nat}
    (hk : c + r = 2*a + 2) (hgap : 2*a + 2 ≤ c) (hr : 0 < r) : False := by
  omega

theorem two_hard_components {a b c d : Nat}
    (h1 : 2*a + 2 ≤ c) (h2 : 2*a + 2 ≤ d)
    (hsum : c + d ≤ a + b - 1) :
    3*a + 5 ≤ b := by
  omega

end Erdos628Join

#print axioms Erdos628Join.allocation
#print axioms Erdos628Join.promote
#print axioms Erdos628Join.swap_room
#print axioms Erdos628Join.swap_remainder
#print axioms Erdos628Join.smaller_parameters
#print axioms Erdos628Join.boundary_no_join
#print axioms Erdos628Join.two_hard_components
