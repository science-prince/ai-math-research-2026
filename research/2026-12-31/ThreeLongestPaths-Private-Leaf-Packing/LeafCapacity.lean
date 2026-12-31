import Init
set_option autoImplicit false

namespace LeafCapacity

theorem sum_upper (xs : List Nat) (m : Nat)
    (h : ∀ x ∈ xs, x ≤ m) : xs.sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, y ≤ m := by intro y hy; exact h y (by simp [hy])
    have ht := ih hs
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem sum_lower (xs : List Nat) (m : Nat)
    (h : ∀ x ∈ xs, m ≤ x) : xs.length*m ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, m ≤ y := by intro y hy; exact h y (by simp [hy])
    have ht := ih hs
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem upper_rigid (xs : List Nat) (m : Nat)
    (h : ∀ x ∈ xs, x ≤ m) (he : xs.length*m ≤ xs.sum) : ∀ x ∈ xs, x = m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, y ≤ m := by intro y hy; exact h y (by simp [hy])
    have ht := sum_upper xs m hs
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul] at he
    have eq : x = m := by omega
    have htail : xs.length * m ≤ xs.sum := by omega
    intro y hy
    rcases List.mem_cons.mp hy with z | z
    · simpa only [z] using eq
    · exact ih hs htail y z

theorem lower_rigid (xs : List Nat) (m : Nat)
    (h : ∀ x ∈ xs, m ≤ x) (he : xs.sum ≤ xs.length*m) : ∀ x ∈ xs, x = m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, m ≤ y := by intro y hy; exact h y (by simp [hy])
    have ht := sum_lower xs m hs
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul] at he
    have eq : x = m := by omega
    have htail : xs.sum ≤ xs.length * m := by omega
    intro y hy
    rcases List.mem_cons.mp hy with z | z
    · simpa only [z] using eq
    · exact ih hs htail y z

theorem six_leaf_capacity (rows leaves : List Nat) (k : Nat)
    (hr : rows.length = 3*k) (hl : leaves.length = 6)
    (hcount : rows.sum = leaves.sum)
    (hRow : ∀ x ∈ rows, x ≤ 2) (hLeaf : ∀ x ∈ leaves, k ≤ x) :
    (∀ x ∈ rows, x = 2) ∧ (∀ x ∈ leaves, x = k) := by
  have hlow := sum_lower leaves k hLeaf
  have hupp := sum_upper rows 2 hRow
  rw [hl, ← hcount] at hlow
  rw [hr, hcount] at hupp
  constructor
  · apply upper_rigid rows 2 hRow
    rw [hr]; omega
  · apply lower_rigid leaves k hLeaf
    rw [hl]; omega

end LeafCapacity

#print axioms LeafCapacity.sum_upper
#print axioms LeafCapacity.sum_lower
#print axioms LeafCapacity.upper_rigid
#print axioms LeafCapacity.lower_rigid
#print axioms LeafCapacity.six_leaf_capacity
