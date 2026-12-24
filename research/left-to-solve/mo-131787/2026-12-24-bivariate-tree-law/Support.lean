import Std

/-!
# Finite algebra behind the rooted-tree bivariate size law

Here the order of sibling generators is irrelevant: this ordered presentation is
only used to prove permutation-invariant size and cost inequalities. It does
not enumerate unordered isomorphism classes or formalize the analytic limit.
-/
namespace RootedTreeSize

mutual
  inductive Tree where
    | leaf
    | unary (child : Tree)
    | branch (first second : Tree) (rest : Forest)
  inductive Forest where
    | nil
    | cons (head : Tree) (tail : Forest)
end

mutual
  def Tree.n : Tree → Nat
    | .leaf => 1
    | .unary t => t.n + 1
    | .branch t s r => t.n + s.n + r.n + 1
  def Forest.n : Forest → Nat
    | .nil => 0
    | .cons t r => t.n + r.n
end

mutual
  def Tree.m : Tree → Nat
    | .leaf => 1
    | .unary t => t.m + 1
    | .branch t s r => t.m + s.m + r.m
  def Forest.m : Forest → Nat
    | .nil => 0
    | .cons t r => t.m + r.m
end

mutual
  theorem Tree.cost_le_size (t : Tree) : t.m ≤ t.n := by
    cases t with
    | leaf => decide
    | unary s =>
        dsimp [Tree.m, Tree.n]
        have := s.cost_le_size
        omega
    | branch t s r =>
        dsimp [Tree.m, Tree.n]
        have ht := t.cost_le_size
        have hs := s.cost_le_size
        have hr := r.cost_le_size
        omega
  termination_by structural t

  theorem Forest.cost_le_size (r : Forest) : r.m ≤ r.n := by
    cases r with
    | nil => decide
    | cons t s =>
        dsimp [Forest.m, Forest.n]
        have ht := t.cost_le_size
        have hs := s.cost_le_size
        omega
  termination_by structural r
end

mutual
  theorem Tree.size_plus_one_le_double_cost (t : Tree) : t.n + 1 ≤ 2 * t.m := by
    cases t with
    | leaf => decide
    | unary s =>
        dsimp [Tree.m, Tree.n]
        have := s.size_plus_one_le_double_cost
        omega
    | branch t s r =>
        dsimp [Tree.m, Tree.n]
        have ht := t.size_plus_one_le_double_cost
        have hs := s.size_plus_one_le_double_cost
        have hr := r.size_le_double_cost
        omega
  termination_by structural t

  theorem Forest.size_le_double_cost (r : Forest) : r.n ≤ 2 * r.m := by
    cases r with
    | nil => decide
    | cons t s =>
        dsimp [Forest.m, Forest.n]
        have ht := t.size_plus_one_le_double_cost
        have hs := s.size_le_double_cost
        omega
  termination_by structural r
end

theorem Tree.cost_positive (t : Tree) : 0 < t.m := by
  have := t.size_plus_one_le_double_cost
  omega

def feasible (t : Tree) (k : Nat) : Prop := t.m ≤ k ∧ k ≤ t.n

theorem redundancy_support {t : Tree} {k : Nat} (h : feasible t k) :
    2 * (k - t.m) + 1 ≤ k := by
  have hn := t.size_plus_one_le_double_cost
  exact (by obtain ⟨h₁, h₂⟩ := h; omega)

theorem size_support {t : Tree} {k : Nat} (h : feasible t k) :
    k ≤ t.n ∧ t.n + 1 ≤ 2 * k := by
  obtain ⟨hm, hn⟩ := h
  have hs := t.size_plus_one_le_double_cost
  exact ⟨hn, by omega⟩

theorem infeasible_cost_too_small {t : Tree} {k : Nat} (h : k < t.m) :
    ¬ feasible t k := by
  rintro ⟨hm, _⟩
  omega

theorem unary_chain_grows_both (t : Tree) :
    t.unary.m = t.m + 1 ∧ t.unary.n = t.n + 1 := ⟨rfl, rfl⟩

theorem binary_leaf_grows_cost_one_size_two (t : Tree) :
    (Tree.branch Tree.leaf t Forest.nil).m = t.m + 1 ∧
    (Tree.branch Tree.leaf t Forest.nil).n = t.n + 2 := by
  simp only [Tree.m, Forest.m, Tree.n, Forest.n]
  omega

def unaryChain : Nat → Tree
  | 0 => .leaf
  | t + 1 => .unary (unaryChain t)

def binaryComb : Nat → Tree
  | 0 => .leaf
  | t + 1 => .branch .leaf (binaryComb t) .nil

theorem unaryChain_endpoint (k : Nat) :
    (unaryChain k).m = k + 1 ∧ (unaryChain k).n = k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have ⟨hm, hn⟩ := ih
      exact ⟨by simp only [unaryChain, Tree.m, hm], by simp only [unaryChain, Tree.n, hn]⟩

theorem binaryComb_endpoint (k : Nat) :
    (binaryComb k).m = k + 1 ∧ (binaryComb k).n = 2 * k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have ⟨hm, hn⟩ := ih
      have ⟨hg, hj⟩ := binary_leaf_grows_cost_one_size_two (binaryComb k)
      change (Tree.branch .leaf (binaryComb k) .nil).m = _ ∧
        (Tree.branch .leaf (binaryComb k) .nil).n = _
      exact ⟨by omega, by omega⟩

/-- Both endpoint sizes and, in fact, every intermediate size occur. -/
theorem attainable_every_size (m b : Nat) (hb : b ≤ m) :
    ∃ t : Tree, t.m = m + 1 ∧ t.n = m + b + 1 := by
  induction m generalizing b with
  | zero =>
      have : b = 0 := by omega
      subst b
      exact ⟨.leaf, rfl, rfl⟩
  | succ m ih =>
      cases b with
      | zero =>
          obtain ⟨t, ht, hn⟩ := ih 0 (Nat.zero_le _)
          exact ⟨.unary t, by simp only [Tree.m, ht], by simp only [Tree.n, hn]⟩
      | succ b =>
          obtain ⟨t, ht, hn⟩ := ih b (by omega)
          obtain ⟨hg, hj⟩ := binary_leaf_grows_cost_one_size_two t
          exact ⟨.branch .leaf t .nil, by omega, by omega⟩

/-- Exact support of (size, generator surplus) for the finite tree model. -/
theorem joint_support (n k j : Nat) :
    (∃ t : Tree, feasible t k ∧ t.n = n ∧ k - t.m = j) ↔
    k ≤ n ∧ n + 1 ≤ 2 * (k - j) := by
  constructor
  · rintro ⟨t, ⟨hm, hn⟩, hSize, hSurplus⟩
    have hBound := t.size_plus_one_le_double_cost
    exact ⟨by omega, by omega⟩
  · rintro ⟨hn, hs⟩
    have hb : n - (k - j) ≤ k - j - 1 := by omega
    obtain ⟨t, ht, ht'⟩ := attainable_every_size (k - j - 1) (n - (k - j)) hb
    exact ⟨t, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- Integer-weight check of the affine-score obstruction. Its real analogue
    is used in the paper argument for strictly positive variance. -/
theorem variance_three_atoms (a w : Int) (h₁ : a + 1 = a + 1 + w)
    (h₂ : a + 1 = 1 + 2 * w) : a = 0 ∧ w = 0 := by omega

theorem cost_gap_support (m n k : Nat) :
    (m ≤ k ∧ k ≤ n) ↔ m ≤ k ∧ k < n + 1 := by omega

#print axioms Tree.cost_le_size
#print axioms Forest.cost_le_size
#print axioms Tree.size_plus_one_le_double_cost
#print axioms Forest.size_le_double_cost
#print axioms Tree.cost_positive
#print axioms redundancy_support
#print axioms size_support
#print axioms infeasible_cost_too_small
#print axioms unary_chain_grows_both
#print axioms binary_leaf_grows_cost_one_size_two
#print axioms unaryChain_endpoint
#print axioms binaryComb_endpoint
#print axioms attainable_every_size
#print axioms joint_support
#print axioms variance_three_atoms
#print axioms cost_gap_support

end RootedTreeSize
