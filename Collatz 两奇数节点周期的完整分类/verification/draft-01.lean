import FormalConjectures.Wikipedia.CollatzConjecture

/-
Copyright 2026 WZMStudio.
Licensed under the Apache License, Version 2.0.

An independent elementary formalization of a known obstruction to Collatz cycles.
This does not prove CollatzConjecture.collatz_conjecture.
-/

namespace CollatzConjecture.TwoOddCycle

private theorem ordered_nodes {m n a b : ℕ}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hmn : m ≤ n)
    (h₁ : 3 * m + 1 = 2 ^ a * n)
    (h₂ : 3 * n + 1 = 2 ^ b * m) : m = 1 ∧ n = 1 := by
  have hm1 : m = 1 := by
    by_contra hm1
    have hm2 : 2 ≤ m := by omega
    have ha1 : a = 1 := by
      by_contra ha1
      have ha2 : 2 ≤ a := by omega
      have hp : 4 ≤ 2 ^ a := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha2
      nlinarith
    subst a
    norm_num at h₁
    by_cases hb2 : b ≤ 2
    · have hp : 2 ^ b ≤ 4 := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb2
      nlinarith
    · have hp : 8 ≤ 2 ^ b := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ b by omega)
      nlinarith
  subst m
  norm_num at h₁ h₂
  by_cases ha1 : a = 1
  · subst a
    norm_num at h₁
    have hn2 : n = 2 := by omega
    subst n
    by_cases hb2 : b ≤ 2
    · have hp : 2 ^ b ≤ 4 := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb2
      norm_num at h₂
      omega
    · have hp : 8 ≤ 2 ^ b := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ b by omega)
      norm_num at h₂
      omega
  · have hp : 4 ≤ 2 ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a by omega)
    constructor
    · rfl
    · nlinarith

private theorem exponent_eq_two {a : ℕ} (h : 2 ^ a = 4) : a = 2 := by
  by_cases ha : a ≤ 2
  · by_contra hne
    have hp : 2 ^ a ≤ 2 := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 1 by omega)
    omega
  · have hp : 8 ≤ 2 ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
    omega

/-- Complete classification of positive two-node accelerated Collatz cycles.
The nodes need not be assumed odd: the equations and positive exponents suffice.
This is an independent subtheorem, not a proof of the parent conjecture. -/
theorem classification {m n a b : ℕ}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    (3 * m + 1 = 2 ^ a * n ∧ 3 * n + 1 = 2 ^ b * m) ↔
      m = 1 ∧ n = 1 ∧ a = 2 ∧ b = 2 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hnodes : m = 1 ∧ n = 1 := by
      rcases le_total m n with hmn | hnm
      · exact ordered_nodes hm hn ha hb hmn h₁ h₂
      · exact (ordered_nodes hn hm hb ha hnm h₂ h₁).symm
    rcases hnodes with ⟨rfl, rfl⟩
    norm_num at h₁ h₂
    exact ⟨rfl, rfl, exponent_eq_two h₁.symm, exponent_eq_two h₂.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

end CollatzConjecture.TwoOddCycle

-- Check the original parent name is still available, without using its unproved theorem.
#check @_root_.CollatzConjecture.collatz_conjecture

-- Fully expanded independent target, using the root namespace.
example {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    (3 * m + 1 = 2 ^ a * n ∧ 3 * n + 1 = 2 ^ b * m) ↔
      m = 1 ∧ n = 1 ∧ a = 2 ∧ b = 2 :=
  @_root_.CollatzConjecture.TwoOddCycle.classification m n a b hm hn ha hb
#print axioms CollatzConjecture.TwoOddCycle.classification
