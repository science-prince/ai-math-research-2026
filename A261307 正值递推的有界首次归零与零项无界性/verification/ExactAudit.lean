import FormalConjectures.OEIS.«261307»

/-
Copyright 2026 WZMStudio (science-prince). Apache-2.0.
Independent supporting results for A261307; the prime-value conjecture remains open.
-/

namespace OeisA261307.Excursions

theorem step (n : ℕ) (hn : 0 < n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (7 * n + 6) : ℤ)) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem positive_step (n : ℕ) (hn : 0 < n) (ha : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (7 * n + 6) := by
  rw [step n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  rfl

theorem positive_decrease (n : ℕ) (hn : 0 < n) (ha : 0 < a n) :
    a (n + 1) < a n := by
  rw [positive_step n hn ha]
  have hg := Nat.gcd_pos_of_pos_left (7 * n + 6) ha
  omega

theorem zero_within (v : ℕ) :
    ∀ n : ℕ, 0 < n → a n ≤ v → ∃ t : ℕ, t ≤ v ∧ a (n + t) = 0 := by
  induction v with
  | zero =>
      intro n hn hv
      exact ⟨0, le_rfl, by simpa using Nat.eq_zero_of_le_zero hv⟩
  | succ v ih =>
      intro n hn hv
      by_cases hz : a n = 0
      · exact ⟨0, by omega, by simpa using hz⟩
      have hs := positive_decrease n hn (by omega)
      obtain ⟨t, ht, hzero⟩ := ih (n + 1) (by omega) (by omega)
      refine ⟨t + 1, by omega, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hzero

theorem first_zero (n : ℕ) (hn : 0 < n) (ha : 0 < a n) :
    ∃ t : ℕ, 0 < t ∧ t ≤ a n ∧ a (n + t) = 0 ∧
      ∀ k : ℕ, k < t → 0 < a (n + k) := by
  obtain ⟨s, hs, hzero⟩ := zero_within (a n) n hn le_rfl
  have hex : ∃ t : ℕ, a (n + t) = 0 := ⟨s, hzero⟩
  refine ⟨Nat.find hex, ?_, (Nat.find_min' hex hzero).trans hs, Nat.find_spec hex, ?_⟩
  · have hne : Nat.find hex ≠ 0 := by
      intro h
      have hz := Nat.find_spec hex
      rw [h, Nat.add_zero] at hz
      omega
    omega
  · intro k hk
    have hne := Nat.find_min hex hk
    omega

theorem sum_of_decrements (n t : ℕ) (hn : 0 < n) :
    (∀ k : ℕ, k < t → 0 < a (n + k)) →
    a (n + t) + ∑ k ∈ Finset.range t, Nat.gcd (a (n + k)) (7 * (n + k) + 6) = a n := by
  induction t with
  | zero => simp
  | succ t ih =>
      intro hp
      have hi := ih (fun k hk => hp k (by omega))
      have hpos := hp t (by omega)
      have hg := Nat.gcd_le_left (7 * (n + t) + 6) hpos
      have hs := positive_step (n + t) (by omega) hpos
      rw [Finset.sum_range_succ]
      rw [show n + (t + 1) = (n + t) + 1 by omega, hs]
      omega

theorem first_zero_decrement_sum (n : ℕ) (hn : 0 < n) (ha : 0 < a n) :
    ∃ t : ℕ, 0 < t ∧ t ≤ a n ∧ a (n + t) = 0 ∧
      (∀ k : ℕ, k < t → 0 < a (n + k)) ∧
      (∑ k ∈ Finset.range t, Nat.gcd (a (n + k)) (7 * (n + k) + 6)) = a n := by
  obtain ⟨t, ht, hbound, hz, hp⟩ := first_zero n hn ha
  refine ⟨t, ht, hbound, hz, hp, ?_⟩
  simpa [hz] using sum_of_decrements n t hn hp

theorem unbounded_zeros (N : ℕ) : ∃ n : ℕ, N < n ∧ a n = 0 := by
  obtain ⟨t, ht, hz⟩ := zero_within (a (N + 1)) (N + 1) (by omega) le_rfl
  exact ⟨N + 1 + t, by omega, hz⟩

end OeisA261307.Excursions


example : (type_of% @_root_.OeisA261307.conjecture) =
    (∀ n : ℕ, 2 < n → OeisA261307.a n = 0 → Nat.Prime (7 * n + 6)) := rfl

example : ∀ n : ℕ, 0 < n → 0 < OeisA261307.a n →
    ∃ t : ℕ, 0 < t ∧ t ≤ OeisA261307.a n ∧ OeisA261307.a (n + t) = 0 ∧
      ∀ k : ℕ, k < t → 0 < OeisA261307.a (n + k) :=
  @_root_.OeisA261307.Excursions.first_zero

example : ∀ n : ℕ, 0 < n → 0 < OeisA261307.a n →
    ∃ t : ℕ, 0 < t ∧ t ≤ OeisA261307.a n ∧ OeisA261307.a (n + t) = 0 ∧
      (∀ k : ℕ, k < t → 0 < OeisA261307.a (n + k)) ∧
      (∑ k ∈ Finset.range t, Nat.gcd (OeisA261307.a (n + k)) (7 * (n + k) + 6)) =
        OeisA261307.a n :=
  @_root_.OeisA261307.Excursions.first_zero_decrement_sum

example : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ OeisA261307.a n = 0 :=
  @_root_.OeisA261307.Excursions.unbounded_zeros
#print axioms OeisA261307.Excursions.step
#print axioms OeisA261307.Excursions.positive_step
#print axioms OeisA261307.Excursions.positive_decrease
#print axioms OeisA261307.Excursions.zero_within
#print axioms OeisA261307.Excursions.first_zero
#print axioms OeisA261307.Excursions.sum_of_decrements
#print axioms OeisA261307.Excursions.first_zero_decrement_sum
#print axioms OeisA261307.Excursions.unbounded_zeros
