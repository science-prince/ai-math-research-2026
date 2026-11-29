import Mathlib

namespace Erdos292

def A : Set ℕ :=
  {n | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ m ∈ S, (1 : ℚ) / m = 1}

end Erdos292


open Finset in
theorem OMA.solution : ∀ n ∈ Erdos292.A, 1 < n → 2 * n ∈ Erdos292.A := by
  rintro n ⟨S, hS, hn, hs⟩ h
  simp at hs
  have h1 : 1 ∉ S := fun c => by
    simpa [hs] using single_lt_sum (f := fun k : ℕ => (1 : ℚ) / k) h.ne' c hn
      (by positivity) (by simp)
  refine ⟨insert 2 (S.image (2 * ·)), by grind, by simp [hn], ?_⟩
  rw [sum_insert (by simpa using h1), sum_image (by simp)]
  norm_num [← sum_mul, hs]
