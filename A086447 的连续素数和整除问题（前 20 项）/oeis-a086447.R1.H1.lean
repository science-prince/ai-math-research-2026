import OMAReductions.R_oeis_a086447_R1

-- A086447, first twenty terms. Credit: @science-prince.
-- Statement by cjchaffin, reduction by Blueteeth0711. See also derek1403 (#272552)
-- and damred (#274955) for the finite witnesses and the prime-counting approach.
-- Generate the primes in Lean and certify every smaller positive length too.

namespace A086447
open OMA.S_oeis_a086447

def p (n : ℕ) : ℕ :=
  ((List.range 458).filter fun x => decide x.Prime).getD (n - 1) 0

def k (n : ℕ) : ℕ :=
  [0, 2, 2, 6, 6, 6, 6, 4, 8, 4, 30, 7, 31, 37, 67, 22, 60, 46, 38, 69, 13].getD n 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem lookup (m : ℕ) (hm : m ≤ 88) : prime m = p m := by
  have tab : ∀ i ≤ 88, (p i).Prime ∧ Nat.count Nat.Prime (p i) = i - 1 := by
    decide +kernel
  obtain ⟨hp, hc⟩ := tab m hm
  exact (congrArg (Nat.nth Nat.Prime) hc.symm).trans (Nat.nth_count hp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem earliest (n : ℕ) (hn : 1 ≤ n) (h : n ≤ 20) :
    0 < k n ∧ ∀ j ≤ k n, 0 < j →
      ((prime n ∣ ∑ i ∈ Finset.Icc 1 j, prime (n + i)) ↔ j = k n) := by
  have cert : ∀ m ≤ 20, 1 ≤ m → 0 < k m ∧ m + k m ≤ 88 ∧
      ∀ j ≤ k m, 0 < j → ((p m ∣ ∑ i ∈ Finset.Icc 1 j, p (m + i)) ↔ j = k m) := by
    decide +kernel
  obtain ⟨hk, bound, test⟩ := cert n h hn
  refine ⟨hk, fun j hj hj' => ?_⟩
  rw [lookup n (by omega), Finset.sum_congr rfl (fun i hi => lookup (n + i)
    (by have := (Finset.mem_Icc.mp hi).2; omega))]
  exact test j hj hj'

end A086447

open A086447 in
theorem OMA.solution : OMA.R_oeis_a086447_R1.H1 := by
  intro n hn h
  obtain ⟨hk, test⟩ := earliest n hn h
  exact ⟨k n, hk, (test _ le_rfl hk).2 rfl⟩
