/-
Copyright 2026 The Formal Conjectures Authors, the Left to Solve contributors,
and science-prince (WZMStudio).
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.

Adapted from the pinned Formal Conjectures definition block and the existing
Left to Solve proof; the present contribution shortens its injection argument.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Rosen sequence counting lower bound

Standalone semantic version of `Erdos954.erdos_954.variants.lower`.
Definitions and base lemmas are copied from Formal Conjectures commit 9097e2f90e66
with only the category attributes removed. The exact-target submission is in `proofs/`.
See NOTICE and docs/PROVENANCE.md for the proof's earlier contributors.
-/

namespace Erdos954

/-- `pairCount a m n` is the number of pairs `(i, j)` with `0 ≤ i ≤ j ≤ m`, `1 ≤ j` and
`a i + a j ≤ n`. -/
def pairCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n).card

/-- Stage `k` of the construction of Rosen's sequence: `rosenAux k i = a_i` for `i ≤ k + 1`.

Stage `0` holds `a_0 = 0` and `a_1 = 1` (the value `1` at the unused indices `i ≥ 2` is a
placeholder). Stage `k + 1` appends `a_{k+2}`, the least `n` such that the number of pairs
`(i, j)` with `0 ≤ i ≤ j ≤ k + 1`, `1 ≤ j` and `a_i + a_j ≤ n` is less than `n`. This count is
below `(k + 2) ^ 2`, so the set is nonempty and `sInf` is a genuine minimum. -/
noncomputable def rosenAux : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 0 else 1
  | k + 1 => fun i =>
      if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i

/-- Rosen's sequence $a_0=0$, $a_1=1$, $a_{k+1}=\min\{n : \#\{(i,j) : 0\le i\le j\le k,\ j\ge 1,
a_i+a_j\le n\} < n\}$. It begins $0,1,3,5,9,13,17,24,31,38,45,\ldots$ -/
noncomputable def rosen (k : ℕ) : ℕ := rosenAux k k

/-- The number of solutions of $a_i+a_j\le x$ with $0\le i\le j$ and $j\ge 1$, over the whole
sequence `rosen`. The sequence is strictly increasing with `rosen 0 = 0`, so `rosen j ≥ j`.
Hence a pair with `rosen i + rosen j ≤ x` has `j ≤ x`, and counting the pairs with `j ≤ x`
counts all solutions. -/
noncomputable def solutionCount (x : ℕ) : ℕ := pairCount rosen x x

theorem rosen_zero : rosen 0 = 0 := by
  decide

theorem rosen_one : rosen 1 = 1 := by
  decide

end Erdos954


open Erdos954

lemma OMA.rosenAux_succ_of_ne (k i : ℕ) (h : i ≠ k + 2) :
    rosenAux (k + 1) i = rosenAux k i := by
  exact if_neg h

lemma OMA.rosenAux_stable : ∀ k i : ℕ, i ≤ k + 1 → rosenAux k i = rosen i := by
  intro k
  induction k with
  | zero =>
    intro i hi
    interval_cases i <;> rfl
  | succ k ih =>
    intro i hi
    by_cases h : i = k + 2
    · subst i
      exact (OMA.rosenAux_succ_of_ne (k + 1) (k + 2) (by omega)).symm
    · exact (OMA.rosenAux_succ_of_ne k i h).trans (ih i (by omega))

lemma OMA.rosen_add_two (k : ℕ) :
    rosen (k + 2) = sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} := by
  rw [← OMA.rosenAux_stable (k + 1) (k + 2) (by omega)]
  exact if_pos rfl

-- The same pair persists when the index bound grows and all earlier terms are copied.
lemma OMA.pairCount_le {a b : ℕ → ℕ} {m m' : ℕ} (hm : m ≤ m')
    (eq : ∀ i, i ≤ m → a i = b i) (n : ℕ) : pairCount a m n ≤ pairCount b m' n := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  obtain ⟨⟨hi, hj⟩, horder, hpos, hsum⟩ := hp
  exact ⟨⟨by omega, by omega⟩, horder, hpos,
    by simpa only [eq p.1 (by omega), eq p.2 (by omega)] using hsum⟩

lemma OMA.le_pairCount (a : ℕ → ℕ) (x : ℕ) (h0 : a 0 = 0)
    (h : ∀ j, 1 ≤ j → j ≤ x → a j ≤ x) : x ≤ pairCount a x x := by
  unfold pairCount
  calc
    x = (Finset.Icc 1 x).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn (fun j => (0, j))
      (by
        intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        simp [h0, h j h1 h2, h1, h2, Nat.lt_succ_iff])
      (by intro i hi j hj e; exact congrArg Prod.snd e)

theorem OMA.solution : (∀ x : ℕ, x ≤ Erdos954.solutionCount x) := by
  intro x
  change x ≤ pairCount rosen x x
  by_contra hlt
  have hx : pairCount rosen x x < x := Nat.lt_of_not_le hlt
  apply hlt
  apply OMA.le_pairCount rosen x rosen_zero
  intro j hj₁ hj₂
  by_cases hj : j = 1
  · simpa [hj, rosen_one] using hj₂
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    rw [OMA.rosen_add_two k]
    apply Nat.sInf_le
    exact lt_of_le_of_lt (OMA.pairCount_le (by omega : k + 1 ≤ x) (OMA.rosenAux_stable k) x) hx
