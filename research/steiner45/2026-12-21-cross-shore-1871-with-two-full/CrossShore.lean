import Mathlib.Data.Finset.Card

namespace CrossShore
open Finset

-- Pointwise membership in three regions suffices; disjointness is unnecessary for
-- this upper bound. Actual witnesses use a disjoint invariant partition.
theorem card_inter_le_region_sum {α : Type*} [DecidableEq α]
    (a b r x y : Finset α)
    (h : ∀ v ∈ a ∩ b, v ∈ r ∨ v ∈ x ∨ v ∈ y) :
    (a ∩ b).card ≤
      min (a ∩ r).card (b ∩ r).card + (b ∩ x).card + (a ∩ y).card := by
  let w := a ∩ b
  let wr := w ∩ r
  let wx := w ∩ x
  let wy := w ∩ y
  have hs : w ⊆ wr ∪ wx ∪ wy := by
    intro v hv
    rcases h v hv with hr | hx | hy
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv, hr⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv, hx⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hv, hy⟩)
  have hwr1 : wr.card ≤ (a ∩ r).card := card_le_card fun _ hv =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp hv).2⟩
  have hwr2 : wr.card ≤ (b ∩ r).card := card_le_card fun _ hv =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2⟩
  have hwx : wx.card ≤ (b ∩ x).card := card_le_card fun _ hv =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2, (mem_inter.mp hv).2⟩
  have hwy : wy.card ≤ (a ∩ y).card := card_le_card fun _ hv =>
    mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp hv).2⟩
  have hmin : wr.card ≤ min (a ∩ r).card (b ∩ r).card :=
    le_min hwr1 hwr2
  have h1 := card_le_card hs
  have h2 := card_union_le (wr ∪ wx) wy
  have h3 := card_union_le wr wx
  change w.card ≤ _
  omega

theorem low_spill {α : Type*} [DecidableEq α] (a b r x y : Finset α)
    (h : ∀ v ∈ a ∩ b, v ∈ r ∨ v ∈ x ∨ v ∈ y)
    (i j : ℕ) (ha : (a ∩ r).card + i = 4) (hb : (b ∩ r).card + j = 4)
    (hi : (a ∩ y).card = i) (hj : (b ∩ x).card = j) :
    (a ∩ b).card ≤ 4 + min i j := by
  have ht := card_inter_le_region_sum a b r x y h
  omega

theorem one_low_spill {α : Type*} [DecidableEq α] (a b r x y : Finset α)
    (h : ∀ v ∈ a ∩ b, v ∈ r ∨ v ∈ x ∨ v ∈ y)
    (i j : ℕ) (ha : (a ∩ r).card + i = 4) (hb : (b ∩ r).card + j = 4)
    (hi : (a ∩ y).card = i) (hj : (b ∩ x).card = j)
    (hl : i ≤ 1 ∨ j ≤ 1) : (a ∩ b).card ≤ 5 := by
  have hh := low_spill a b r x y h i j ha hb hi hj
  omega

#print axioms CrossShore.one_low_spill
end CrossShore
