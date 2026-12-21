import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

namespace SteinerR44

/-- Shared six-sets detect a collision of two nine-sets, without using an orbit enumeration. -/
theorem collision_iff_shared_six {α : Type} [DecidableEq α] (a b : Finset α) :
    6 ≤ (a ∩ b).card ↔ ∃ s : Finset α, s.card = 6 ∧ s ⊆ a ∧ s ⊆ b := by
  constructor
  · intro h
    obtain ⟨s, hsub, hc⟩ := Finset.exists_subset_card_eq h
    exact ⟨s, hc, hsub.trans Finset.inter_subset_left, hsub.trans Finset.inter_subset_right⟩
  · rintro ⟨s, hc, ha, hb⟩
    simpa only [hc] using Finset.card_le_card (show s ⊆ a ∩ b from fun _ h => Finset.mem_inter.mpr ⟨ha h, hb h⟩)

/-- Requiring the smaller point in the first part yields all 35 unordered four/four splits. -/
theorem two_orbit_partition_count : Nat.choose 7 3 = 35 := by decide

end SteinerR44

#print axioms SteinerR44.collision_iff_shared_six
#print axioms SteinerR44.two_orbit_partition_count
