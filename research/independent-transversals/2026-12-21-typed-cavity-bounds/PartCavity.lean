import Std

namespace PartCavityReplay

/-- Clearing denominators in k/(4(k−1)) ≤ 3/8. -/
theorem untyped_root_margin (k : Nat) (hk : 3 ≤ k) :
    2 * k + 3 ≤ 3 * k := by omega

theorem number_of_middle_deletions (n : Nat) (hn : 4 ≤ n) :
    1 + (n - 4) + 3 = n := by omega

theorem uniform_quotient_constants :
    8 - 2*3 = 2 ∧ 8 - 3*1 = 5 := by decide

theorem heavy_light_constants :
    9*4*8 = 32*3*3 ∧ 16*3*19*16 = 57*8*32 := by decide

theorem strengthened_ratio_fixture :
    3*6 ≤ 5*5 ∧ 180+25+36 ≤ 300 := by decide

end PartCavityReplay

#print axioms PartCavityReplay.untyped_root_margin
#print axioms PartCavityReplay.number_of_middle_deletions
#print axioms PartCavityReplay.uniform_quotient_constants
#print axioms PartCavityReplay.heavy_light_constants
#print axioms PartCavityReplay.strengthened_ratio_fixture
