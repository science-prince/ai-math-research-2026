import OMAStatements.S_oeis_a073023

-- OEIS A073023 (https://oeis.org/A073023). Statement and witness: @eltociear (#22436).
-- First disproof: @Genbox (#27847). Earlier shortenings: @tjgksruf9801 (#37304)
-- and @romechenko (#55299). The same baseline appears in @VashaTS's #58792.
-- Credit: @science-prince (shorter disproof). Square both sides at n = 102.
-- The proposed strict inequality would give 1061208 < 1050625.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073023.main) := fun h => by
  have := pow_lt_pow_left₀ (h 102 (by decide)) (by positivity) two_ne_zero
  rw [show ∑ k ∈ Finset.Icc 1 102, OMA.S_oeis_a073023.a k = 1025 by decide +kernel,
    ← Real.rpow_mul_natCast (by positivity)] at this
  norm_num at this
