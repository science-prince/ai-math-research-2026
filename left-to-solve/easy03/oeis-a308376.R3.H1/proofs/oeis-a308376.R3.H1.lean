import OMAReductions.R_oeis_a308376_R3

theorem OMA.solution : OMA.R_oeis_a308376_R3.H1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨2, 2, by decide, by decide, by decide, by decide, by decide, ?_⟩
    exact ⟨2, rfl⟩
  · intro p hp hp3 t ⟨x, hx0, hxt⟩
    have : Fact p.Prime := ⟨hp⟩
    have hxinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have hkx : 1 ≤ x.val := by
      rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
      intro h0
      apply hx0
      rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
    have hmx : 1 ≤ (x⁻¹).val := by
      rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
      intro h0
      apply hxinv0
      rw [← ZMod.natCast_zmod_val (x⁻¹), h0, Nat.cast_zero]
    have hkp : x.val ≤ p - 1 := Nat.le_pred_of_lt (ZMod.val_lt x)
    have hmp : (x⁻¹).val ≤ p - 1 := Nat.le_pred_of_lt (ZMod.val_lt (x⁻¹))
    refine ⟨x.val, (x⁻¹).val, hkx, hkp, hmx, hmp, ?_, hxt⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_inv_cancel₀ hx0]
