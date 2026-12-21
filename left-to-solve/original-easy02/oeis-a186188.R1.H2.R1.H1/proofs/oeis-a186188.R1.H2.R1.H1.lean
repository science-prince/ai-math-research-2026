import OMAReductions.R_oeis_a186188_R1_H2_R1

section

open OMA.S_oeis_a186188 OMA.R_oeis_a186188_R1 OMA.R_oeis_a186188_R1_H2_R1

private lemma kol_one : kol 1 = 1 := by decide

private lemma kol_two : kol 2 = 2 := by decide

theorem OMA.solution : OMA.R_oeis_a186188_R1_H2_R1.H1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m n hmn
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))
  · intro n hn
    have hss : (Finset.Icc 1 n).filter (fun k => kol k = 1) ⊂ Finset.Icc 1 n := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
      simp [kol_two]
    have hlt := Finset.card_lt_card hss
    simpa [A156077, Nat.card_Icc] using hlt

end
