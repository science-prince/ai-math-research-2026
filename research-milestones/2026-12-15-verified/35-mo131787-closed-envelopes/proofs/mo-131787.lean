import OMAStatements.S_mo_131787

-- Credit: @science-prince
-- Maintain a closed envelope. Adjoining x projects the old envelope onto
-- the ancestor chain of x. Any two distinct projections have the lower
-- one already in the envelope, so the projection adds at most one point.
open Finset OMA.S_mo_131787

variable {α : Type} [DecidableEq α] [SemilatticeInf α]

private theorem envelope (h : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x))
    (S : Finset α) (hs : S.Nonempty) :
    ∃ C : Finset α, S ⊆ C ∧ C.card ≤ 2 * S.card - 1 ∧
      ∀ a ∈ C, ∀ b ∈ C, a ⊓ b ∈ C := by
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty hs).elim
  | insert x S hx ih =>
    by_cases s : S.Nonempty
    · obtain ⟨C, sub, count, cl⟩ := ih s
      let P := C.image (x ⊓ ·)
      have small : (P \ C).card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu v hv
        obtain ⟨hu, nu⟩ := mem_sdiff.mp hu
        obtain ⟨hv, nv⟩ := mem_sdiff.mp hv
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
        have flip (i j : α) (hi : i ∈ C) (hj : j ∈ C)
            (n : x ⊓ i ∉ C) (e : x ⊓ i ≤ x ⊓ j) : x ⊓ j ≤ x ⊓ i := by
          rcases (h j).total (show x ⊓ j ∈ Set.Iic j from inf_le_right)
              (show i ⊓ j ∈ Set.Iic j from inf_le_right) with f | f
          · exact le_inf inf_le_left (f.trans inf_le_left)
          · have eq : x ⊓ i = i ⊓ j :=
              le_antisymm (le_inf inf_le_right (e.trans inf_le_right))
                (le_inf (f.trans inf_le_left) inf_le_left)
            exact (n (eq.symm ▸ cl i hi j hj)).elim
        rcases (h x).total (show x ⊓ a ∈ Set.Iic x from inf_le_left)
            (show x ⊓ b ∈ Set.Iic x from inf_le_left) with e | e
        · exact le_antisymm e (flip a b ha hb nu e)
        · exact le_antisymm (flip b a hb ha nv e) e
      let D := insert x (P ∪ C)
      have old {a} (ha : a ∈ C) : a ∈ D :=
        mem_insert.mpr (.inr (mem_union.mpr (.inr ha)))
      have proj {a} (ha : a ∈ C) : x ⊓ a ∈ D :=
        mem_insert.mpr (.inr (mem_union.mpr (.inl (mem_image_of_mem (x ⊓ ·) ha))))
      refine ⟨D, ?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_insert_self ..
        · exact old (sub ha)
      · have u := card_sdiff_add_card P C
        have v := card_insert_le x (P ∪ C)
        have t := s.card_pos
        rw [card_insert_of_notMem hx]
        unfold D
        omega
      · intro a ha b hb
        simp only [D, P, mem_insert, mem_union, mem_image] at ha hb
        rcases ha with rfl | ⟨i, hi, rfl⟩ | hi <;> rcases hb with rfl | ⟨j, hj, rfl⟩ | hj
        · rw [inf_idem]; exact mem_insert_self ..
        · rw [inf_left_idem]; exact proj hj
        · exact proj hj
        · rw [inf_comm, inf_left_idem]; exact proj hi
        · rw [inf_inf_inf_comm, inf_idem]; exact proj (cl i hi j hj)
        · rw [inf_assoc]; exact proj (cl i hi _ hj)
        · rw [inf_comm]; exact proj hi
        · rw [inf_left_comm]; exact proj (cl _ hi j hj)
        · exact old (cl _ hi _ hj)
    · rw [not_nonempty_iff_eq_empty.mp s]
      exact ⟨{x}, by simp, by simp, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ h S hs m
  obtain ⟨C, sub, count, cl⟩ := envelope h S hs
  refine (card_le_card ?_).trans count
  induction m with
  | zero => exact sub
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact ih hz
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
      exact cl _ (ih (mem_product.mp hp).1) _ (ih (mem_product.mp hp).2)
