import OMAStatements.S_mo_131787

-- SPDX-License-Identifier: Apache-2.0
-- The LCA closure of k vertices of a rooted tree has at most 2k - 1 vertices.
-- Source: Esben, https://mathoverflow.net/questions/131787. Statement by @zarnab222-dev (#118535).
-- Short proof by @science-prince. Earlier arguments in lefttosolve2/open-math-agents:
-- @zarnab222-dev #118549, @AndrewG179 #164566 (also @1-13rm0d #267958),
-- @mjkang-estrella #172763 and @xor2k #187310. We work with the binary image itself.

open Finset OMA.S_mo_131787

/-- A single round is final, even in an infinite tree. -/
theorem OMA.tree_bound {α : Type} [DecidableEq α] [SemilatticeInf α]
    (h : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) (hs : S.Nonempty) :
    lcaStep (lcaStep S) = lcaStep S ∧ (lcaStep S).card < 2 * S.card := by
  have cmp (a b c : α) : a ⊓ b ≤ a ⊓ c ∨ a ⊓ c ≤ a ⊓ b :=
    (h a).total (show a ⊓ b ∈ Set.Iic a from inf_le_left) (show a ⊓ c ∈ Set.Iic a from inf_le_left)
  have tri (a b c : α) : a ⊓ b ⊓ c = a ⊓ b ∨ a ⊓ b ⊓ c = a ⊓ c := by
    rcases cmp a b c with e | e
    · exact .inl (inf_eq_left.mpr (e.trans inf_le_right))
    · right
      rw [inf_right_comm, inf_eq_left.mpr (e.trans inf_le_right)]
  have step : lcaStep S = image₂ (· ⊓ ·) S S :=
    union_eq_right.mpr fun x hx => mem_image₂.mpr ⟨x, hx, x, hx, inf_idem x⟩
  rw [step]
  clear step
  constructor
  · have keep : ∀ x ∈ image₂ (· ⊓ ·) S S, ∀ y ∈ S, x ⊓ y ∈ image₂ (· ⊓ ·) S S := by
      intro x hx y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.mp hx
      rcases tri a b y with e | e
      · rw [e]
        exact mem_image₂_of_mem ha hb
      · rw [e]
        exact mem_image₂_of_mem ha hy
    apply union_eq_left.mpr
    apply image₂_subset_iff.mpr
    intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.mp hy
    rw [← inf_assoc]
    exact keep _ (keep x hx a ha) b hb
  · induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s ha hs ih =>
      obtain ⟨b, hb, hm⟩ := exists_maximalFor (a ⊓ ·) s hs
      -- For y in s, meeting with b fixes a ⊓ y. Re-anchor the triple at b.
      let T := insert (a ⊓ b) (image₂ (· ⊓ ·) s s)
      have add (y : α) (hy : y ∈ s) : a ⊓ y ∈ insert a T := by
        have le : a ⊓ y ≤ a ⊓ b := (cmp a y b).elim id (hm hy)
        have e := tri b a y
        rw [inf_comm b a, inf_right_comm, inf_eq_left.mpr (le.trans inf_le_right)] at e
        apply mem_insert_of_mem
        rcases e with e | e
        · exact mem_insert.mpr (.inl e)
        · rw [e]
          exact mem_insert_of_mem (mem_image₂_of_mem hb hy)
      have sub : image₂ (· ⊓ ·) (s.cons a ha) (s.cons a ha) ⊆ insert a T := by
        apply image₂_subset_iff.mpr
        intro x hx y hy
        rcases mem_cons.mp hx with rfl | h₁ <;> rcases mem_cons.mp hy with rfl | h₂
        · simp
        · exact add _ h₂
        · rw [inf_comm]
          exact add _ h₁
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_image₂_of_mem h₁ h₂))
      refine (card_le_card sub).trans_lt ((card_insert_le a T).trans_lt ?_)
      have ht : T.card ≤ (image₂ (· ⊓ ·) s s).card + 1 := card_insert_le _ _
      rw [card_cons]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ h S hs m
  obtain ⟨fix, bound⟩ := OMA.tree_bound h S hs
  cases m with
  | zero =>
    change S.card ≤ _
    omega
  | succ m =>
    rw [Function.iterate_succ_apply, Function.iterate_fixed fix]
    omega
