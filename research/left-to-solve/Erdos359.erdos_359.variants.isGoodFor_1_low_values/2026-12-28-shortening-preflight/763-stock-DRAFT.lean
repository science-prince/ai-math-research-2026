import FormalConjectures.ErdosProblems.«359»

/- Original: @carl2sheriff. The compact finite certificate goes back to
   @MMexicann (#94853), with prior shortenings by Riccardo Trezzi,
   @PianothShaveck, and @science-prince. This version uses typed strong
   recursion and transfers the finite certificate by interval congruence. -/
open Finset
private def B (i : ℕ) : ℕ := [1,2,4,5,8,10,14,15].getD i 0
private lemma P : ∀ j < 7, B j < B (j+1) ∧
    (∀ b ≤ j, ∀ a ≤ b, B (j+1) ≠ ∑ i ∈ Icc a b, B i) ∧
    ∀ m < B (j+1), B j < m → ∃ b ≤ j, ∃ a ≤ b, m = ∑ i ∈ Icc a b, B i := by decide

theorem OMA.solution : type_of% @Erdos359.erdos_359.variants.isGoodFor_1_low_values := by
  intro A hA
  have H (i) : i ≤ 7 → A i = B i := by
    refine Nat.caseStrongRecOn i (fun _ => hA.1) ?_
    intro j ih hj
    obtain ⟨p,q,r⟩ := P j hj
    have h (i) (hi : i ≤ j) := ih i hi (by omega)
    have k a b (s : Icc a b ⊆ Iic j) : ∑ i ∈ Icc a b, A i = ∑ i ∈ Icc a b, B i :=
      sum_congr rfl fun i hi => h i (mem_Iic.mp (s hi))
    refine (hA.2.2 j).unique ⟨⟨by grind,?_⟩,?_⟩
    · intro a b s
      grind [subset_iff,mem_Iic,right_mem_Icc,Icc_eq_empty_of_lt,sum_empty]
    · rintro m ⟨hm,t⟩
      grind [subset_iff,mem_Iic,mem_Icc]
  rw [show Set.Iic 7 = {0,1,2,3,4,5,6,7} by ext; simp; omega]
  simp [Set.image_insert_eq,H,B]
