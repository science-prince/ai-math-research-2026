import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Coset.Card

/-!
# Solvable-normal descent for the Frobenius equality problem

It is enough to prove the subgroup conclusion for finite groups with no nontrivial solvable
normal subgroup. H1 is the independent extension step; H2 is the remaining radical-free case.
A counterexample of smallest cardinality cannot admit a nontrivial solvable normal subgroup,
since the quotient is strictly smaller. The trivial group is handled directly.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2

/-- The conclusion lifts from the quotient through an arbitrary solvable normal subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Group.IsSolvable N],
    (∀ m : ℕ, 0 < m → m ∣ Nat.card (G ⧸ N) → {x : G ⧸ N | x ^ m = 1}.ncard = m →
      ∃ H : Subgroup (G ⧸ N), Nat.card H = m) →
    ∀ n : ℕ, 0 < n → n ∣ Nat.card G → {x : G | x ^ n = 1}.ncard = n →
      ∃ H : Subgroup G, Nat.card H = n

/-- The unresolved radical-free, nontrivial part of the subgroup conclusion. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
    ∀ n : ℕ, 0 < n → n ∣ Nat.card G → {x : G | x ^ n = 1}.ncard = n →
      ∃ H : Subgroup G, Nat.card H = n

theorem main : H1 → H2 →
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3.H2 := by
  intro lift radicalFree
  classical
  have exactAll : ∀ k : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = k →
      ∀ n : ℕ, 0 < n → n ∣ Nat.card G → {x : G | x ^ n = 1}.ncard = n →
        ∃ H : Subgroup G, Nat.card H = n := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro G _ _ hk
      by_cases subs : Subsingleton G
      · letI := subs
        intro n _ hd _
        have hcard : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨subs,⟨1⟩⟩
        have hn1 : n = 1 := Nat.dvd_one.mp (hcard ▸ hd)
        exact ⟨⊥, by rw [hn1]; simp⟩
      · letI : Nontrivial G := not_subsingleton_iff_nontrivial.mp subs
        by_cases hasNormal : ∃ N : Subgroup G, N.Normal ∧ Group.IsSolvable N ∧ N ≠ ⊥
        · obtain ⟨N, hn, hs, hne⟩ := hasNormal
          letI : N.Normal := hn
          letI : Group.IsSolvable N := hs
          have hOne : 1 < Nat.card N := (N.one_lt_card_iff_ne_bot).mpr hne
          have hsmall : Nat.card (G ⧸ N) < k := by
            have mul := Nat.mul_lt_mul_of_pos_left hOne (Nat.card_pos (α := G ⧸ N))
            rw [mul_one, ← N.card_eq_card_quotient_mul_card_subgroup, hk] at mul
            exact mul
          exact lift G N (ih _ hsmall _ rfl)
        · apply radicalFree G
          intro N hn hs
          by_contra hne
          exact hasNormal ⟨N, hn, hs, hne⟩
  intro G _ _ _ n hp hd hc
  exact exactAll (Nat.card G) G rfl n hp
    (by simpa only [Nat.card_eq_fintype_card] using hd) hc

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3_H2_R2
