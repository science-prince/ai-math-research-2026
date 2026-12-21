import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Lean.Elab.Tactic.Omega

namespace LinkBudget
open Finset

theorem count_rearrange {l c D r : ℕ} (hl : l ≤ c) (hc : c ≤ D)
    (hr : l+r ≤ D) (h : l*(D-c) ≤ c*(D-(l+r))) :
    c*r ≤ (c-l)*D := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_add] at h
  rw [Nat.sub_mul]
  have h1 : l*c ≤ l*D := Nat.mul_le_mul_left _ hc
  have h2 : c*(l+r) ≤ c*D := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add] at h2
  have h3 : l*D ≤ c*D := Nat.mul_le_mul_right _ hl
  rw [Nat.mul_comm l c] at h
  omega

theorem one_witness_impossible {V : Type} [DecidableEq V]
    (A B Q : Finset V) (u : V) (r : ℕ) (hr : 3 ≤ r)
    (A_nonempty : A.Nonempty) (adj : V → V → Prop) [DecidableRel adj]
    (aw : ∀ x ∈ A, ∃ q ∈ Q, adj x q)
    (bw : ∀ y ∈ B, ∃ q ∈ Q, adj y q)
    (nocross : ∀ x ∈ A, ∀ y ∈ B, ∀ q ∈ Q, adj x q → adj y q → ¬adj x y)
    (budget : ∀ x ∈ A, r ≤ ((insert u (B ∪ Q)).filter (adj x)).card) :
    2 ≤ Q.card := by
  by_contra! ht
  obtain ⟨x,hx⟩ := A_nonempty
  obtain ⟨q,hq,hxq⟩ := aw x hx
  have singleton : Q = {q} := by
    symm
    apply (Finset.eq_of_subset_of_card_le _ _)
    · exact singleton_subset_iff.mpr hq
    · simp
      omega
  have none : ∀ y ∈ B, ¬adj x y := by
    intro y hy
    obtain ⟨q', hq', hyq'⟩ := bw y hy
    have hq'eq : q' = q := by simpa [singleton] using hq'
    subst q'
    exact nocross x hx y hy q hq hxq hyq'
  have small : (insert u (B ∪ Q)).filter (adj x) ⊆ {u,q} := by
    intro y hy
    have hadj := (mem_filter.mp hy).2
    rcases mem_insert.mp (mem_filter.mp hy).1 with he | hm
    · simp [he]
    · rcases mem_union.mp hm with hb' | hq'
      · exact (none y hb' hadj).elim
      · simp only [singleton, mem_singleton] at hq'
        simp [hq']
  have hs := card_le_card small
  have ht' : ({u,q} : Finset V).card ≤ 2 := by
    rw [show (2 : ℕ) = ({q} : Finset V).card + 1 by simp]
    exact card_insert_le _ _
  have hb' := budget x hx
  omega

theorem pair_budget {c r D : ℕ} (h : c*r + 2 * c.choose 2 ≤ D) :
    c*(r+c-1) ≤ D := by
  cases c with
  | zero => simp
  | succ c =>
    cases c with
    | zero => simpa using h
    | succ c =>
      have formula : 2 * (c+2).choose 2 = (c+2)*(c+1) := by
        rw [Nat.choose_two_right]
        apply Nat.mul_div_cancel'
        rw [show c+2-1 = c+1 by omega]
        by_cases hd : 2 ∣ c+2
        · obtain ⟨m,hm⟩ := hd
          refine ⟨m*(c+1), ?_⟩
          rw [hm, Nat.mul_assoc]
        · have h' : 2 ∣ c+1 := by omega
          obtain ⟨m,hm⟩ := h'
          refine ⟨m*(c+2), ?_⟩
          rw [Nat.mul_comm (c+2) (c+1), hm, Nat.mul_assoc]
      have h' : (c+2)*r + (c+2)*(c+1) ≤ D := by simpa [formula] using h
      have he : (c+2)*(r+(c+2)-1) = (c+2)*r + (c+2)*(c+1) := by
        rw [show r+(c+2)-1 = r+(c+1) by omega, Nat.mul_add]
      change (c+2)*(r+(c+2)-1) ≤ D
      rw [he]
      exact h'

theorem strict_two_side {r x y : ℕ} (hr : 4 ≤ r) (hx : r-2 ≤ x)
    (hy : r-2 ≤ y) (hsize : x+y = r-1) : False := by omega

theorem branch_three {D : ℕ} (h : 3*5 + 2*(3:ℕ).choose 2 ≤ D) : 21 ≤ D := by
  have he : 3*5 + 2*(3:ℕ).choose 2 = 21 := by decide
  simpa [he] using h

theorem prior_link_three {P W D r : ℕ} (h1 : 6 ≤ W)
    (h2 : 6*r+12 ≤ 2*P+W) (h3 : P+W ≤ D) : 3*(r+3) ≤ D := by omega

end LinkBudget
#print axioms LinkBudget.count_rearrange
#print axioms LinkBudget.one_witness_impossible
#print axioms LinkBudget.pair_budget
#print axioms LinkBudget.strict_two_side
#print axioms LinkBudget.branch_three

#print axioms LinkBudget.prior_link_three
