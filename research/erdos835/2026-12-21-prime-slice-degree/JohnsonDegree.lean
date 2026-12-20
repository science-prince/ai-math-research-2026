import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset

open Finset
namespace JohnsonDegree

theorem extension_card {α : Type} [Fintype α] [DecidableEq α] (B S : Finset α) :
    (Sᶜ.filter (fun a => B ⊆ insert a S)).card + B.card * (if B ⊆ S then 1 else 0) =
      Sᶜ.card * (if B ⊆ S then 1 else 0) + (B.filter (fun b => B.erase b ⊆ S)).card := by
  by_cases h : B ⊆ S
  · have e₁ : Sᶜ.filter (fun a => B ⊆ insert a S) = Sᶜ :=
      filter_true_of_mem (fun a _ => h.trans (subset_insert a S))
    have e₂ : B.filter (fun b => B.erase b ⊆ S) = B :=
      filter_true_of_mem (fun b _ => (erase_subset b B).trans h)
    simp [h, e₁, e₂]
  · have e : Sᶜ.filter (fun a => B ⊆ insert a S) = B.filter (fun b => B.erase b ⊆ S) := by
      ext a
      simp only [mem_filter, mem_compl]
      constructor
      · rintro ⟨an, ha⟩
        refine ⟨?_, ?_⟩
        · by_contra hn
          apply h
          intro b hb
          rcases mem_insert.mp (ha hb) with rfl | hs
          · exact (hn hb).elim
          · exact hs
        · intro b hb
          rcases mem_insert.mp (ha (mem_erase.mp hb).2) with he | hs
          · exact ((mem_erase.mp hb).1 he).elim
          · exact hs
      · rintro ⟨ha, hb⟩
        refine ⟨?_, ?_⟩
        · intro hs
          apply h
          intro b bm
          by_cases he : b = a
          · simpa [he] using hs
          · exact hb (mem_erase.mpr ⟨he, bm⟩)
        · rw [← insert_erase ha]
          exact insert_subset_insert a hb
    simp [h, e]

theorem eigen_mod (p i : Int) :
    ((p-2-i)*(p-i)-i) - i*(i+1) = p*(p-2-2*i) := by grind

theorem lift_monomial {α : Type} [DecidableEq α] (p d : Nat)
    (R S : Finset α) (hr : R.card ≤ d) (x : ZMod p) :
    (∑ B ∈ S.powersetCard d, if R ⊆ B then x else 0) =
      if R ⊆ S then (Nat.choose (S.card - R.card) (d - R.card) : ZMod p)*x else 0 := by
  by_cases h : R ⊆ S
  · rw [if_pos h, ← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.card_filter_powersetCard_subset R S d h hr]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro B hB
    apply if_neg
    intro hRB
    exact h (hRB.trans (Finset.mem_powersetCard.mp hB).1)

theorem star_monomial {α : Type} [Fintype α] [DecidableEq α] (p : Nat)
    (B S : Finset α) (hp : Sᶜ.card = p) (x : ZMod p) :
    (∑ a ∈ Sᶜ, if B ⊆ insert a S then x else 0) =
      (∑ b ∈ B, if B.erase b ⊆ S then x else 0)
      - if B ⊆ S then (B.card : ZMod p)*x else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h := extension_card B S
  rw [hp] at h
  by_cases hh : B ⊆ S
  · simp only [if_pos hh, mul_one] at h ⊢
    have he := congrArg (fun n : Nat => (n : ZMod p)) h
    push_cast at he
    simp only [ZMod.natCast_self, zero_add] at he
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← he, add_mul, add_sub_cancel_right]
  · simp only [if_neg hh, mul_zero, add_zero, zero_add] at h ⊢
    simp only [Finset.sum_const, nsmul_eq_mul, sub_zero]
    rw [h]

theorem star_layer {α : Type} [Fintype α] [DecidableEq α] (p d : Nat)
    (A S : Finset α) (hp : Sᶜ.card = p) (w : Finset α → ZMod p) :
    (∑ a ∈ Sᶜ, ∑ B ∈ A.powersetCard d, if B ⊆ insert a S then w B else 0) =
      (∑ B ∈ A.powersetCard d, ∑ b ∈ B, if B.erase b ⊆ S then w B else 0) -
        (d : ZMod p)*(∑ B ∈ A.powersetCard d, if B ⊆ S then w B else 0) := by
  rw [Finset.sum_comm]
  simp_rw [star_monomial p _ S hp]
  rw [Finset.sum_sub_distrib]
  congr 1
  have hmul (I : Finset (Finset α)) (f : Finset α → ZMod p) :
      (∑ B ∈ I, (d : ZMod p)*f B) = (d : ZMod p)*(∑ B ∈ I, f B) := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert B I hB hI => simp [Finset.sum_insert, hB, hI, mul_add]
  rw [← hmul]
  apply Finset.sum_congr rfl
  intro B hB
  rw [(Finset.mem_powersetCard.mp hB).2]
  split <;> simp_all

theorem no_prime_dvd_factorial {p : Nat} (hp : p.Prime) :
    ∀ n : Nat, n < p → ¬ p ∣ n.factorial := by
  intro n
  induction n with
  | zero => intro _; simpa using hp.not_dvd_one
  | succ n ih =>
    intro h
    rw [Nat.factorial_succ, hp.dvd_mul]
    rintro (h₁ | h₂)
    · exact (Nat.not_le_of_lt h) (Nat.le_of_dvd (Nat.succ_pos n) h₁)
    · exact ih (Nat.lt_of_succ_lt h) h₂

theorem choose_cast_ne_zero {p n k : Nat} (hp : p.Prime) (h : k ≤ n) (hn : n < p) :
    (Nat.choose n k : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff (Nat.choose n k) p).mp hz
  apply (no_prime_dvd_factorial hp n hn)
  rw [← Nat.choose_mul_factorial_mul_factorial h]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

theorem insert_sum {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (d : Nat) (S : Finset α) (a : α) (ha : a ∉ S) (w : Finset α → R) :
    (∑ B ∈ (insert a S).powersetCard (d+1), w B) =
        (∑ B ∈ S.powersetCard (d+1), w B) +
        (∑ B ∈ S.powersetCard d, w (insert a B)) := by
  rw [Finset.powersetCard_succ_insert ha]
  have hdis : Disjoint (S.powersetCard (d+1)) ((S.powersetCard d).image (insert a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro T hT him
    obtain ⟨U, _, hU⟩ := Finset.mem_image.mp him
    have hm : a ∈ T := hU ▸ Finset.mem_insert_self a U
    exact ha ((Finset.mem_powersetCard.mp hT).1 hm)
  rw [Finset.sum_union hdis, Finset.sum_image]
  intro B hB C hC h
  have hBn : a ∉ B := fun x => ha ((Finset.mem_powersetCard.mp hB).1 x)
  have hCn : a ∉ C := fun x => ha ((Finset.mem_powersetCard.mp hC).1 x)
  have he := congrArg (fun T : Finset α => T.erase a) h
  simpa [Finset.erase_insert hBn, Finset.erase_insert hCn] using he

theorem exchange_sum {α R : Type} [DecidableEq α] [AddCommMonoid R] [IsCancelAdd R]
    (d : Nat) (S : Finset α) (a b : α) (ha : a ∉ S) (hb : b ∉ S) (w : Finset α → R)
    (h : (∑ B ∈ (insert a S).powersetCard (d+1), w B) =
         (∑ B ∈ (insert b S).powersetCard (d+1), w B)) :
    (∑ B ∈ S.powersetCard d, w (insert a B)) =
      (∑ B ∈ S.powersetCard d, w (insert b B)) := by
  rw [insert_sum d S a ha w, insert_sum d S b hb w] at h
  exact add_left_cancel h

#print axioms insert_sum
#print axioms exchange_sum
#print axioms choose_cast_ne_zero
#print axioms star_layer
#print axioms lift_monomial
#print axioms star_monomial
#print axioms extension_card
#print axioms eigen_mod
end JohnsonDegree
