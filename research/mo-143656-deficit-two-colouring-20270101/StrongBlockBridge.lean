import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! The finite degree and stitch lemmas behind the heavy-block transfer.
The external strong choice theorem and the padding argument are not imported. -/
open Finset
open scoped BigOperators

namespace StrongBlockBridge

variable {E A B : Type*} [DecidableEq E] [DecidableEq A] [DecidableEq B]

def fiber (L : Fin 3 → E → A) (R : Finset E) (i : Fin 3) (x : E) : Finset E :=
  R.filter fun y => L i y = L i x

def exterior (L : Fin 3 → E → A) (R : Finset E) (p : E → B) (x : E) : Finset E :=
  R.filter fun y => p y ≠ p x ∧ ∃ i, L i y = L i x

theorem outside_degree (L : Fin 3 → E → A) (R : Finset E) (p : E → B)
    (x : E) (hx : x ∈ R)
    (hclose : ∀ i, 3 ≤ (fiber L R i x).card →
      ∀ y ∈ fiber L R i x, p y = p x)
    (hbig : ∃ i, 3 ≤ (fiber L R i x).card) :
    (exterior L R p x).card ≤ 2 := by
  classical
  let F i := (fiber L R i x).filter fun y => p y ≠ p x
  obtain ⟨j, hj⟩ := hbig
  have hF (i : Fin 3) : (F i).card ≤ 1 := by
    by_cases hb : 3 ≤ (fiber L R i x).card
    · have he : F i = ∅ := by
        ext y
        simp only [F, mem_filter, notMem_empty, iff_false]
        exact fun h => h.2 (hclose i hb y h.1)
      simp [he]
    · have ss : F i ⊆ (fiber L R i x).erase x := by
        intro y hy
        have hh := mem_filter.1 hy
        exact mem_erase.2 ⟨fun e => hh.2 (congrArg p e), hh.1⟩
      have hm : x ∈ fiber L R i x := mem_filter.2 ⟨hx, rfl⟩
      exact (card_le_card ss).trans (by rw [card_erase_of_mem hm]; omega)
  have sub : exterior L R p x ⊆ (univ.erase j).biUnion F := by
    intro y hy
    obtain ⟨hyR, hne, i, hi⟩ := mem_filter.1 hy
    have hyF : y ∈ fiber L R i x := mem_filter.2 ⟨hyR, hi⟩
    have hij : i ≠ j := fun h => hne (hclose j hj y (h ▸ hyF))
    exact mem_biUnion.2 ⟨i, mem_erase.2 ⟨hij, mem_univ _⟩, mem_filter.2 ⟨hyF, hne⟩⟩
  calc
    _ ≤ ((univ.erase j).biUnion F).card := card_le_card sub
    _ ≤ ∑ i ∈ univ.erase j, (F i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ (univ.erase j), 1 := sum_le_sum fun i _ => hF i
    _ = 2 := by simp [card_erase_of_mem (mem_univ j)]

theorem stitch (L : Fin 3 → E → A) (S M N : Finset E) (g : E → Fin 4)
    (hm : ∀ ⦃v w⦄, v ∈ M → w ∈ M → v ≠ w → ∀ i, L i v ≠ L i w)
    (hn : ∀ ⦃v w⦄, v ∈ N → w ∈ N → v ≠ w → ∀ i, L i v ≠ L i w)
    (hg : ∀ ⦃v w⦄, v ∈ S → w ∈ S → v ∉ M → w ∉ M → v ∉ N → w ∉ N →
      v ≠ w → ∀ i, L i v = L i w → g v ≠ g w) :
    ∃ c : E → Nat, (∀ v, c v < 6) ∧
      ∀ ⦃v w⦄, v ∈ S → w ∈ S → v ≠ w → ∀ i, L i v = L i w → c v ≠ c w := by
  classical
  let c (v : E) : Nat := if v ∈ M then 4 else if v ∈ N then 5 else (g v).val
  refine ⟨c, fun v => ?_, ?_⟩
  · have := (g v).isLt
    dsimp [c]
    split_ifs <;> omega
  · intro v w hv hw hne i he
    have av := (g v).isLt
    have aw := (g w).isLt
    by_cases vm : v ∈ M <;> by_cases wm : w ∈ M <;>
      by_cases vn : v ∈ N <;> by_cases wn : w ∈ N
    all_goals
      first
      | exact (hm vm wm hne i he).elim
      | exact (hn vn wn hne i he).elim
      | simpa [c, vm, wm, vn, wn] using
          (show (g v).val ≠ (g w).val from fun h =>
            hg hv hw vm wm vn wn hne i he (Fin.ext h))
      | simp [c, vm, wm, vn, wn] <;> omega

end StrongBlockBridge

#print axioms StrongBlockBridge.outside_degree
#print axioms StrongBlockBridge.stitch
