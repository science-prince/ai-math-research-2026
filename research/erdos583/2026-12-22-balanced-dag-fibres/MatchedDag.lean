import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace MatchedDag583

def trace {α : Type} : List (α → Option α) → α → Option α
  | [], x => some x
  | f :: fs, x => (f x).bind (trace fs)

def PartialInj {α : Type} (f : α → Option α) : Prop :=
  ∀ ⦃x y z⦄, f x = some z → f y = some z → x = y

theorem trace_partialInj {α : Type} (fs : List (α → Option α))
    (hi : ∀ f ∈ fs, PartialInj f) :
    PartialInj (trace fs) := by
  induction fs with
  | nil =>
      intro x y z hx hy
      exact Option.some.inj (hx.trans hy.symm)
  | cons f fs ih =>
      have hf : PartialInj f := hi f (by simp)
      have htail : PartialInj (trace fs) := ih (by
        intro g hg
        exact hi g (by simp [hg]))
      intro x y z hx hy
      cases ex : f x with
      | none => simp [trace, ex] at hx
      | some u =>
          cases ey : f y with
          | none => simp [trace, ey] at hy
          | some v =>
              have et : u = v := htail (by simpa [trace, ex] using hx)
                (by simpa [trace, ey] using hy)
              exact hf ex (by simpa [et] using ey)

theorem route_collision_forces_distinct {α : Type} {fs gs : List (α → Option α)}
    {x y z : α} (hi : ∀ f ∈ fs, PartialInj f) (hxy : x ≠ y)
    (hx : trace fs x = some z) (hy : trace gs y = some z) : fs ≠ gs := by
  intro h
  subst gs
  exact hxy (trace_partialInj fs hi hx hy)

theorem arrivals_le_route_count {α : Type} (S : Finset α)
    (R : Finset (List (α → Option α))) (route : α → List (α → Option α))
    (z : α) (hmap : ∀ x ∈ S, route x ∈ R)
    (ht : ∀ x ∈ S, trace (route x) x = some z)
    (hi : ∀ x ∈ S, ∀ f ∈ route x, PartialInj f) :
    S.card ≤ R.card := by
  refine Finset.card_le_card_of_injOn route hmap ?_
  intro x hx y hy e
  have hx' : x ∈ S := hx
  have hy' : y ∈ S := hy
  apply trace_partialInj (route x) (hi x hx') (ht x hx')
  rw [e]
  exact ht y hy'

theorem other_arrivals_le {α : Type} [DecidableEq α] {S : Finset α} {x : α} {r : ℕ}
    (hx : x ∈ S) (h : S.card ≤ r) : (S.erase x).card ≤ r - 1 := by
  have he := Finset.card_erase_add_one hx
  omega

theorem track_union_bound {α β : Type} [DecidableEq α]
    (C : Finset α) (W : Finset β) (A : β → Finset α) (b : β → ℕ)
    (hC : C ⊆ W.biUnion A) (hA : ∀ v ∈ W, (A v).card ≤ b v) :
    C.card ≤ ∑ v ∈ W, b v := by
  apply (Finset.card_le_card hC).trans
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum hA

theorem increasing_levels_simple {α : Type} (level : α → ℕ) (xs : List α)
    (h : xs.Pairwise fun x y => level x < level y) : xs.Nodup := by
  exact h.imp (by intro x y hlt heq; subst y; exact Nat.lt_irrefl _ hlt)

theorem disjoint_grafts_simple {α : Type} (left body right : List α)
    (hl : left.Nodup) (hb : body.Nodup) (hr : right.Nodup)
    (hlb : ∀ x ∈ left, ∀ y ∈ body, x ≠ y)
    (hbr : ∀ x ∈ body, ∀ y ∈ right, x ≠ y)
    (hlr : ∀ x ∈ left, ∀ y ∈ right, x ≠ y) :
    (left.reverse ++ body ++ right).Nodup := by
  have hrev : left.reverse.Nodup := by simpa using hl
  rw [List.append_assoc]
  apply List.nodup_append.mpr
  refine ⟨hrev, List.nodup_append.mpr ⟨hb, hr, hbr⟩, ?_⟩
  intro x hx y hy
  have hxl : x ∈ left := by simpa using hx
  rw [List.mem_append] at hy
  exact hy.elim (fun h => hlb x hxl y h) (fun h => hlr x hxl y h)

theorem surplus_at_most_one (a b : ℕ) (h : b ≤ a + 1) :
    b - min a b ≤ 1 := by omega

theorem balance_eligibility_monotone {before after move : ℕ} (h : after ≤ before + 1)
    (hmove : move ≤ after) : after - move ≤ before + move + 1 := by omega

theorem blocked_initial {inside outside actualBefore actualAfter : ℕ}
    (h : outside + 1 < inside) (hb : actualBefore ≤ outside)
    (ha : inside ≤ actualAfter) :
    actualBefore + 1 < actualAfter := by omega

theorem contact_bound (a b c d : Bool) (hac : ¬ (a = true ∧ d = true))
    (hbd : ¬ (b = true ∧ c = true)) :
    a.toNat + b.toNat + c.toNat + d.toNat ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem maximal_matching_augmentation_budget {m k da db : ℕ}
    (h : k < m) (ha : m ≤ da) (hb : m ≤ db) :
    2 * k < da + db := by omega

theorem even_clique_pair_budget (m blocked degree : ℕ)
    (h : blocked < m) (hcount : blocked + degree + 1 = 2*m) :
    m ≤ degree := by omega

theorem dense_diamonds_with_isolated_port_obstruction {d s : ℕ}
    (hd : 6 ≤ d) :
    (3*d + 5)*s < (4*d - 1)*s + 7 := by
  have he : 3*d + 5 ≤ 4*d - 1 := by omega
  have hle := Nat.mul_le_mul_right s he
  omega

theorem butterfly_dense_budget {d s w : ℕ} (hd : 3 ≤ d) (hp : 0 < w*s) :
    (d+1)*w*s < (2*d-1)*w*s := by
  have he : d+1 < 2*d-1 := by omega
  simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right he hp

#print axioms trace_partialInj
#print axioms route_collision_forces_distinct
#print axioms arrivals_le_route_count
#print axioms other_arrivals_le
#print axioms track_union_bound
#print axioms increasing_levels_simple
#print axioms disjoint_grafts_simple
#print axioms surplus_at_most_one
#print axioms balance_eligibility_monotone
#print axioms blocked_initial
#print axioms contact_bound
#print axioms maximal_matching_augmentation_budget
#print axioms even_clique_pair_budget
#print axioms dense_diamonds_with_isolated_port_obstruction
#print axioms butterfly_dense_budget

end MatchedDag583
