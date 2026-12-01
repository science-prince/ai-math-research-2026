import StrictHall
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Incidence counting bridge for finite uniform clause families.

A family is intersection-closed inside `C` if every clause of `C` intersecting
one of its clauses already belongs to that family. Suppose every clause has
`k` elements and every element belongs to at most `k` clauses. A nonexpanding
subfamily is necessarily intersection-closed and all its elements have global
degree exactly `k`. Thus a low-degree element in every nonempty closed
subfamily forces strict Hall expansion, and hence Property B.

The requested three-uniform, maximum-degree-three statements are given with
fully expanded hypotheses at the end. No finiteness of the ambient type is
required. This proves a sufficient condition, not the full Erdős 151 conjecture.
-/

open Finset
open scoped BigOperators

namespace Erdos151Incidence

variable {α : Type*} [DecidableEq α]

/-- Number of clauses of `C` containing `x`. -/
def degree (C : Finset (Finset α)) (x : α) : ℕ :=
  (C.filter (fun a => x ∈ a)).card

/-- Closure under intersection with clauses of the full family `C`.
The assertion `D ⊆ C` is kept as a separate hypothesis. -/
def IntersectionClosed (C D : Finset (Finset α)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ C, ¬ Disjoint a b → b ∈ D

/-- Count clause-element incidences first by elements and then by clauses. -/
theorem sum_degree_eq_sum_card (S : Finset (Finset α)) :
    (∑ x ∈ S.biUnion id, degree S x) = ∑ a ∈ S, a.card := by
  classical
  have hfilter (a : Finset α) (ha : a ∈ S) :
      (S.biUnion id).filter (fun x => x ∈ a) = a := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun hx => ⟨mem_biUnion.mpr ⟨a, ha, hx⟩, hx⟩⟩
  calc
    (∑ x ∈ S.biUnion id, degree S x) =
        ∑ a ∈ S, ((S.biUnion id).filter (fun x => x ∈ a)).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := S) (t := S.biUnion id) (fun (a : Finset α) (x : α) => x ∈ a)).symm
    _ = ∑ a ∈ S, a.card := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hfilter a ha]

/-- Passing to a subfamily cannot increase an element's incidence degree. -/
theorem degree_mono {S C : Finset (Finset α)} (hSC : S ⊆ C) (x : α) :
    degree S x ≤ degree C x := by
  apply Finset.card_le_card
  intro a ha
  exact mem_filter.mpr ⟨hSC (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

/-- Equality-case bridge: a nonexpanding uniform subfamily must be a union
of regular incidence components. All degrees in the conclusion are measured
in the full family `C`, rather than merely in `S`. -/
theorem closed_and_regular_of_nonexpanding
    (C : Finset (Finset α)) (k : ℕ)
    (huniform : ∀ a ∈ C, a.card = k)
    (hdegree : ∀ x : α, degree C x ≤ k)
    (S : Finset (Finset α)) (hSC : S ⊆ C)
    (hcard : (S.biUnion id).card ≤ S.card) :
    IntersectionClosed C S ∧ ∀ x ∈ S.biUnion id, degree C x = k := by
  classical
  have hsum : (∑ x ∈ S.biUnion id, degree S x) = S.card * k := by
    rw [sum_degree_eq_sum_card]
    exact Finset.sum_const_nat (fun a ha => huniform a (hSC ha))
  have hupper (x : α) : degree S x ≤ k :=
    (degree_mono hSC x).trans (hdegree x)
  have htotal : (∑ _x ∈ S.biUnion id, k) ≤ ∑ x ∈ S.biUnion id, degree S x := by
    calc
      (∑ _x ∈ S.biUnion id, k) = (S.biUnion id).card * k := by simp
      _ ≤ S.card * k := Nat.mul_le_mul_right k hcard
      _ = ∑ x ∈ S.biUnion id, degree S x := hsum.symm
  have hsatS : ∀ x ∈ S.biUnion id, degree S x = k := by
    intro x hx
    apply Nat.le_antisymm (hupper x)
    by_contra hnot
    have hlt : degree S x < k := Nat.lt_of_not_ge hnot
    have hsumlt : (∑ y ∈ S.biUnion id, degree S y) < ∑ _y ∈ S.biUnion id, k :=
      Finset.sum_lt_sum (fun y _hy => hupper y) ⟨x, hx, hlt⟩
    exact (not_lt_of_ge htotal) hsumlt
  have hsatC : ∀ x ∈ S.biUnion id, degree C x = k := by
    intro x hx
    apply Nat.le_antisymm (hdegree x)
    exact (hsatS x hx).symm.le.trans (degree_mono hSC x)
  refine ⟨?_, hsatC⟩
  intro a ha b hb hinter
  obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp hinter
  have hx : x ∈ S.biUnion id := mem_biUnion.mpr ⟨a, ha, hxa⟩
  have hfilters : S.filter (fun c => x ∈ c) = C.filter (fun c => x ∈ c) := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      exact mem_filter.mpr ⟨hSC (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩
    · change degree C x ≤ degree S x
      rw [hsatC x hx, hsatS x hx]
  have hbf : b ∈ C.filter (fun c => x ∈ c) := mem_filter.mpr ⟨hb, hxb⟩
  rw [← hfilters] at hbf
  exact (mem_filter.mp hbf).1

/-- Strict Hall follows from uniformity, the incidence degree bound, and
a global low-degree element in each nonempty intersection-closed subfamily.
Strict Hall is a conclusion here, not an assumed hypothesis. -/
theorem strict_hall_of_uniform_degree_bound
    (C : Finset (Finset α)) (k : ℕ)
    (huniform : ∀ a ∈ C, a.card = k)
    (hdegree : ∀ x : α, degree C x ≤ k)
    (hdefect : ∀ D : Finset (Finset α), D ⊆ C → D.Nonempty →
      IntersectionClosed C D → ∃ x ∈ D.biUnion id, degree C x < k) :
    ∀ S : Finset (Finset α), S ⊆ C → S.Nonempty →
      S.card < (S.biUnion id).card := by
  intro S hSC hSne
  by_contra hnot
  obtain ⟨hclosed, hregular⟩ :=
    closed_and_regular_of_nonexpanding C k huniform hdegree S hSC
      (Nat.le_of_not_gt hnot)
  obtain ⟨x, hx, hlt⟩ := hdefect S hSC hSne hclosed
  exact (Nat.ne_of_lt hlt) (hregular x hx)

/-- Apply the previously verified strict Hall coloring theorem to this
incidence condition. Every clause contains elements of two different colors. -/
theorem coloring_of_uniform_degree_bound
    (C : Finset (Finset α)) (k : ℕ)
    (huniform : ∀ a ∈ C, a.card = k)
    (hdegree : ∀ x : α, degree C x ≤ k)
    (hdefect : ∀ D : Finset (Finset α), D ⊆ C → D.Nonempty →
      IntersectionClosed C D → ∃ x ∈ D.biUnion id, degree C x < k) :
    ∃ c : α → Bool, ∀ a ∈ C, ∃ x ∈ a, ∃ y ∈ a, c x ≠ c y := by
  exact Erdos151Scout.coloring_of_strict_hall C
    (strict_hall_of_uniform_degree_bound C k huniform hdegree hdefect)

/-- Requested three-uniform statement with all combinatorial hypotheses
written explicitly. Each nonempty subfamily has more elements than clauses. -/
theorem strict_hall_of_three_uniform_degree_le_three
    (C : Finset (Finset α))
    (hthree : ∀ a ∈ C, a.card = 3)
    (hdegree : ∀ x : α, (C.filter (fun a => x ∈ a)).card ≤ 3)
    (hdefect : ∀ D : Finset (Finset α), D ⊆ C → D.Nonempty →
      (∀ a ∈ D, ∀ b ∈ C, ¬ Disjoint a b → b ∈ D) →
      ∃ x ∈ D.biUnion id, (C.filter (fun a => x ∈ a)).card < 3) :
    ∀ S : Finset (Finset α), S ⊆ C → S.Nonempty →
      S.card < (S.biUnion id).card := by
  exact strict_hall_of_uniform_degree_bound C 3 hthree hdegree hdefect

/-- A subcubic three-uniform family with no regular incidence component has
Property B, using the explicit intersection-closed low-degree hypothesis. -/
theorem coloring_of_three_uniform_degree_le_three
    (C : Finset (Finset α))
    (hthree : ∀ a ∈ C, a.card = 3)
    (hdegree : ∀ x : α, (C.filter (fun a => x ∈ a)).card ≤ 3)
    (hdefect : ∀ D : Finset (Finset α), D ⊆ C → D.Nonempty →
      (∀ a ∈ D, ∀ b ∈ C, ¬ Disjoint a b → b ∈ D) →
      ∃ x ∈ D.biUnion id, (C.filter (fun a => x ∈ a)).card < 3) :
    ∃ c : α → Bool, ∀ a ∈ C, ∃ x ∈ a, ∃ y ∈ a, c x ≠ c y := by
  exact Erdos151Scout.coloring_of_strict_hall C
    (strict_hall_of_three_uniform_degree_le_three C hthree hdegree hdefect)

end Erdos151Incidence

-- Audit during the same locked invocation that checks this source.
#print axioms Erdos151Incidence.sum_degree_eq_sum_card
#print axioms Erdos151Incidence.degree_mono
#print axioms Erdos151Incidence.closed_and_regular_of_nonexpanding
#print axioms Erdos151Incidence.strict_hall_of_uniform_degree_bound
#print axioms Erdos151Incidence.coloring_of_uniform_degree_bound
#print axioms Erdos151Incidence.strict_hall_of_three_uniform_degree_le_three
#print axioms Erdos151Incidence.coloring_of_three_uniform_degree_le_three
