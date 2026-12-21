import Mathlib.Data.Finset.Card
import Std.Tactic

namespace MarginalPalette
open Finset

theorem outsideCover {V C : Type} [DecidableEq V] [DecidableEq C]
    (S : Finset V) (comp : V → C) (adj : V → V → Prop) [DecidableRel adj]
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      comp x ≠ comp y → comp x ≠ comp z → comp y ≠ comp z →
      ¬ adj x y → adj x z ∨ adj y z)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hc : comp x ≠ comp y) (hn : ¬ adj x y) :
    (S.filter fun z => comp x ≠ comp z ∧ comp y ≠ comp z) ⊆
      (S.filter (adj x)) ∪ (S.filter (adj y)) := by
  intro z hz
  obtain ⟨hzS,hxz,hyz⟩ := Finset.mem_filter.mp hz
  rcases h x hx y hy z hzS hc hxz hyz hn with h1|h2
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS,h1⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzS,h2⟩)

theorem coverCounts {V : Type} [DecidableEq V] (U N M : Finset V)
    (h : U ⊆ N ∪ M) : U.card ≤ N.card + M.card :=
  (Finset.card_le_card h).trans (Finset.card_union_le N M)

theorem coverSaturated {V : Type} [DecidableEq V] (U N M : Finset V)
    (h : U ⊆ N ∪ M) (he : N.card + M.card ≤ U.card) :
    N ⊆ U ∧ M ⊆ U := by
  have hh : U = N ∪ M := Finset.eq_of_subset_of_card_le h
    ((Finset.card_union_le _ _).trans he)
  rw [hh]
  exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩

theorem outsideCount {V : Type} [DecidableEq V] (S C D : Finset V)
    (hc : C ⊆ S) (hd : D ⊆ S) (h : Disjoint C D) :
    (S \ (C ∪ D)).card + C.card + D.card = S.card := by
  have hsub : C ∪ D ⊆ S := Finset.union_subset hc hd
  have h1 := Finset.card_sdiff_of_subset hsub
  have h2 := Finset.card_union_of_disjoint h
  have h3 := Finset.card_le_card hsub
  omega

theorem balancedBudget {s l r f : Nat} (hl : l ≤ s) (hr : r ≤ s)
    (ht : l + r + f ≤ 2*s) :
    ∃ i ≤ f, l + i ≤ s ∧ r + (f-i) ≤ s := by
  refine ⟨r+f-s, ?_, ?_, ?_⟩ <;> omega

theorem antipairOpposite {s c d k l : Nat} (hs : 2 ≤ s)
    (hc : c = 2) (hd : d = 2 ∨ d = 4)
    (hk : k ≤ 2*s-2) (hl : l ≤ 2*s-2)
    (ht : 4*s+2 ≤ c+d+k+l) :
    d = 4 ∧ k = 2*s-2 ∧ l = 2*s-2 := by
  rcases hd with h | h <;> omega

theorem hasTwoEdgeStar {s p q : Nat} (h : p + 2*q = 2*s+1) :
    p % 2 = 1 ∧ 1 ≤ p := by omega

theorem antiUnionCounts {s q d : Nat} (hs : 2 ≤ s)
    (h : 4*q = (4*s+2)-2-d) (hd : d=2*s-2) :
    4*q = 2*s+2 ∧ 4*(q-1) = d ∧ q ≤ s ∧ (4*s+2)-4*q = 2*s := by
  omega

theorem antipoolNoExtra {s n : Nat} (h : 2*s-2 ≤ n) (h' : n ≤ 2*s-2) :
    n = 2*s-2 := by omega

theorem threeRemovedCovers {s m : Nat} (hs : 2 ≤ s) (hm : m = 2*s+1) :
    m-3 = 2*(s-1) := by omega

theorem p3c4MandatoryCost {s p q : Nat} (h : 2*p+4*q = 4*s+2) :
    p+2*q > 2*s ∧ p % 2 = 1 := by omega

theorem removeLargeStar {s e k : Nat} (h : e ≤ 4*s+2)
    (hk : 3 ≤ k) : e-k ≤ 4*s-1 := by omega

theorem residualContrast {s a n t : Nat} (hs : s+1=a) (nT : n+t = 4*s+2)
    (hn : n= 2*s+2) : t = 2*a-2 := by omega

theorem twoStarsTight {s k l : Nat} (hs : 1 ≤ s)
    (hk : k ≤ 2*s-1) (hl : l ≤ 2*s-1)
    (ht : 4*s+2 ≤ 4+k+l) :
    k = 2*s-1 ∧ l=2*s-1 := by omega

theorem antiFragmentEven {n l r : Nat} (hn : n=2 ∨ n=4)
    (h : l+r=n) (hl : l=0 ∨ 2≤l) (hr : r=0 ∨ 2≤r) :
    l%2=0 ∧ r%2=0 := by
  rcases hn with h1|h1 <;> rcases hl with h2|h2 <;> rcases hr with h3|h3 <;> omega

theorem oddNeighborhoodImpossible {s n : Nat} (hs : 1 ≤ s)
    (h : n=2*s-1) (he : n%2=0) : False := by omega

#print axioms MarginalPalette.twoStarsTight
#print axioms MarginalPalette.antiFragmentEven
#print axioms MarginalPalette.oddNeighborhoodImpossible
#print axioms MarginalPalette.outsideCover
#print axioms MarginalPalette.coverCounts
#print axioms MarginalPalette.coverSaturated
#print axioms MarginalPalette.outsideCount
#print axioms MarginalPalette.balancedBudget
#print axioms MarginalPalette.antipairOpposite
#print axioms MarginalPalette.hasTwoEdgeStar
#print axioms MarginalPalette.antiUnionCounts
#print axioms MarginalPalette.antipoolNoExtra
#print axioms MarginalPalette.threeRemovedCovers
#print axioms MarginalPalette.p3c4MandatoryCost
#print axioms MarginalPalette.removeLargeStar
#print axioms MarginalPalette.residualContrast
end MarginalPalette
