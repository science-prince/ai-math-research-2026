import Mathlib.Data.Finset.Card
import Std.Tactic

open Finset

namespace SeparatorParity628

theorem singletonMissImpossible (s m d : Nat)
    (hs : 1 ≤ s) (hm : 2*s+1 ≤ m) (hd : d ≤ 2*s-1) (hcover : m ≤ d+1) : False := by
  omega

theorem largeMissMustBeFour {s m d k : Nat}
    (hs : 1 ≤ s) (hm : 2*s+2 ≤ m) (hd : d ≤ 2*s-1) (hk : k ≤ 4)
    (hcover : m ≤ d+k) (hdiagonal : 3 ≤ k → m+1 ≤ d+k) :
    k = 4 ∧ m = 2*s+2 := by
  have h3 : 3 ≤ k := by omega
  have hd' := hdiagonal h3
  omega

theorem parityFourBlocks {s q : Nat} (hs : s % 2 = 0)
    (hm : 2*s+2 = 4*q) : False := by
  omega

theorem parityOneTriple {s q : Nat} (hs : s % 2 = 0)
    (hm : 2*s+1 = 3+4*q) : False := by
  omega

theorem oddTripleBlockCount {s p q r : Nat}
    (hm : 2*s+1 = 2*p+3*q+4*r) : q % 2 = 1 := by
  omega

theorem twoOrThreeMissSaturates {s m d k i : Nat}
    (hm : m = 2*s+1) (hk : (k = 2 ∧ i = 0) ∨ (k = 3 ∧ i = 1))
    (hs : 1 ≤ s) (hc : m+i ≤ d+k) (hd : d ≤ 2*s-1) :
    d = 2*s-1 ∧ m+i=d+k := by
  rcases hk with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega

theorem saturatedHasNoExtra {V : Type*} [DecidableEq V]
    {A E N : Finset V} (he : E ⊆ A) (hn : E ⊆ N) (hcard : N.card ≤ E.card) :
    N ⊆ A := by
  have h : E = N := Finset.eq_of_subset_of_card_le hn hcard
  rwa [← h]

theorem swappedVerticesStayInBlock {V C : Type*} [DecidableEq V]
    (part : V → C) {A B N : Finset V} {y : V} (hN : N ⊆ A)
    (hforce : ∀ w ∈ B, part w ≠ part y → w ∈ N) :
    ∀ w ∈ B \ A, part w = part y := by
  intro w hw
  obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp hw
  by_contra hh
  exact hA (hN (hforce w hB hh))

theorem swapDisjointBlocks {V C : Type*} [DecidableEq V]
    (part : V → C) {A B : Finset V} {c d : C} (hcd : c ≠ d)
    (hc : ∀ w ∈ B \ A, part w = c)
    (hd : ∀ w ∈ B \ A, part w = d) : B ⊆ A := by
  intro w hw
  by_contra hn
  have hz := Finset.mem_sdiff.mpr ⟨hw,hn⟩
  exact hcd ((hc w hz).symm.trans (hd w hz))

theorem noProperContainmentUnderEqualCard {V : Type*} [DecidableEq V]
    {A B : Finset V} (h : B ⊆ A) (hc : A.card = B.card) : A = B :=
  (Finset.eq_of_subset_of_card_le h (by omega)).symm

theorem outsideVertexOverfull {V : Type*} [DecidableEq V]
    {S A N : Finset V} {v : V} {s : Nat}
    (hA : A ⊆ S) (hs : S.card=4*s+2) (ha : A.card=2*s+1)
    (hv : v ∈ S \ A) (hN : (S \ A).erase v ⊆ N) : 2*s ≤ N.card := by
  have h1 := Finset.card_sdiff_of_subset hA
  have h2 := Finset.card_erase_of_mem hv
  have h3 := Finset.card_le_card hN
  omega

theorem sharpEvenDegrees {q : Nat} (hq : 1 ≤ q) :
    max (4*q-4+1) (max ((4*q+2)-4+1) ((4*q+2)-2)) = 4*q := by
  omega

theorem sharpOddDegrees {q : Nat} (hq : 1 ≤ q) :
    max ((4*q+4)-4+1) (max ((4*q+2)-4+1) ((4*q+2)-2)) = 4*q+1 := by
  omega

theorem localFreshPayment {p k f : Nat} (h : p ≤ k+f) : f ≥ p-k := by omega

#print axioms singletonMissImpossible
#print axioms largeMissMustBeFour
#print axioms parityFourBlocks
#print axioms parityOneTriple
#print axioms oddTripleBlockCount
#print axioms twoOrThreeMissSaturates
#print axioms saturatedHasNoExtra
#print axioms swappedVerticesStayInBlock
#print axioms swapDisjointBlocks
#print axioms noProperContainmentUnderEqualCard
#print axioms outsideVertexOverfull
#print axioms sharpEvenDegrees
#print axioms sharpOddDegrees
#print axioms localFreshPayment

end SeparatorParity628
