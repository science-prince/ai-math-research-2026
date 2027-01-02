import FrobeniusElementary
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.Perm

namespace FrobeniusA5
open FrobeniusElementary

abbrev A5 := alternatingGroup (Fin 5)

def rootCount5 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset A5).filter fun x => x^n = 1).card

private theorem count_eq (n : ℕ) : (roots A5 n).ncard = rootCount5 n := by
  have e : roots A5 n = ((Finset.univ : Finset A5).filter fun x => x^n=1 : Set A5) := by
    ext x
    simp [roots]
  simp only [e,Set.ncard_coe_finset,rootCount5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem only_trivial_equalities (n : Fin 61) :
    0 < n.val → n.val ∣ 60 → rootCount5 n.val = n.val → n.val=1 ∨ n.val=60 := by
  have H : ∀ m : Fin 61, 0 < m.val → m.val ∣ 60 →
      rootCount5 m.val = m.val → m.val=1 ∨ m.val=60 := by decide
  exact H n

theorem a5_equality : Equality A5 := by
  intro n hn hd hr
  have hcard : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  rw [hcard] at hd
  have hle : n ≤ 60 := Nat.le_of_dvd (by decide) hd
  have A := only_trivial_equalities ⟨n,by omega⟩ hn hd ((count_eq n).symm.trans hr)
  rcases A with h | h
  · exact ⟨⊥,by rw [show n=1 from h]; simp⟩
  · exact ⟨⊤,by rw [show n=60 from h,Subgroup.card_top,hcard]⟩

#print axioms a5_equality

end FrobeniusA5
