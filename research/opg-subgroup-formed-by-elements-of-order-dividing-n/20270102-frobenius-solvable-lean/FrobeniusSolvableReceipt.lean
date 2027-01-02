import FrobeniusElementary
import FrobeniusOriginalLower

namespace FrobeniusSolvableReceipt

private theorem exact_lower (G : Type) [Group G] [Finite G] :
    FrobeniusElementary.Lower G := by
  intro n hn hd
  exact OMA.solution G n hn hd

/-- Known Hall case, with the classical lower count discharged by the unchanged
    accepted official proof, not an added axiom. -/
theorem solvable_case_exact (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    (n : ℕ) (nPos : 0<n) (nDiv : n∣Fintype.card G) (rootCount : {x : G | x^n=1}.ncard=n) :
    ∃ H : Subgroup G, Nat.card H=n :=
  FrobeniusElementary.solvable_of_lower exact_lower G n nPos
    (by simpa only [Nat.card_eq_fintype_card] using nDiv) rootCount

theorem solvable_root_set_is_subgroup (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    (n : ℕ) (nPos : 0<n) (nDiv : n∣Fintype.card G) (rootCount : {x : G | x^n=1}.ncard=n) :
    ∃ H : Subgroup G, ∀ x : G, x∈H ↔ x^n=1 :=
  FrobeniusElementary.solvable_root_set_is_subgroup exact_lower G n nPos
    (by simpa only [Nat.card_eq_fintype_card] using nDiv) rootCount

#print axioms solvable_case_exact
#print axioms solvable_root_set_is_subgroup

end FrobeniusSolvableReceipt
