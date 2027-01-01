import Init

namespace ComponentOwners

theorem auxiliary_path_spine_count {h edges priv spine : Nat}
    (path : edges + 1 = h) (degreeSum : 3 * h = priv + 2 * edges)
    (sites : spine = priv + edges) : spine = 2 * h + 1 := by omega

theorem auxiliary_cycle_spine_count {h edges priv spine : Nat}
    (cycle : edges = h) (degreeSum : 3 * h = priv + 2 * edges)
    (sites : spine = priv + edges) : spine = 2 * h := by omega

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem toward_private_skip {n i root : Nat} (hi : i < n) (hr : root < n) :
    3 + bit (0 < i ∧ i ≤ root) + bit (i + 1 < n ∧ root ≤ i) =
    2 + bit (0 < i) + bit (i + 1 < n) + bit (i = root) := by
  by_cases left : 0 < i <;> by_cases right : i + 1 < n <;>
  by_cases a : i ≤ root <;> by_cases b : root ≤ i <;> by_cases e : i = root <;>
  simp [bit,left,right,a,b,e] <;> omega

theorem toward_shared_skip {n i e : Nat} (hi : i < n) (he : e + 1 < n) :
    3 + bit (0 < i ∧ i ≤ e) + bit (i + 1 < n ∧ e < i) =
    2 + bit (0 < i) + bit (i + 1 < n) := by
  by_cases left : 0 < i <;> by_cases right : i + 1 < n <;>
  by_cases a : i ≤ e <;> by_cases b : e < i <;> simp [bit,left,right,a,b] <;> omega

theorem incident_ring_switch {n i : Nat} (hn : 2 ≤ n) (hi : i < n) :
    (i + 1) % n ≠ i := by
  by_cases h : i + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h' : i + 1 = n := by omega
    rw [h', Nat.mod_self]; omega

end ComponentOwners
#print axioms ComponentOwners.auxiliary_path_spine_count
#print axioms ComponentOwners.auxiliary_cycle_spine_count
#print axioms ComponentOwners.toward_private_skip
#print axioms ComponentOwners.toward_shared_skip
#print axioms ComponentOwners.incident_ring_switch
