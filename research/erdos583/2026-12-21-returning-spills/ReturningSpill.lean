import Std

namespace ReturningSpill

theorem light_excess (a m : Nat) (h : a < m) (hl : m + 1 ≤ 2*a) :
    1 ≤ m-a ∧ m-a < a ∧ 2*(m-a)+(2*a-m)=m := by omega

theorem augment_bound (a k : Nat) (h : k < a) : k+1 ≤ a := by omega

theorem half_slot_difference (a s n j : Nat) (hn : n ≤ a)
    (h1 : s ≤ j) (h2 : j+a < s+n) :
    False := by omega

theorem other_group_below_half (a m k : Nat) (hm : a < m) (ht : m+k ≤ 2*a) :
    k < a := by omega

def vertices (s : Nat) : Nat → List Nat
  | 0 => [s]
  | n+1 => s :: vertices (s+1) n

def coreCuts (s : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (s,s+1) :: coreCuts (s+1) n

def edgeTrace : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => match xs with
    | [] => []
    | y :: _ => (x,y) :: edgeTrace xs

theorem edges_chain (s n : Nat) : edgeTrace (vertices s n) = coreCuts s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => change (s,s+1) :: edgeTrace (vertices (s+1) (n+1)) =
                         (s,s+1) :: coreCuts (s+1) (n+1)
                rw [ih]

theorem return_edges (v s n : Nat) :
    edgeTrace (v :: vertices s n) = (v,s) :: coreCuts s n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (v,s) :: edgeTrace (vertices s (n+1)) = (v,s) :: coreCuts s (n+1)
    rw [edges_chain]

#print axioms light_excess
#print axioms augment_bound
#print axioms half_slot_difference
#print axioms other_group_below_half
#print axioms edges_chain
#print axioms return_edges

end ReturningSpill
