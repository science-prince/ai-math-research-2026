import Std

namespace Erdos628Order25Swaps

-- The six pairs on the four retained labels of an active row.
def pairs : List Nat := [3,5,6,9,10,12]

def columnCount (columns : Nat) : Nat :=
  ([0,1,2,3].filter fun j => columns.testBit j).length

def doubleCover (columns : Nat) : Nat :=
  (pairs.filter fun p => (columns &&& (15 ^^^ p)) != 0).length

theorem six_without_triples :
    ∀ m : Fin 16, doubleCover m.val = 6 → 3 ≤ columnCount m.val := by decide

theorem one_column_covers_at_most_three :
    ∀ m : Fin 16, columnCount m.val < 2 → doubleCover m.val ≤ 3 := by decide

theorem two_triples_cannot_replace_second_column
    (m : Fin 16) (extra : Nat) (ht : extra ≤ 2)
    (hc : 6 ≤ doubleCover m.val + extra) : 2 ≤ columnCount m.val := by
  by_cases h : 2 ≤ columnCount m.val
  · exact h
  · have hm : columnCount m.val < 2 := by omega
    have he := one_column_covers_at_most_three m hm
    omega

theorem boundary_rows_exactly_two (a b c d : Nat)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (h : a+b+c+d ≤ 8) : a=2 ∧ b=2 ∧ c=2 ∧ d=2 := by omega

theorem omission_in_three_columns (a b c : Nat)
    (h : a+b+c = 2) : a=0 ∨ b=0 ∨ c=0 := by omega

theorem interior_direction_budget (t s : Nat)
    (hcap : s + 2*t ≤ 10)
    (hrows : if t = 0 then 15 ≤ s else 10 ≤ s) : False := by
  split at hrows <;> omega

#print axioms six_without_triples
#print axioms one_column_covers_at_most_three
#print axioms two_triples_cannot_replace_second_column
#print axioms boundary_rows_exactly_two
#print axioms omission_in_three_columns
#print axioms interior_direction_budget
end Erdos628Order25Swaps
