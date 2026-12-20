import Std

namespace ClusterOccupancy

theorem occupancy_at_cap :
    200 * 19^4 < 11 * 40^4 := by decide

theorem six_part_strict :
    2^34 * 5^120 > 6^120 := by decide

theorem ratio_grows :
    6^20 < 2^9 * 5^20 := by decide

theorem majority_cell_bounds :
    625 ≤ 70*9 ∧ 75*19^2 < 70*20^2 ∧ 80*10 < 21*39 := by decide

abbrev Cell := Nat × Nat × Nat

def compatible (c : Cell) (used : List (Nat × Nat)) : Bool :=
  used.all fun p => p.1 != c.1 || p.2 == c.2.1

def count : List (List Cell) → List (Nat × Nat) → Nat
  | [], _ => 1
  | row :: tail, used =>
    (row.map fun c => if compatible c used then
      c.2.2 * count tail ((c.1,c.2.1) :: used)
    else 0).sum

def cell (p j : Nat) (drop : Bool) : List Cell :=
  if p % 2 == 0 then [(j,0,if drop then 14 else 15),(j,1,5)]
  else [(j,0,5),(j,1,15)]

def fixture (m : Nat) : List (List Cell) :=
  (List.range (2*m)).map fun p =>
    cell p (p/2) (p/2 + 1 < m) ++ cell p ((p/2+1)%m) false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem six_lower_exact : count (fixture 3) [] = 304743750 := by decide

theorem six_lower_excess : 2 * 20^6 < 304743750 := by decide

#print axioms occupancy_at_cap
#print axioms six_part_strict
#print axioms ratio_grows
#print axioms majority_cell_bounds
#print axioms six_lower_exact
#print axioms six_lower_excess

end ClusterOccupancy
