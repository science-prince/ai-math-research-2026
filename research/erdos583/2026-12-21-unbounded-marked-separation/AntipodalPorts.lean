import Std
set_option autoImplicit false

namespace AntipodalCyclePorts

def zig (r j : Int) : Int :=
  if j % 2 = 0 then r + j/2 else r - (j+1)/2

theorem zig_even (r j : Int) : zig r (2*j) = r+j := by
  unfold zig
  split <;> omega

theorem zig_odd (r j : Int) : zig r (2*j+1) = r-j-1 := by
  unfold zig
  split <;> omega

theorem prefix_bounds (r d j : Int) (hj : 0 ≤ j) (hjd : j ≤ d) :
    r-(d+1)/2 ≤ zig r j ∧ zig r j ≤ r+d/2 := by
  unfold zig
  split <;> omega

theorem odd_left_insert (k : Int) (hk : 1 ≤ k) :
    zig k (2*k) = 2*k ∧ zig k (2*k+1) = -1 ∧ zig k (2*k+2) = 2*k+1 ∧
      k ≠ 2*k ∧ k ≠ 2*k+1 := by
  rw [zig_even, zig_odd,
    show 2*k+2 = 2*(k+1) by omega, zig_even]
  omega

theorem odd_right_insert (k : Int) (hk : 1 ≤ k) :
    zig (3*k) (2*k-1) = 2*k ∧ zig (3*k) (2*k) = 4*k ∧
      zig (3*k) (2*k+1) = 2*k-1 ∧ 3*k ≠ 2*k-1 ∧ 3*k ≠ 2*k := by
  rw [show 2*k-1 = 2*(k-1)+1 by omega, zig_odd, zig_even, zig_odd]
  omega

theorem high_extend (k : Int) :
    zig (2*k) (4*k) = 4*k ∧ zig (2*k) (4*k+1) = -1 ∧
      zig (2*k) (4*k+2) = 4*k+1 := by
  unfold zig
  split <;> split <;> split <;> omega

theorem low_insert (k : Int) (hk : 1 ≤ k) :
    zig (3*k+1) (2*k+1) = 2*k ∧ zig (3*k+1) (2*k+2) = 4*k+2 ∧
      zig (3*k+1) (2*k+3) = 2*k-1 ∧
      3*k+1 ≠ 2*k-1 ∧ 3*k+1 ≠ 2*k ∧ 3*k+1 ≠ 4*k+1 ∧
      ((3*k+1 = 4*k) ↔ k = 1) := by
  rw [zig_odd, show 2*k+2 = 2*(k+1) by omega, zig_even,
    show 2*k+3 = 2*(k+1)+1 by omega, zig_odd]
  omega

theorem low_collision_old_pin :
    zig 4 3 = 2 ∧ zig 4 4 = 6 ∧ zig 4 5 = 1 ∧ min (2*4) (2*(6-4)-1) = (3 : Int) := by
  decide

theorem parity_bridge_indices (s : Int) (hs : 3 ≤ s) :
    let p := (s-1)/2
    let x := 2*p
    let y := 2*s-3-2*p
    1 ≤ p ∧ p ≤ s-2 ∧ ((x = s-2 ∧ y = s-1) ∨ (x = s-1 ∧ y = s-2)) := by
  simp only
  omega

theorem left_half_pair (s i : Int) (_hs : 3 ≤ s) (hi : 0 ≤ i) (hu : i ≤ s-2) :
    0 ≤ 2*i ∧ 2*i ≤ 2*s-4 ∧ 1 ≤ 2*s-3-2*i ∧ 2*s-3-2*i ≤ 2*s-3 ∧
      2*i + (2*s-3-2*i) = 2*s-3 := by omega

theorem second_left_half (s i : Int) (_hs : 3 ≤ s) (hi : 1 ≤ i) (hu : i ≤ s-2) :
    0 ≤ 2*s-3-2*i ∧ 2*s-3-2*i ≤ 2*s-4 := by omega

theorem triple_length_and_reflection (s u : Int) (_hs : 2 ≤ s) :
    min (1+(s-1)) (1+(s-1)+1) = (2*s+1)/2 ∧
    2+(s-1) = (2*s+2)/2 ∧ 1+(s-2) = (2*s+1)/2-1 ∧
    (s-1) - ((s-2)-u) = u+1 := by
  omega

#print axioms prefix_bounds
#print axioms odd_left_insert
#print axioms odd_right_insert
#print axioms high_extend
#print axioms low_insert
#print axioms low_collision_old_pin
#print axioms parity_bridge_indices
#print axioms left_half_pair
#print axioms second_left_half
#print axioms triple_length_and_reflection

end AntipodalCyclePorts
