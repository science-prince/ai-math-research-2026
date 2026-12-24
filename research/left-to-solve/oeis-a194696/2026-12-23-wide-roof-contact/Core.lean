import Init
import Init.Omega
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

namespace WideRoof

/-- The dyadic top roof has height N at even x and N-1 at odd x. -/
def roof (N x : Int) : Int := if x % 2 = 0 then N else N - 1

/-- A unit edge joining strict opposite sides necessarily crosses a roof edge.
The opposite diagonal joins the recorded two roof vertices. -/
theorem opposite_roof {N x y u v : Int}
    (dy1 : y - v ≤ 1) (dy2 : v - y ≤ 1)
    (dx1 : x - u ≤ 1) (dx2 : u - x ≤ 1)
    (below : y < roof N x) (above : roof N u < v) :
    (u = x + 1 ∨ u = x - 1) ∧ v = y + 1 ∧
    y = roof N u ∧ v = roof N x ∧ x % 2 = 0 ∧ u % 2 = 1 := by
  unfold roof at *
  split at below <;> split at above <;> omega

theorem lower_source_range {h x y u : Int}
    (a1 : 2*x ≤ y) (a2 : -2*x ≤ y) (below : y < roof (2*h) x)
    (dx1 : x-u ≤ 1) (dx2 : u-x ≤ 1) :
    -h+1 ≤ x ∧ x ≤ h-1 ∧ -h ≤ u ∧ u ≤ h := by
  unfold roof at below
  split at below <;> omega

theorem upper_source_range_for_escape {h x y u v : Int}
    (a1 : 2*x ≤ y) (a2 : -2*x ≤ y)
    (above : roof (2*h) x < y) (below : v < roof (2*h) u)
    (dy : y-v ≤ 1) (dx1 : x-u ≤ 1) (dx2 : u-x ≤ 1)
    (even : h % 2 = 0) :
    -h+1 ≤ x ∧ x ≤ h-1 ∧ -h ≤ u ∧ u ≤ h := by
  unfold roof at *
  split at above <;> split at below <;> omega

theorem no_lower_touch_right {h x y : Int}
    (active : 2*x ≤ y) (dx1 : x-h ≤ 1) (dx2 : h-x ≤ 1)
    (dy : 2*h-y ≤ 1) (below : y < roof (2*h) x)
    (even : h % 2 = 0) : False := by
  unfold roof at below
  split at below <;> omega

theorem no_lower_touch_left {h x y : Int}
    (active : -2*x ≤ y) (dx1 : x+h ≤ 1) (dx2 : -h-x ≤ 1)
    (dy : 2*h-y ≤ 1) (below : y < roof (2*h) x)
    (even : h % 2 = 0) : False := by
  unfold roof at below
  split at below <;> omega

/-- Two diagonal pairs in the same cell have identical x-coordinate range. -/
theorem opposite_stays_in_strip {a b r : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) (hr : r ≤ 0) :
    ¬ (a ≤ r ∧ b ≤ r) := by omega

theorem half_space_no_duplicate {a b : Int}
    (aPos : 0 < a) (_bNon : 0 ≤ b) :
    ¬ (a ≤ 0 ∧ b ≤ 0) := by omega

theorem fresh_lag_bound {h t s x : Int}
    (_ht : 1 ≤ t) (tcap : t ≤ h+1) (first : 0 ≤ s)
    (bound : s-(t-1) ≤ x) :
    0 ≤ h+x := by omega

theorem first_contact {h t s x : Int}
    (_ht : 1 ≤ t) (tcap : t ≤ h+1) (first : 0 ≤ s)
    (bound : s-(t-1) ≤ x) (seam : h+x = 0) :
    t = h+1 ∧ s = 0 ∧ x = -(t-1) := by omega

theorem upper_strip_identification {h y x : Int}
    (lo : y ≤ 2*h) (non : 2*x ≤ y) (non' : -2*x ≤ y) :
    -h ≤ x ∧ x ≤ h := by omega

def pascal : Nat → Nat → Bool
  | 0, j => decide (j = 0)
  | n+1, j => xor (pascal n j) (if j=0 then false else pascal n (j-1))

theorem pascal_zero (n : Nat) : pascal n 0 = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pascal,ih]

theorem pascal_step_pos (n j : Nat) (hj : 0 < j) :
    pascal (n+1) j = xor (pascal n j) (pascal n (j-1)) := by
  change xor (pascal n j) (if j=0 then false else pascal n (j-1)) = _
  simp [Nat.ne_of_gt hj]

theorem pascal_step_zero (n : Nat) :
    pascal (n+1) 0 = pascal n 0 := by simp [pascal]

theorem even_double (n : Nat) :
    (∀ j, pascal (2*n) (2*j) = pascal n j) ∧
    (∀ j, pascal (2*n) (2*j+1)=false) := by
  induction n with
  | zero =>
    constructor <;> intro j <;> simp only [pascal]
    · congr 1; apply propext; omega
    · simp
  | succ n ih =>
    rcases ih with ⟨he,ho⟩
    have ep (j : Nat) : pascal (2*n+1) (2*j) = pascal n j := by
      cases j with
      | zero => simp [pascal_zero]
      | succ j =>
        have h : 2*(j+1)-1=2*j+1 := by omega
        rw [pascal_step_pos _ _ (by omega),h,he,ho]
        cases pascal n (j+1) <;> rfl
    have op (j : Nat) : pascal (2*n+1) (2*j+1) = pascal n j := by
      have h : 2*j+1-1=2*j := by omega
      rw [pascal_step_pos _ _ (by omega),h,he,ho]
      cases pascal n j <;> rfl
    have eq : 2*(n+1)=2*n+1+1 := by omega
    constructor
    · intro j
      cases j with
      | zero => simp [pascal_zero]
      | succ j =>
        have h : 2*(j+1)-1=2*j+1 := by omega
        rw [eq,pascal_step_pos _ _ (by omega),h,ep,op,pascal_step_pos _ _ (by omega)]
        simp
    · intro j
      have h : 2*j+1-1=2*j := by omega
      rw [eq,pascal_step_pos _ _ (by omega),h,ep,op]
      cases pascal n j <;> rfl

theorem odd_double_even (n j : Nat) : pascal (2*n+1) (2*j) = pascal n j := by
  cases j with
  | zero => simp [pascal_zero]
  | succ j =>
    have h : 2*(j+1)-1=2*j+1 := by omega
    rw [pascal_step_pos _ _ (by omega),h,(even_double n).1,(even_double n).2]
    cases pascal n (j+1) <;> rfl

theorem odd_double_odd (n j : Nat) : pascal (2*n+1) (2*j+1) = pascal n j := by
  have h : 2*j+1-1=2*j := by omega
  rw [pascal_step_pos _ _ (by omega),h,(even_double n).1,(even_double n).2]
  cases pascal n j <;> rfl

theorem power_positive (k : Nat) : 0 < 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem all_odd_dyadic_row (k j : Nat) :
    pascal (2^k-1) j = decide (j<2^k) := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.pow_zero,Nat.sub_self,pascal]
    congr 1; apply propext; omega
  | succ k ih =>
    have h0 := power_positive k
    have h1 : 2^(k+1)-1 = 2*(2^k-1)+1 := by rw [Nat.pow_succ]; omega
    rw [h1,Nat.pow_succ]
    rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with h|h
    · calc
        pascal (2*(2^k-1)+1) j = pascal (2*(2^k-1)+1) (2*(j/2)) := congrArg _ h
        _ = decide (j/2<2^k) := by rw [odd_double_even,ih]
        _ = decide (j<2^k*2) := by congr 1; apply propext; omega
    · calc
        pascal (2*(2^k-1)+1) j = pascal (2*(2^k-1)+1) (2*(j/2)+1) := congrArg _ h
        _ = decide (j/2<2^k) := by rw [odd_double_odd,ih]
        _ = decide (j<2^k*2) := by congr 1; apply propext; omega

def positiveFront (s j : Nat) : Bool :=
  xor (pascal (s-1) j) (if j<2 then false else pascal (s-1) (j-2))

theorem dyadic_front_two (k j : Nat) (kpos : 1≤k)
    (allowed : 2*j ≤ 2^k) :
    positiveFront (2^k) j = decide (j<2) := by
  have size : 2 ≤ 2^k := by
    cases k with
    | zero => omega
    | succ k => have hh:=power_positive k; rw [Nat.pow_succ]; omega
  have t : j < 2^k := by omega
  unfold positiveFront
  rw [all_odd_dyadic_row]
  simp only [t,decide_true]
  split
  · simp_all
  · rw [all_odd_dyadic_row]
    have a : j-2 < 2^k := by omega
    simp_all

theorem previous_front_middle_not_exposed (k : Nat) (kpos : 1≤k) :
    positiveFront (2^k-1) 1 = false := by
  cases k with
  | zero => omega
  | succ k =>
    have h := power_positive k
    have t : 2^(k+1)-1-1=2*(2^k-1) := by rw [Nat.pow_succ]; omega
    unfold positiveFront
    change xor (pascal (2^(k+1)-1-1) 1) false = false
    rw [t,(even_double (2^k-1)).2 0]
    rfl

theorem positive_height_index {s j : Int} :
    0 < s + 1 - 2*j ↔ 2*j ≤ s := by omega

theorem seam_loss_arithmetic (m : Nat) : 2*(2*2)+m = m+8 := by omega

#print axioms opposite_roof
#print axioms lower_source_range
#print axioms upper_source_range_for_escape
#print axioms no_lower_touch_right
#print axioms no_lower_touch_left
#print axioms opposite_stays_in_strip
#print axioms half_space_no_duplicate
#print axioms fresh_lag_bound
#print axioms first_contact
#print axioms upper_strip_identification
#print axioms pascal_zero
#print axioms pascal_step_pos
#print axioms pascal_step_zero
#print axioms even_double
#print axioms odd_double_even
#print axioms odd_double_odd
#print axioms power_positive
#print axioms all_odd_dyadic_row
#print axioms dyadic_front_two
#print axioms previous_front_middle_not_exposed
#print axioms positive_height_index
#print axioms seam_loss_arithmetic
end WideRoof
