import Lean

namespace QuadraticBins

structure Witness where
  x : Nat
  y : Nat
  z : Nat

def pool : List Witness :=
  [⟨12,21,11⟩,⟨10,11,7⟩,⟨7,11,6⟩,⟨11,16,9⟩,⟨9,12,7⟩,⟨7,8,5⟩,⟨4,5,3⟩]

def sign (b₂ b₃ b₅ b₇ b₁₁ : Bool) : Nat → Bool
  | 3 => b₃
  | 4 => false
  | 5 => b₅
  | 6 => b₂ ^^ b₃
  | 7 => b₇
  | 8 => b₂
  | 9 => false
  | 10 => b₂ ^^ b₅
  | 11 => b₁₁
  | 12 => b₃
  | 16 => false
  | 21 => b₃ ^^ b₇
  | _ => false

def good (s : Nat → Bool) (w : Witness) : Bool :=
  (s w.x == s w.y) && (s w.y == s w.z)

theorem witness_geometry : (pool.all fun w =>
    decide (0 < w.z ∧ w.z < w.x ∧ w.x < w.y ∧ w.y < 2*w.z ∧
      w.y ≤ 21 ∧ w.x+w.y=3*w.z)) = true := by decide

theorem allSign32 (b₂ b₃ b₅ b₇ b₁₁ : Bool) :
    (pool.any (good (sign b₂ b₃ b₅ b₇ b₁₁))) = true := by
  cases b₂ <;> cases b₃ <;> cases b₅ <;> cases b₇ <;> cases b₁₁ <;> decide

theorem chosen (b₂ b₃ b₅ b₇ b₁₁ : Bool) :
    ∃ w ∈ pool, good (sign b₂ b₃ b₅ b₇ b₁₁) w = true ∧
      0 < w.z ∧ w.z < w.x ∧ w.x < w.y ∧ w.y < 2*w.z ∧
      w.y ≤ 21 ∧ w.x+w.y=3*w.z := by
  obtain ⟨w, hw, hg⟩ := List.any_eq_true.mp (allSign32 b₂ b₃ b₅ b₇ b₁₁)
  exact ⟨w, hw, hg, of_decide_eq_true (List.all_eq_true.mp witness_geometry w hw)⟩

theorem no_wrap {a m E M P : Nat}
    (ha : a ≤ M) (hm : m ≤ E) (h : 2 * M * E < P) :
    2 * (a*m) < P := by
  have h' : 2 * (a*m) ≤ 2 * (M*E) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha hm)
  rw [Nat.mul_assoc] at h
  exact Nat.lt_of_le_of_lt h' h

theorem disjoint_scales {z y d T U : Nat}
    (hy : y < 2*z) (hd : 0 < d) (hT : 0 < T) (hTU : 2*T ≤ U) :
    y*T*d < z*U*d := by
  have h1 : y*T < (2*z)*T := Nat.mul_lt_mul_of_pos_right hy hT
  have h2 : (2*z)*T ≤ z*U := by
    have he : (2*z)*T = z*(2*T) := by grind
    rw [he]
    exact Nat.mul_le_mul_left z hTU
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h1 h2) hd


def exponents (n : Nat) : List Nat :=
  match n with
  | 3 => [3]
  | 4 => [2,2]
  | 5 => [5]
  | 6 => [2,3]
  | 7 => [7]
  | 8 => [2,2,2]
  | 9 => [3,3]
  | 10 => [2,5]
  | 11 => [11]
  | 12 => [2,2,3]
  | 16 => [2,2,2,2]
  | 21 => [3,7]
  | _ => []

def values : List Nat := [3,4,5,6,7,8,9,10,11,12,16,21]

theorem factor_check : (values.all fun n => (exponents n).prod == n) = true := by
  decide

theorem factors_cover : (pool.all fun w =>
    decide (w.x ∈ values ∧ w.y ∈ values ∧ w.z ∈ values)) = true := by decide


def fromPrime (b₂ b₃ b₅ b₇ b₁₁ : Bool) : Nat → Bool
  | 2 => b₂
  | 3 => b₃
  | 5 => b₅
  | 7 => b₇
  | 11 => b₁₁
  | _ => false

theorem sign_factor_check (b₂ b₃ b₅ b₇ b₁₁ : Bool) :
    (values.all fun n => sign b₂ b₃ b₅ b₇ b₁₁ n ==
      (exponents n).foldl
        (fun h q => h ^^ fromPrime b₂ b₃ b₅ b₇ b₁₁ q) false) = true := by
  cases b₂ <;> cases b₃ <;> cases b₅ <;> cases b₇ <;> cases b₁₁ <;> decide

end QuadraticBins

#print axioms QuadraticBins.witness_geometry
#print axioms QuadraticBins.allSign32
#print axioms QuadraticBins.chosen
#print axioms QuadraticBins.no_wrap
#print axioms QuadraticBins.disjoint_scales
#print axioms QuadraticBins.factor_check
#print axioms QuadraticBins.sign_factor_check
