import RatioCore

namespace E1020

/-- Pascal recursion; the three equations are exactly those of Mathlib `Nat.choose`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, p + 1 => binom n p + binom n (p+1)

def fact : Nat → Nat
  | 0 => 1
  | p+1 => (p+1)*fact p

theorem fact_pos (p : Nat) : 0 < fact p := by
  induction p with
  | zero => decide
  | succ p ih => exact Nat.mul_pos (by omega) ih

theorem falling_zero_of_lt (y p : Nat) (h : y < p) : falling y p = 0 := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [falling]
    by_cases h' : y < p
    · rw [ih h', Nat.zero_mul]
    · have : y - p = 0 := by omega
      rw [this, Nat.mul_zero]

theorem falling_split (y p s : Nat) :
    falling y p * falling (y-p) s = falling y (p+s) := by
  induction s with
  | zero => simp [falling]
  | succ s ih =>
    calc
      falling y p * falling (y-p) (s+1) =
          (falling y p * falling (y-p) s) * (y-p-s) := by
        rw [show falling (y-p) (s+1) = falling (y-p) s * (y-p-s) from rfl, Nat.mul_assoc]
      _ = falling y (p+s) * (y-(p+s)) := by rw [ih, Nat.sub_sub]
      _ = falling y (p+(s+1)) := rfl

theorem falling_succ_succ (y p : Nat) :
    falling (y+1) (p+1) = (y+1)*falling y p := by
  simpa only [show 1+p = p+1 by omega, show y+1-1 = y by omega,
    show falling (y+1) 1 = y+1 by simp [falling]] using (falling_split (y+1) 1 p).symm

theorem falling_pascal (y p : Nat) :
    falling (y+1) (p+1) = falling y (p+1) + (p+1)*falling y p := by
  rw [falling_succ_succ, show falling y (p+1) = falling y p * (y-p) from rfl]
  by_cases h : y < p
  · simp [falling_zero_of_lt _ _ h]
  · rw [Nat.mul_comm (falling y p) (y-p), ← Nat.add_mul]
    congr 1
    omega

theorem falling_eq_fact_binom (y p : Nat) : falling y p = fact p * binom y p := by
  induction y generalizing p with
  | zero =>
    cases p with
    | zero => decide
    | succ p => simp [binom, falling]
  | succ y ih =>
    cases p with
    | zero => simp [falling, fact, binom]
    | succ p =>
      rw [falling_pascal, ih p, ih (p+1), binom, Nat.mul_add]
      rw [show (p+1)*(fact p * binom y p) = fact (p+1) * binom y p by simp [fact, Nat.mul_assoc]]
      exact Nat.add_comm _ _

theorem transpose_ratio {y p s : Nat} (hy : p+s ≤ y)
    (hfall : p*(s+1)*falling y s ≤ cap p s * falling (y-p) s) :
    p*(s+1)*binom y p ≤ cap p s * binom (y-s) p := by
  have hprod : falling y p * falling (y-p) s = falling y s * falling (y-s) p := by
    rw [falling_split, falling_split, Nat.add_comm p s]
  have hr : p*(s+1)*falling y p ≤ cap p s * falling (y-s) p := by
    apply Nat.le_of_mul_le_mul_right _ (falling_pos (y-p) s (by omega))
    calc
      (p*(s+1)*falling y p)*falling (y-p) s =
          p*(s+1)*(falling y p * falling (y-p) s) := by ac_rfl
      _ = p*(s+1)*(falling y s * falling (y-s) p) := by rw [hprod]
      _ = (p*(s+1)*falling y s)*falling (y-s) p := by ac_rfl
      _ ≤ (cap p s * falling (y-p) s)*falling (y-s) p := Nat.mul_le_mul_right _ hfall
      _ = (cap p s * falling (y-s) p)*falling (y-p) s := by ac_rfl
  rw [falling_eq_fact_binom, falling_eq_fact_binom] at hr
  apply Nat.le_of_mul_le_mul_left _ (fact_pos p)
  calc
    fact p*(p*(s+1)*binom y p) = p*(s+1)*(fact p*binom y p) := by ac_rfl
    _ ≤ cap p s * (fact p*binom (y-s) p) := hr
    _ = fact p*(cap p s * binom (y-s) p) := by ac_rfl

#print axioms transpose_ratio

end E1020
