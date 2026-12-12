/- Standalone supplementary audit, no imports. The same recurrences as the
   hybrid positive-definite solver. The sharp constant is for this schedule
   only, not all possible circuits in the model. -/
def mulCost : Nat → Nat
  | 0 => 1
  | k+1 => if k < 3 then 8 * mulCost k + 4 * 4^k
            else 7 * mulCost k + 18 * 4^k

def invCost : Nat → Nat
  | 0 => 1
  | k+1 => 2 * invCost k + 4 * mulCost k + 4 * 4^k

def T (k : Nat) := 3 * mulCost k + 4^k + invCost k

theorem hybrid_counts (k : Nat) :
    mulCost (k+3) + 384 * 4^k = 1344 * 7^k ∧
    5 * invCost (k+3) + 3200 * 4^k = 5376 * 7^k + 1224 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+3 = k+3+1 by rfl, mulCost, if_neg (by omega), invCost,
      Nat.pow_add 4 k 3, Nat.pow_succ 4 k, Nat.pow_succ 7 k, Nat.pow_succ 2 k]
    omega

theorem solveCost_exact (k : Nat) :
    5 * T (k+3) + 8640 * 4^k = 25536 * 7^k + 1224 * 2^k := by
  have := hybrid_counts k
  rw [T, Nat.pow_add 4 k 3]
  omega

theorem least_integer_test : 14 * 7^7 < T 7 ∧ T 7 = 11823936 := by decide

private theorem growth (k : Nat) : (k+1) * 4^(k+k) ≤ 7^(k+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ+k.succ = k+k+2 by omega, Nat.pow_add 4 (k+k) 2, Nat.pow_add 7 (k+k) 2, ← Nat.mul_assoc]
    have a := Nat.mul_le_mul_right (4^(k+k)) (show k+1+1 ≤ 2*(k+1) by omega)
    rw [Nat.mul_assoc] at a
    omega

private theorem uniform_bound (k : Nat) : 245*T k ≤ 3648 * 7^k := by
  match k with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have := solveCost_exact n
    have h : 2^n ≤ 4^n := Nat.pow_le_pow_left (by decide) _
    rw [Nat.pow_add 7 n 3]
    omega

/-- For every b>0, the uniform bound a/b is valid iff a/b ≥ 3648/245. -/
theorem sharp_constant (a b : Nat) :
    (∀ k : Nat, b * T k ≤ a * 7^k) ↔ 3648*b ≤ 245*a := by
  constructor
  · intro h
    by_cases hn : 3648*b ≤ 245*a
    · exact hn
    let j := 8640*b
    let n := j+j
    have g : (8640*b+1) * 4^n ≤ 7^n := growth j
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at g
    have pos : 0 < 4^n := Nat.pow_pos (by decide)
    have e := congrArg (fun z => b*z) (solveCost_exact n)
    change b*(5*T (n+3) + 8640*4^n) = b*(25536*7^n + 1224*2^n) at e
    rw [Nat.mul_add, Nat.mul_add b, Nat.mul_left_comm b 5, Nat.mul_left_comm b 8640,
      Nat.mul_left_comm b 25536] at e
    have u := h (n+3)
    rw [Nat.pow_add 7 n 3, ← Nat.mul_assoc] at u
    have v := Nat.mul_le_mul_right (7^n) (show 1715*a+1 ≤ 25536*b by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc] at v
    omega
  · intro h k
    have l := Nat.mul_le_mul_left b (uniform_bound k)
    rw [Nat.mul_left_comm b 245, Nat.mul_left_comm b 3648] at l
    have u := Nat.mul_le_mul_right (7^k) h
    rw [Nat.mul_assoc, Nat.mul_assoc] at u
    omega

#print axioms solveCost_exact
#print axioms least_integer_test
#print axioms sharp_constant

/- Not only a best *fixed* crossover: once the block has size 8, the
   Strassen branch strictly wins at every subsequent level. -/
theorem crossover (k : Nat) :
    (k < 3 → mulCost k < 14 * 4^k) ∧ (3 ≤ k → 14 * 4^k < mulCost k) := by
  match k with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have h : 15 * 4^(n+3) ≤ mulCost (n+3) := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [show n+1+3 = n+3+1 by rfl, mulCost, if_neg (by omega), Nat.pow_succ 4 (n+3)]
        omega
    have : 0 < 4^(n+3) := Nat.pow_pos (by decide)
    omega

theorem hybrid_min (k : Nat) :
    mulCost (k+1) = min (8 * mulCost k + 4 * 4^k) (7 * mulCost k + 18 * 4^k) := by
  have := crossover k
  rw [mulCost]
  split <;> omega

/-- Pointwise optimality among all schedules comparing the two specified
    multiplication templates with this symmetric inverse and this solve.
    The estimates allow extra operations, not alternative circuit identities. -/
theorem optimal_in_family (M I : Nat → Nat) (hM : 1 ≤ M 0) (hI : 1 ≤ I 0)
    (hMstep : ∀ n, min (8*M n + 4*4^n) (7*M n + 18*4^n) ≤ M (n+1))
    (hIstep : ∀ n, 2*I n + 4*M n + 4*4^n ≤ I (n+1)) (k : Nat) :
    T k ≤ 3*M k + 4^k + I k := by
  have H : mulCost k ≤ M k ∧ invCost k ≤ I k := by
    induction k with
    | zero => exact ⟨hM,hI⟩
    | succ k ih =>
      rw [hybrid_min, invCost]
      have a := hMstep k
      have b := hIstep k
      omega
  rw [T]
  omega

#print axioms crossover
#print axioms hybrid_min
#print axioms optimal_in_family
