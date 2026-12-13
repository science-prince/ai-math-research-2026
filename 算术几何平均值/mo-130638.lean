import OMAStatements.S_mo_130638

-- Arithmetic-geometric mean (MathOverflow 130638, mer). Statement by @Genbox.
-- Credit: @science-prince. Apache-2.0, Left to Solve contributors.
-- Earlier proofs using the two scaled squares include @Genbox (#87796),
-- @Oceanswave (#121904) and @zazesty (#254975). This version includes the
-- partial sum in the same induction and allows every nonnegative start.
-- Related normalized identity: fr_lamarche, https://math.stackexchange.com/a/1955596.
-- Source: https://mathoverflow.net/questions/130638

open OMA.S_mo_130638

theorem OMA.S_mo_130638.partial_sum_and_gaps (b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    (magm b n).1 = b ^ 2 - ∑ m ∈ Finset.range n,
      2 ^ m * (((agm b m).1 ^ 2 - (agm b m).2 ^ 2) / 2) ∧
    0 ≤ (agm b n).1 ∧ 0 ≤ (agm b n).2 ∧
    (magm b n).1 - (magm b n).2.2 = 2 ^ n * (agm b n).1 ^ 2 ∧
    (magm b n).2.1 - (magm b n).2.2 = 2 ^ n * (agm b n).2 ^ 2 := by
  induction n with
  | zero => simp [agm, magm, hb]
  | succ n ih =>
    obtain ⟨h, hx, hy, u, v⟩ := ih
    simp only [agm, magm, Finset.sum_range_succ]
    refine ⟨?_, by positivity, Real.sqrt_nonneg _, ?_⟩
    · linear_combination h + (v - u) / 2
    -- The radicand is (2^n * (x*y))². Rewrite both gaps at once.
    rw [u, v, mul_mul_mul_comm, ← sq, ← mul_pow, ← mul_pow,
      Real.sqrt_sq (by positivity), Real.sq_sqrt (mul_nonneg hx hy), pow_succ (2 : ℝ) n]
    constructor
    · linear_combination (u + v) / 2
    · ring

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro b hb n
  exact (partial_sum_and_gaps b (by linarith) n).1
