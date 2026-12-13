import OMAStatements.S_mse_511378

-- Credit: @science-prince (WZMStudio), Apache-2.0
-- Source: https://math.stackexchange.com/questions/511378
-- Formal target by @Genbox (#90606). Earlier comparisons include @zarnab222-dev
-- (#91642), @Oceanswave (#119152) and @faddat (#206621, #222346).
-- For t ≥ 21, the difference of consecutive g-values has numerator 4t
-- and denominator 4t^4 + 4(c-1)t^2 + c^2. Two choices of c bracket the
-- tail. The enclosing fractions have determinant one.

open Finset OMA.S_mse_511378

set_option maxHeartbeats 600000 in
theorem OMA.apery : 60544/50367 < zetaThree ∧ zetaThree < 19519/16238 ∧
    ∀ (a : ℤ) (b : ℕ), 0 < b → zetaThree = (a:ℝ)/b → 66605 ≤ b := by
  let f (i : ℕ) := 1 / ((i:ℝ)+1)^3
  have s : Summable f := by
    simpa [f] using (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 (by decide : 1 < 3))
  have t : HasSum (fun i => f (i+20)) (zetaThree - ∑ i ∈ range 20, f i) :=
    (hasSum_nat_add_iff' 20).2 s.hasSum
  let g (c : ℝ) (i : ℕ) := 1 / (2 * ((i:ℝ)+20) * (i+20+1) + c)
  have h (c : ℝ) (hc : 0 < c) : HasSum (fun i => g c i - g c (i+1)) (g c 0) := by
    have a : Summable (g c) := by
      refine Summable.of_nonneg_of_le (fun i => by unfold g; positivity) (fun i => ?_)
        ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2)))
      unfold g
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    simpa using a.hasSum.sub ((hasSum_nat_add_iff' 1).2 a.hasSum)
  -- The error changes sign between c = 1 and c = 1 - 1/(4*21^2).
  have p := hasSum_le (fun i => by
    unfold g f
    push_cast
    field_simp
    linarith) (h 1 one_pos) t
  have q := hasSum_le (fun i => by
    unfold g f
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) i]) t (h (1763/1764) (by norm_num))
  norm_num [g, f, sum_range_succ] at p q
  have l : 60544/50367 < zetaThree := by linarith
  have u : zetaThree < 19519/16238 := by linarith
  refine ⟨l, u, fun a b hb e => ?_⟩
  rw [e] at l u
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at l
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at u
  norm_cast at l u
  push_cast at l u
  exact_mod_cast (show (66605:ℤ) ≤ b by
    linarith only [Int.add_one_le_of_lt l, Int.add_one_le_of_lt u])

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  obtain ⟨l, u, d⟩ := OMA.apery
  exact ⟨by linarith, by linarith, fun a b hb h e => (d a b hb e).not_gt (by omega)⟩
