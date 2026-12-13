import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Asymptotic value of card drawing game

Source: https://math.stackexchange.com/questions/1463216/asymptotic-value-of-card-drawing-game

A deck consists of `r₀` red cards and `b₀` black cards, randomly shuffled.
Cards are turned up one at a time: each red card pays `+1` and each black card
pays `-1` (debt is allowed). The player may stop at any time, including before
the first card is drawn. Let `f(r₀, b₀)` be the optimal expected payoff (value
of the game).

The question asks for the asymptotic behavior of `f(n, n)` and, more generally,
for fixed `Δ : ℤ`, the asymptotic behavior of `f(n + Δ, n)`. Since the source
asks for the asymptotic behavior without stating a conjectured constant, `main`
states that `f(n + Δ, n) / √n` converges to a positive constant `c > 0`
(independent of the fixed shift `Δ : ℤ`) as `n → ∞`.
-/

namespace OMA.S_mse_1463216

/-- Optimal expected final balance from state `(r, b)` (remaining red and black
cards) when the initial deck had `(r₀, b₀)` cards. The accumulated balance at
`(r, b)` is `(r₀ - r) - (b₀ - b) = (b - r) + (r₀ - b₀)`. -/
noncomputable def stateValue (r₀ b₀ : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => (r₀ : ℝ) - (b₀ : ℝ)
  | 0, b + 1 =>
    max ((b + 1 : ℝ) + ((r₀ : ℝ) - (b₀ : ℝ))) (stateValue r₀ b₀ 0 b)
  | r + 1, 0 =>
    max (-(r + 1 : ℝ) + ((r₀ : ℝ) - (b₀ : ℝ))) (stateValue r₀ b₀ r 0)
  | r + 1, b + 1 =>
    max (((b + 1 : ℝ) - (r + 1 : ℝ)) + ((r₀ : ℝ) - (b₀ : ℝ)))
      (((r + 1 : ℝ) / ((r + 1 + (b + 1) : ℕ) : ℝ)) * stateValue r₀ b₀ r (b + 1) +
       ((b + 1 : ℝ) / ((r + 1 + (b + 1) : ℕ) : ℝ)) * stateValue r₀ b₀ (r + 1) b)
termination_by r b => r + b

/-- The value `f(r₀, b₀)` of the card drawing game starting with `r₀` red cards
and `b₀` black cards. -/
noncomputable def gameValue (r₀ b₀ : ℕ) : ℝ :=
  stateValue r₀ b₀ r₀ b₀

theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ Δ : ℤ,
        Filter.Tendsto
          (fun n : ℕ => gameValue (Int.toNat ((n : ℤ) + Δ)) n / Real.sqrt (n : ℝ))
          Filter.atTop (nhds c) := by
  sorry

end OMA.S_mse_1463216
