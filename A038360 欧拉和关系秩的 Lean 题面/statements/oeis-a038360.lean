import Mathlib.Algebra.Algebra.Rat
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# A038360: Ranks of certain relations among Euler sums of weight n.

Source: https://oeis.org/A038360
Credit: @Gemini4neon

OEIS A038360 (offset 3) lists the ranks of `ℚ`-linear relations among multiple zeta values
(nonalternating Euler sums) of weight `n`, and conjectures that this sequence coincides
(apart from offset) with A216714. Following Saito, Tanaka, and Wakabayashi (2011), Table 1,
and Waldschmidt (2011), the space of admissible multi-indices of weight `n ≥ 2` has dimension
`2 ^ (n - 2)`, and the kernel of the `ℚ`-linear evaluation map sending each admissible index
`(s₁, ..., sᵣ)` to `ζ(s₁, ..., sᵣ)` is conjectured to have `ℚ`-rank `2 ^ (n - 2) - d_n`,
where `d_n = A000931(n + 3)` is Zagier's conjectured dimension of weight-`n` multiple zeta
values (`d_0 = 1`, `d_1 = 0`, `d_2 = 1`, `d_{n+3} = d_{n+1} + d_n`).
-/

namespace OMA.S_oeis_a038360

open scoped BigOperators

/-- Nested partial sum with upper bound `N` on the largest summation index. -/
noncomputable def partialZeta : List ℕ → ℕ → ℝ
  | [], _ => 1
  | s :: tail, N =>
      ∑ j ∈ Finset.range N, partialZeta tail j / ((j : ℝ) + 1) ^ s

/-- A nonalternating multiple zeta value (Euler sum), with outer index `j + 1`. -/
noncomputable def multipleZeta : List ℕ → ℝ
  | [] => 1
  | s :: tail => ∑' j : ℕ, partialZeta tail j / ((j : ℝ) + 1) ^ s

/-- An admissible multi-index for a convergent multiple zeta value: nonempty,
first entry at least `2`, and all remaining entries positive. -/
def admissible (indices : List ℕ) : Prop :=
  ∃ (s : ℕ) (tail : List ℕ),
    indices = s :: tail ∧ 2 ≤ s ∧ ∀ j ∈ tail, 0 < j

/-- Admissible multi-indices of weight `n`. -/
abbrev AdmissibleIndex (n : ℕ) : Type :=
  { indices : List ℕ // admissible indices ∧ indices.sum = n }

/-- The `ℚ`-linear evaluation map sending formal `ℚ`-linear combinations of admissible
multi-indices of weight `n` to their multiple zeta values in `ℝ`. -/
noncomputable def evalMZV (n : ℕ) : (AdmissibleIndex n →₀ ℚ) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ (fun idx : AdmissibleIndex n => multipleZeta idx.1)

/-- Zagier's conjectured dimension `d_n = A000931(n + 3)` of weight-`n` multiple zeta values. -/
def zagierDim : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => zagierDim (n + 1) + zagierDim n

/-- The conjectured rank `2 ^ (n - 2) - d_n` for `n ≥ 3` (A216714 up to offset). -/
def a216714 (n : ℕ) : ℕ :=
  2 ^ (n - 2) - zagierDim n

theorem main : ∀ n : ℕ, 3 ≤ n →
    Module.rank ℚ (LinearMap.ker (evalMZV n)) = (a216714 n : Cardinal) := by
  sorry

end OMA.S_oeis_a038360
