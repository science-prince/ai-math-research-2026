import OMAStatements.S_mo_130830

/-
E8-family Clebsch–Gordan series, https://mathoverflow.net/questions/130830
Question by Hauke Reddmann. Statement by @Genbox (#81206), with 3875 for E8.
Earlier numerical checks include @Kaarssteun (#120043) and @peva3 (#199945).
Credit: @science-prince (WZMStudio) for the two-moment argument below.
-/

namespace OMA.S_mo_130830

/-- Suppose the symmetric dimensions are 1, a, b and the alternating dimensions
are c, d. Two rational weighted moments suffice to compute the square root.
The proof uses the determinant of the moment matrix on the two weights a, b.
It makes no assertion that arbitrary representations satisfy these hypotheses. -/
theorem moment_identity (n a b c d x y : ℚ)
    (hs : 2 * (a + b) = (n + 2) * (n - 1))
    (ha : 2 * (c + d) = n * (n - 1))
    (h₁ : 2 * (a * x + b * y) = n + 2)
    (h₂ : 4 * d * (a * x ^ 2 + b * y ^ 2 + 1) = 3 * n ^ 2) :
    n ^ 2 = a + b + c + d + 1 ∧
    3 * (n + 2) * n * a * b * c * d = (2 * a * b * d * (x - y)) ^ 2 := by
  refine ⟨by linarith, ?_⟩
  have det : 8 * d * a * b * (x - y) ^ 2 = 6 * (n + 2) * n * c := by
    calc
      _ = 2 * (a + b) * (4 * d * (a * x ^ 2 + b * y ^ 2 + 1) - 4 * d) -
          2 * d * (2 * (a * x + b * y)) ^ 2 := by ring
      _ = _ := by
        rw [hs, h₂, h₁]
        linear_combination -3 * n * (n + 2) * ha
  linear_combination -a * b * d / 2 * det

/-- For natural dimensions the two rational moments already imply a natural
square, without an integrality hypothesis on the computed root. -/
theorem square_of_moments (n a b c d : ℕ) (x y : ℚ)
    (hs : 2 * ((a : ℚ) + b) = (n + 2 : ℚ) * (n - 1 : ℚ))
    (ha : 2 * ((c : ℚ) + d) = n * (n - 1 : ℚ))
    (h₁ : 2 * (a * x + b * y) = (n : ℚ) + 2)
    (h₂ : 4 * (d : ℚ) * (a * x ^ 2 + b * y ^ 2 + 1) = 3 * (n : ℚ) ^ 2) :
    IsSquare (3 * (n + 2) * n * a * b * c * d) := by
  apply Rat.isSquare_natCast_iff.mp
  push_cast
  rw [(moment_identity n a b c d x y hs ha h₁ h₂).2, sq]
  exact IsSquare.mul_self _

end OMA.S_mo_130830

theorem OMA.solution : type_of% @OMA.S_mo_130830.main := by
  have sample (n a b c d r : ℕ) (x y : ℚ)
      (hs : 2 * ((a : ℚ) + b) = (n + 2 : ℚ) * (n - 1 : ℚ))
      (ha : 2 * ((c : ℚ) + d) = n * (n - 1 : ℚ))
      (h₁ : 2 * (a * x + b * y) = (n : ℚ) + 2)
      (h₂ : 4 * (d : ℚ) * (a * x ^ 2 + b * y ^ 2 + 1) = 3 * (n : ℚ) ^ 2)
      (hr : 2 * (a : ℚ) * b * d * (x - y) = r) :
      n ^ 2 = a + b + c + d + 1 ∧ 3 * (n + 2) * n * a * b * c * d = r ^ 2 := by
    obtain ⟨e, f⟩ := OMA.S_mo_130830.moment_identity n a b c d x y hs ha h₁ h₂
    rw [hr] at f
    exact ⟨by exact_mod_cast e, by exact_mod_cast f⟩
  constructor
  · refine sample 128 6435 1820 8008 120 749548800 (1 / 15) (-1 / 5) ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · refine sample 248 27000 3875 30380 248 12108600000 (1 / 30) (-1 / 5) ?_ ?_ ?_ ?_ ?_ <;> norm_num
