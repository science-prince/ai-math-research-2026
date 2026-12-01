import FormalConjectures.ErdosProblems.«242»

/-!
An independently written formalization of the classical two-unit-fraction
factorization, with the strict ordering required by Erdős Problem 242.
This file proves a fixed-first-denominator criterion, not the open conjecture.
Copyright 2026 WZMStudio. Licensed under Apache-2.0.
-/

namespace Erdos242.FixedDenominator

def FixedSolution (n x : ℕ) : Prop :=
  ∃ y z : ℕ, x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- The complete finite divisor certificate for the remaining two denominators. -/
def DivisorCertificate (A B x : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d < B ∧ d ∣ B ^ 2 ∧
    A ∣ B + d ∧ A ∣ B + B ^ 2 / d ∧ A * x < B + d

private theorem cleared_equation {n x y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxn : n < 4 * x) :
    ((4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      (4 * x - n) * y * z = (n * x) * (y + z) := by
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have hxq : (x : ℚ) ≠ 0 := by positivity
  have hyq : (y : ℚ) ≠ 0 := by positivity
  have hzq : (z : ℚ) ≠ 0 := by positivity
  have hsub : ((4 * x - n : ℕ) : ℚ) = 4 * (x : ℚ) - n := by
    rw [Nat.cast_sub hxn.le]
    push_cast
    rfl
  constructor
  · intro h
    field_simp at h
    have he : ((4 * x - n : ℕ) : ℚ) * y * z = (n : ℚ) * x * (y + z) := by
      rw [hsub]
      nlinarith [h]
    exact_mod_cast he
  · intro h
    have he : ((4 * x - n : ℕ) : ℚ) * y * z = (n : ℚ) * x * (y + z) := by
      exact_mod_cast h
    rw [hsub] at he
    field_simp
    nlinarith [he]

private theorem factor_certificate {A B x y z : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hy : 0 < y) (hz : 0 < z)
    (hxy : x < y) (hyz : y < z)
    (heq : A * y * z = B * (y + z)) :
    DivisorCertificate A B x := by
  have hBy : B < A * y := by
    by_contra h
    have hle := Nat.mul_le_mul_right z (Nat.le_of_not_gt h)
    have hpos := Nat.mul_pos hB hy
    nlinarith
  have hBz : B < A * z := by
    have := Nat.mul_lt_mul_of_pos_left hyz hA
    omega
  let d := A * y - B
  let e := A * z - B
  have hd : B + d = A * y := by dsimp [d]; omega
  have he : B + e = A * z := by dsimp [e]; omega
  have hdpos : 0 < d := by dsimp [d]; omega
  have hde : d < e := by
    have := Nat.mul_lt_mul_of_pos_left hyz hA
    omega
  have hmul : (B + d) * (B + e) = B * ((B + d) + (B + e)) := by
    rw [hd, he]
    calc
      (A * y) * (A * z) = A * (A * y * z) := by ring
      _ = A * (B * (y + z)) := by rw [heq]
      _ = B * (A * y + A * z) := by ring
  have hprod : d * e = B ^ 2 := by nlinarith [hmul]
  have hdlt : d < B := by
    by_contra h
    have hBd : B ≤ d := Nat.le_of_not_gt h
    have hBe : B < e := lt_of_le_of_lt hBd hde
    have h1 := Nat.mul_le_mul_right e hBd
    have h2 := Nat.mul_lt_mul_of_pos_left hBe hB
    nlinarith
  have hdvd : d ∣ B ^ 2 := ⟨e, hprod.symm⟩
  have hdiv : B ^ 2 / d = e := by
    rw [← hprod, Nat.mul_div_cancel_left _ hdpos]
  refine ⟨d, hdpos, hdlt, hdvd, ?_, ?_, ?_⟩
  · rw [hd]
    exact dvd_mul_right A y
  · rw [hdiv, he]
    exact dvd_mul_right A z
  · rw [hd]
    exact Nat.mul_lt_mul_of_pos_left hxy hA

private theorem reconstruct {A B x : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hx : 0 < x)
    (h : DivisorCertificate A B x) :
    ∃ y z : ℕ, x < y ∧ y < z ∧ A * y * z = B * (y + z) := by
  obtain ⟨d, hdpos, hdlt, hdvd, hAd, hAe, hxd⟩ := h
  let e := B ^ 2 / d
  let y := (B + d) / A
  let z := (B + e) / A
  have hprod : d * e = B ^ 2 := Nat.mul_div_cancel' hdvd
  have hd : A * y = B + d := Nat.mul_div_cancel' hAd
  have he : A * z = B + e := Nat.mul_div_cancel' hAe
  have hBe : B < e := by
    by_contra h
    have heB : e ≤ B := Nat.le_of_not_gt h
    have h1 := Nat.mul_le_mul_left d heB
    have h2 := Nat.mul_lt_mul_of_pos_right hdlt hB
    nlinarith
  have hde : d < e := lt_trans hdlt hBe
  have hxy : x < y := by nlinarith [hd]
  have hyz : y < z := by nlinarith [hd, he]
  refine ⟨y, z, hxy, hyz, ?_⟩
  have hmul : (A * y) * (A * z) = B * (A * y + A * z) := by
    rw [hd, he]
    nlinarith [hprod]
  apply Nat.eq_of_mul_eq_mul_left hA
  calc
    A * (A * y * z) = (A * y) * (A * z) := by ring
    _ = B * (A * y + A * z) := hmul
    _ = A * (B * (y + z)) := by ring

/-- For each fixed first denominator, strict Erdős–Straus solutions are
equivalent to a bounded divisor search, with explicit reconstruction. -/
theorem divisor_criterion (n x : ℕ) (hn : 2 < n) (hx : 1 ≤ x)
    (hxn : n < 4 * x) :
    FixedSolution n x ↔ DivisorCertificate (4 * x - n) (n * x) x := by
  have hnpos : 0 < n := by omega
  have hxpos : 0 < x := by omega
  have hA : 0 < 4 * x - n := by omega
  have hB : 0 < n * x := Nat.mul_pos hnpos hxpos
  constructor
  · rintro ⟨y, z, hxy, hyz, heq⟩
    have hy : 0 < y := lt_trans hxpos hxy
    have hz : 0 < z := lt_trans hy hyz
    exact factor_certificate hA hB hy hz hxy hyz
      ((cleared_equation hnpos hxpos hy hz hxn).mp heq)
  · intro h
    obtain ⟨y, z, hxy, hyz, heq⟩ := reconstruct hA hB hxpos h
    have hy : 0 < y := lt_trans hxpos hxy
    have hz : 0 < z := lt_trans hy hyz
    exact ⟨y, z, hxy, hyz,
      (cleared_equation hnpos hxpos hy hz hxn).mpr heq⟩

end Erdos242.FixedDenominator

example (n x : ℕ) (hn : 2 < n) (hx : 1 ≤ x) (hxn : n < 4 * x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
    (∃ d : ℕ, 0 < d ∧ d < n * x ∧ d ∣ (n * x) ^ 2 ∧
      (4 * x - n) ∣ n * x + d ∧ (4 * x - n) ∣ n * x + (n * x) ^ 2 / d ∧
      (4 * x - n) * x < n * x + d) :=
  _root_.Erdos242.FixedDenominator.divisor_criterion n x hn hx hxn
#print axioms Erdos242.FixedDenominator.divisor_criterion
