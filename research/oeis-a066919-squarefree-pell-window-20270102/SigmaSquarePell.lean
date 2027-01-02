import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq

namespace SigmaSquarePell

def pairPass (y z : ℤ) : Prop :=
  (y % 4 = 2 ∧ z % 4 = 3) ∨
  (y % 4 = 3 ∧ z % 4 = 3) ∨
  (y % 4 = 3 ∧ z % 4 = 2)

private theorem parity_sq (x : ℤ) : x^2 % 2 = x % 2 := by
  have h := Int.mul_emod x x 2
  rw [← pow_two] at h
  have hx : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hx with hx | hx <;> rw [h, hx] <;> decide

private theorem rotate {u y z : ℤ} (h : pairPass u y) (hadd : u+z = 11*y) :
    pairPass y z := by
  unfold pairPass at *
  omega

private theorem lower_upper {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : y^2 = 13*x^2+4) : 39*x < 11*y ∧ 3*x < y := by
  constructor
  · exact lt_of_not_ge fun hge => by
      have hpos := mul_nonneg (show 0 ≤ 39*x - 11*y by omega)
        (show 0 ≤ 39*x + 11*y by omega)
      nlinarith [sq_nonneg x]
  · exact lt_of_not_ge fun hge => by
      have hpos := mul_nonneg (show 0 ≤ 3*x-y by omega) (show 0 ≤ 3*x+y by omega)
      nlinarith [sq_nonneg x]

private theorem descent_bound {x y : ℤ} (hx : 3 < x) (hy : 0 < y)
    (h : y^2 = 13*x^2+4) : 3*y < 11*x := by
  have x2 := mul_nonneg (show 0 ≤ x-4 by omega) (show 0 ≤ x+4 by omega)
  exact lt_of_not_ge fun hge => by
    have hpos := mul_nonneg (show 0 ≤ 3*y-11*x by omega) (show 0 ≤ 3*y+11*x by omega)
    nlinarith

private theorem base {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y)
    (h : y^2 = 13*x^2+4) (hle : x ≤ 3) : pairPass y ((11*y+39*x)/2) := by
  have hb : y ≤ 11 := by
    exact le_of_not_gt fun hi => by
      have h1 := mul_nonneg (show 0 ≤ 3-x by omega) (show 0 ≤ 3+x by omega)
      have h2 := mul_nonneg (show 0 ≤ y-12 by omega) (show 0 ≤ y+12 by omega)
      nlinarith
  interval_cases x <;> interval_cases y <;> norm_num [pairPass] at *

private theorem pell_pairPass_aux : ∀ n : ℕ, ∀ x y : ℤ, x.toNat ≤ n →
    0 ≤ x → 0 < y → y^2 = 13*x^2+4 → pairPass y ((11*y+39*x)/2) := by
  intro n
  induction n with
  | zero =>
      intro x y hn hx hy he
      exact base hx hy he (by omega)
  | succ n ih =>
      intro x y hn hx hy he
      by_cases xsmall : x ≤ 3
      · exact base hx hy he xsmall
      have hxy : x % 2 = y % 2 := by
        have hxm := parity_sq x
        have hym := parity_sq y
        omega
      let u := (11*y-39*x)/2
      let v := (11*x-3*y)/2
      have hu : 2*u = 11*y-39*x := by dsimp [u]; omega
      have hv : 2*v = 11*x-3*y := by dsimp [v]; omega
      obtain ⟨hu₀,hv₀⟩ := lower_upper hx hy he
      have hv₁ := descent_bound (show 3<x by omega) hy he
      have hlt : v < x := by omega
      have identity : (2*u)^2 - 13*(2*v)^2 = 16 := by
        rw [hu,hv]
        nlinarith
      have heq : u^2 = 13*v^2+4 := by nlinarith
      have hReturn : (11*u+39*v)/2 = y := by omega
      have hsum : u+(11*y+39*x)/2 = 11*y := by omega
      have hstep := ih v u (by omega) (by omega) (by omega) heq
      rw [hReturn] at hstep
      exact rotate hstep hsum

theorem pell_positive_y_residue {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 < y) (h : y^2 = 13*x^2 + 4) :
    y%4=2 ∨ y%4=3 := by
  have h₁ := pell_pairPass_aux x.toNat x y le_rfl hx hy h
  unfold pairPass at h₁
  omega

def cyclo3 (x : ℤ) := x^2+x+1

theorem cyclo3_ratio_thirteen_impossible {p q : ℤ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp₁ : p%3=1) (hq₁ : q%3=1) (hodd : q%2=1) :
    cyclo3 q ≠ 13 * cyclo3 p := by
  intro h
  let x := (2*p+1)/3
  let y := (2*q+1)/3
  have hx : 3*x = 2*p+1 := by dsimp [x]; omega
  have hy : 3*y = 2*q+1 := by dsimp [y]; omega
  have he : (3*y)^2 = 13*(3*x)^2+36 := by
    rw [hx,hy]
    unfold cyclo3 at h
    nlinarith
  have hpell : y^2 = 13*x^2+4 := by nlinarith
  have res := pell_positive_y_residue (by omega : 0 ≤ x) (by omega : 0 < y) hpell
  omega

#print axioms pell_positive_y_residue
#print axioms cyclo3_ratio_thirteen_impossible

end SigmaSquarePell
