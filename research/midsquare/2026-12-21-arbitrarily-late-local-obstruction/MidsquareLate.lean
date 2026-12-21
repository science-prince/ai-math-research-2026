import Mathlib.Data.ZMod.Basic
namespace MidsquareLate
abbrev F := ZMod 101

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem check50 : ∀ x r : F, r^2=50*x^2 → x=0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem check2 : ∀ x r : F, r^2=2*x^2 → x=0 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem mul_check : ∀ x y : F, x≠0 → x*y=0 → y=0 := by decide

theorem square_zero : ∀ x : F, x^2=0 → x=0 := by decide

theorem norm7 (x : F) : x^2 + (7*x)^2 = 50*x^2 := by grind
theorem norm2 (x : F) : (0-x)^2 + (0-x)^2 = 2*x^2 := by grind

theorem force_divisibility {D L x y r s : Int}
    (hD : ¬ (101 : Int) ∣ D)
    (line : D * (y - 7*x) = 101*L)
    (near : r^2 = x^2+y^2)
    (far : s^2 = (x-L)^2+(y-L)^2) :
    (101 : Int) ∣ L ∧ (101 : Int) ∣ x ∧ (101 : Int) ∣ y ∧
      (101 : Int) ∣ r ∧ (101 : Int) ∣ s := by
  have h101 : (101 : F) = 0 := by decide
  have hDf : (D : F) ≠ 0 := fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D 101).mp h)
  have line' : (D : F) * ((y : F) - 7*(x : F)) = 0 := by
    simpa [h101] using congrArg (fun z : Int => (z : F)) line
  have hy : (y : F) = 7*(x : F) := sub_eq_zero.mp (mul_check _ _ hDf line')
  have n : (r : F)^2 = (x : F)^2+(y : F)^2 := by
    simpa using congrArg (fun z : Int => (z : F)) near
  have f : (s : F)^2 = ((x : F)-(L : F))^2+((y : F)-(L : F))^2 := by
    simpa using congrArg (fun z : Int => (z : F)) far
  have hx0 : (x : F) = 0 := check50 (x : F) (r : F) (by simpa only [hy, norm7] using n)
  have hy0 : (y : F) = 0 := by simp [hy,hx0]
  have hL0 : (L : F) = 0 := check2 (L : F) (s : F) (by simpa only [hx0, hy0, norm2] using f)
  have hr0 : (r : F) = 0 := square_zero _ (by simpa [hx0,hy0] using n)
  have hs0 : (s : F) = 0 := square_zero _ (by simpa [hx0,hy0,hL0] using f)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd L 101).mp hL0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 101).mp hx0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y 101).mp hy0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd r 101).mp hr0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd s 101).mp hs0⟩

theorem line_factors (D x y l : Int)
    (h : D * (101*y - 7*(101*x)) = 101*(101*l)) :
    D * (y-7*x) = 101*l := by
  apply (Int.mul_eq_mul_left_iff (by decide : (101 : Int) ≠ 0)).mp
  grind

theorem near_factors (x y r : Int)
    (h : (101*r)^2 = (101*x)^2 + (101*y)^2) :
    r^2 = x^2+y^2 := by
  apply (Int.mul_eq_mul_left_iff (by decide : (10201 : Int) ≠ 0)).mp
  grind

theorem far_factors (l x y s : Int)
    (h : (101*s)^2 = (101*x-101*l)^2 + (101*y-101*l)^2) :
    s^2 = (x-l)^2+(y-l)^2 := by
  apply (Int.mul_eq_mul_left_iff (by decide : (10201 : Int) ≠ 0)).mp
  grind

theorem no_integral_scaled (n : Nat) :
  ∀ {D x y r s : Int}, 0<n → ¬ (101 : Int) ∣ D →
    D * (y-7*x) = 101*(n : Int) →
    r^2 = x^2+y^2 →
    s^2 = (x-(n : Int))^2+(y-(n : Int))^2 → False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D x y r s hpos hD line near far
    obtain ⟨⟨l, hl⟩, ⟨x', hx⟩, ⟨y', hy⟩, ⟨r', hr⟩, ⟨s', hs⟩⟩ :=
      force_divisibility hD line near far
    have hlpos : 0 < l.toNat := by omega
    have hlt : l.toNat < n := by omega
    have hlcast : (l.toNat : Int) = l := by omega
    rw [hl,hx,hy] at line
    rw [hx,hy,hr] at near
    rw [hl,hx,hy,hs] at far
    apply ih l.toNat hlt (D := D) (x := x') (y := y') (r := r') (s := s') hlpos hD
    · rw [hlcast]
      apply line_factors
      exact line
    · exact near_factors _ _ _ near
    · rw [hlcast]
      exact far_factors _ _ _ _ far

#print axioms force_divisibility
#print axioms no_integral_scaled
end MidsquareLate
