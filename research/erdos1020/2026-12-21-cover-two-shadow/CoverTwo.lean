import Std

set_option autoImplicit false
namespace WiderCoverTwo

/-- Square Hall budget: a deficient u-set leaves this many zeros
minus t, with strict positivity for 1 < u < t. -/
theorem square_hall_identity (t u : Int) :
    u * (t + 1 - u) - t = (u - 1) * (t - u) := by
  grind

theorem square_hall_lower (t u : Int) (h1 : 1 ≤ u) (ht : u ≤ t) :
    t ≤ u * (t + 1 - u) := by
  have h : 0 ≤ (u - 1) * (t - u) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [← square_hall_identity] at h
  omega

theorem square_hall_strict (t u : Int) (h1 : 1 < u) (ht : u < t) :
    t < u * (t + 1 - u) := by
  have h : 0 < (u - 1) * (t - u) :=
    Int.mul_pos (by omega) (by omega)
  rw [← square_hall_identity] at h
  omega

/-- Interior rectangular Hall sets need strictly more than 2M zeros. -/
theorem interior_hall_strict (m q : Int) (_hm : 5 ≤ m)
    (h3 : 3 ≤ q) (hq : q ≤ m-1) :
    2*m < q*(m+2-q) := by
  have e : q*(m+2-q) - 3*(m-1) = (q-3)*(m-1-q) := by grind
  have h : 0 ≤ (q-3)*(m-1-q) :=
    Int.mul_nonneg (by omega) (by omega)
  rw [← e] at h
  omega

/-- For a tight board, discarding at most M witnesses per shadow slot
pays the right-hand side only once per slot. -/
theorem tight_charge (m d q h theta : Rat) (hd : d=2*m)
    (hθ : 0 ≤ theta) (hw : m-m*h ≤ q) :
    2*m+m*theta-m*theta*h ≤ d+theta*q := by
  have e : 0 ≤ q-(m-m*h) := by grind
  have he := Rat.mul_nonneg hθ e
  grind

theorem large_charge (m d q h theta : Rat) (hm : 0 ≤ m)
    (hθ : 0 ≤ theta) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (hd : 2*m+1 ≤ d) (hgate : m*theta ≤ 1) :
    2*m+m*theta-m*theta*h ≤ d+theta*q := by
  have e1 := Rat.mul_nonneg hθ hq
  have e2 := Rat.mul_nonneg (Rat.mul_nonneg hm hθ) hh
  grind

theorem low_charge (m d q h theta : Rat) (hm : 0 ≤ m)
    (hθ : 0 ≤ theta) (hq : 0 ≤ q) (hh : 0 ≤ h) (hd : m+1 ≤ d) :
    2*m+m*theta-(m-1+m*theta)-m*theta*h ≤ d+theta*q := by
  have e1 := Rat.mul_nonneg hθ hq
  have e2 := Rat.mul_nonneg (Rat.mul_nonneg hm hθ) hh
  grind

/-- Scalar shadow coefficient, with s = M - 1 and c = C(R,2). -/
theorem shadow_coefficient (m c : Rat) (hc : 2*c=m*(m+1)) :
    2*(c-m) = m*(m-1) := by
  grind

theorem rank_five_h2_parameters :
    5 ≤ (5 : Nat) ∧ 41 ≤ (41 : Nat) ∧ (41 : Nat) ≤ 300 ∧
      5*41 < (224 : Nat) ∧ 2*224 < (3*5-1)*(41-1) ∧
      41*4+1 ≤ (224 : Nat)-42 := by
  decide +kernel

theorem rank_five_power_gate :
    (820 : Nat)^4 * 41 = 18536992160000 ∧
      (1831 : Nat)^4 = 11239665258721 ∧
      (1831 : Nat)^4 < 820^4 * 41 ∧
      (41 : Nat)*4 = 164 ∧ (164 : Nat) < 179 := by
  decide +kernel

#print axioms square_hall_identity
#print axioms square_hall_lower
#print axioms square_hall_strict
#print axioms interior_hall_strict
#print axioms tight_charge
#print axioms large_charge
#print axioms low_charge
#print axioms shadow_coefficient
#print axioms rank_five_h2_parameters
#print axioms rank_five_power_gate

end WiderCoverTwo
