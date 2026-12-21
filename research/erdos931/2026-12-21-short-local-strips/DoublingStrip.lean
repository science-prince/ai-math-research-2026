import Std

namespace Erdos931DoublingStrip

/-- A late multiple of a point in the earlier interval is strictly between that
point and its triple, once the early start passes the width-controlled threshold. -/
theorem twice_of_incidence
    (a b k l p q : Nat) (hlarge : 2 * k + l < a + 2)
    (hdisj : a + k ≤ b) (hnear : b + 1 ≤ 2 * (a + k))
    (hpa : a ≤ p) (hpb : p < a + k) (hqa : b ≤ q) (hqb : q + 1 ≤ b + l)
    (hdiv : p ∣ q) : q = 2 * p := by
  have hmin : p < q := by omega
  have hmax : q < 3 * p := by omega
  obtain ⟨m, hmul⟩ := hdiv
  have hm_lo : 2 ≤ m := by
    by_cases hn : 2 ≤ m
    · exact hn
    · have hh : p * m ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
      simp only [Nat.mul_one] at hh
      omega
  have hm_hi : m ≤ 2 := by
    by_cases hn : m ≤ 2
    · exact hn
    · have hh : p * 3 ≤ p * m := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_comm p 3] at hh
      omega
  have h2 : m = 2 := by omega
  simpa [h2, Nat.mul_comm] using hmul

/-- The slope-2 affine strip includes every pair having a shared large
divisor equal to one term in the earlier interval. No primality is needed in
this auxiliary location argument. -/
theorem signed_offset_bounds
    (a b k l p q : Nat) (_hk : 1 ≤ k)
    (hdisj : a + k ≤ b) (hnear : b + 1 ≤ 2 * (a + k))
    (hpa : a ≤ p) (hpb : p < a + k) (hqa : b ≤ q) (hqb : q + 1 ≤ b + l)
    (hdiv : p ∣ q) :
    (2 : Int) - k - l ≤ (b : Int) - 2 * a ∧
      (b : Int) - 2 * a ≤ 2 * k - 1 := by
  constructor
  · by_cases h : 2 * k + l < a + 2
    · have htwo := twice_of_incidence a b k l p q h hdisj hnear hpa hpb hqa hqb hdiv
      omega
    · omega
  · omega

/-- A common divisor of both interval terms divides their signed doubling
residual. We only use this at fixed short offsets and positions. -/
theorem divides_residual (p x y : Int) (hx : p ∣ x) (hy : p ∣ y) :
    p ∣ y - 2 * x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  refine ⟨v - 2*u, ?_⟩
  rw [hu,hv,Int.mul_sub,← Int.mul_assoc,Int.mul_comm 2 p,Int.mul_assoc]

/-- Width three and the midpoint offset 1 leave both odd late positions
unmatched; every possible common divisor comes from a listed residual. -/
theorem width_three_middle_residuals :
    ([0,2].flatMap fun j : Int => [0,1,2].map fun i : Int => 1+j-2*i)
      = [1,-1,-3,3,1,-1] := by decide

theorem finite_catalogue_strip_count :
    (List.range 8).foldl (fun s k => s + (k+1) * (48+2*(k+3))) 0 = 2280 := by
  decide
/-- An early term 2p can be incident only with 3p or 4p in the late block
past the small-width direct-enumeration cutoff. -/
theorem three_or_four_of_twice
    (a b k l p q : Nat) (hlarge : 4 * k + 2 * l < a + 4)
    (hdisj : a + k ≤ b) (hnear : b + 1 ≤ 2 * (a + k))
    (hpa : a ≤ 2 * p) (hpb : 2 * p < a + k) (hqa : b ≤ q) (hqb : q + 1 ≤ b + l)
    (hdiv : p ∣ q) : q = 3 * p ∨ q = 4 * p := by
  have hmin : 2 * p < q := by omega
  have hmax : q < 5 * p := by omega
  obtain ⟨m, hmul⟩ := hdiv
  have hm_lo : 3 ≤ m := by
    by_cases hn : 3 ≤ m
    · exact hn
    · have hh : p * m ≤ p * 2 := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_comm p 2] at hh
      omega
  have hm_hi : m ≤ 4 := by
    by_cases hn : m ≤ 4
    · exact hn
    · have hh : p * 5 ≤ p * m := Nat.mul_le_mul_left p (by omega)
      rw [Nat.mul_comm p 5] at hh
      omega
  have hh : m = 3 ∨ m = 4 := by omega
  rcases hh with h | h
  · left
    simpa [h, Nat.mul_comm] using hmul
  · right
    simpa [h, Nat.mul_comm] using hmul

/-- No proportional early term can meet both of these late positions. -/
theorem unmatched_two_in_three_halves_prefix (e : Int) :
    ∃ i j : Int, 0 ≤ i ∧ i < j ∧ j ≤ 2 ∧
      (e + 2*i) % 3 ≠ 0 ∧ (e + 2*j) % 3 ≠ 0 := by
  have h : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
  rcases h with h | h | h
  · exact ⟨1, 2, by omega⟩
  · exact ⟨0, 2, by omega⟩
  · exact ⟨0, 1, by omega⟩

end Erdos931DoublingStrip

#print axioms Erdos931DoublingStrip.twice_of_incidence
#print axioms Erdos931DoublingStrip.signed_offset_bounds
#print axioms Erdos931DoublingStrip.divides_residual
#print axioms Erdos931DoublingStrip.width_three_middle_residuals
#print axioms Erdos931DoublingStrip.finite_catalogue_strip_count

#print axioms Erdos931DoublingStrip.three_or_four_of_twice
#print axioms Erdos931DoublingStrip.unmatched_two_in_three_halves_prefix
