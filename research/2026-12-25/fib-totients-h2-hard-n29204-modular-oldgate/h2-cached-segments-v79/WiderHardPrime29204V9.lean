import WiderModularData29204V7

namespace WiderHardPrime29204V9
open WiderModularStripGenericV4 WiderModularData29204V7

private def tdLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if p < d * d then true else (p % d != 0 && tdLoop p fuel (d + 1))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem tdLoop_sound (p : ℕ) : ∀ fuel d, tdLoop p fuel d = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [tdLoop] at h
  | succ fuel ih =>
    intro d h e hde hep hdvd
    simp only [tdLoop] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [hlt, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with heq | hlt2
      · subst heq; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 e hlt2 hep hdvd

private def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && tdLoop p 1450 2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime_of_td {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  exact tdLoop_sound p 1450 2 h.2 _ hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)


set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem exactTrialKeys : (keys ex).all isPrimeTD = true := by decide +kernel

theorem keysPrime (p : Nat) (hp : p ∈ keys ex) : p.Prime :=
  prime_of_td ((List.all_eq_true.mp exactTrialKeys) p hp)

#print axioms exactTrialKeys
#print axioms keysPrime
end WiderHardPrime29204V9
