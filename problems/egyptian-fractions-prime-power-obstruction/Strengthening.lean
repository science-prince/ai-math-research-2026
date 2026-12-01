import FormalConjectures.ErdosProblems.«292»
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-! Known elementary denominator obstructions, independently formalized. -/

open Finset

namespace EgyptianFractionObstruction

/-- In an integral sum of distinct unit fractions with positive denominators,
each denominator divides the LCM of all the other denominators. -/
theorem denominator_dvd_lcm_erase (s : Finset ℕ)
    (hpos : ∀ d ∈ s, 0 < d) (z : ℤ)
    (hsum : ∑ d ∈ s, (d : ℚ)⁻¹ = z) {n : ℕ} (hn : n ∈ s) :
    n ∣ (s.erase n).lcm id := by
  have h := Finset.Rat.den_sum_dvd_lcm_den (s.erase n) (fun d : ℕ => (d : ℚ)⁻¹)
  rw [eq_sub_of_add_eq ((sum_erase_add s (fun d : ℕ => (d : ℚ)⁻¹) hn).trans hsum)] at h
  simp only [Rat.intCast_sub_den, Rat.inv_natCast_den_of_pos (hpos n hn)] at h
  have hlcm : (s.erase n).lcm (fun d => (d : ℚ)⁻¹.den) =
      (s.erase n).lcm id := by
    apply Finset.lcm_congr rfl
    intro d hd
    exact Rat.inv_natCast_den_of_pos (hpos d (mem_erase.1 hd).2)
  exact hlcm ▸ h

/-- Every prime power dividing a denominator also divides some other denominator.
Thus a unique strict maximum of a p-adic denominator valuation is impossible. -/
theorem prime_power_repeats (s : Finset ℕ) (hpos : ∀ d ∈ s, 0 < d)
    (z : ℤ) (hsum : ∑ d ∈ s, (d : ℚ)⁻¹ = z)
    {n p k : ℕ} (hn : n ∈ s) (hp : p.Prime) (hk : 0 < k) (hpn : p ^ k ∣ n) :
    ∃ d ∈ s.erase n, p ^ k ∣ d := by
  have hL := hpn.trans (denominator_dvd_lcm_erase s hpos z hsum hn)
  have hv := (hp.pow_dvd_iff_le_factorization
    (lcm_ne_zero_iff.2 fun d hd => (hpos d (mem_erase.1 hd).2).ne')).1 hL
  rw [factorization_lcm (fun d hd => (hpos d (mem_erase.1 hd).2).ne') p] at hv
  obtain ⟨d, hd, hkd⟩ := (Finset.le_sup_iff hk).1 hv
  exact ⟨d, hd, (hp.pow_dvd_iff_le_factorization
    (hpos d (mem_erase.1 hd).2).ne').2 hkd⟩

end EgyptianFractionObstruction

#print axioms EgyptianFractionObstruction.denominator_dvd_lcm_erase
#print axioms EgyptianFractionObstruction.prime_power_repeats
