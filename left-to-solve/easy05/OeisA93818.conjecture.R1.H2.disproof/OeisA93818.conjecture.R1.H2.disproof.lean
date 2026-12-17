import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace OeisA93818

/-- Exact definition from `FormalConjectures/OEIS/93818.lean`. -/
def a (n : ℕ) : ℕ :=
  Nat.gcd (harmonic n).num.natAbs n.factorial

end OeisA93818

namespace OMA.R_OeisA93818_conjecture_R1

/-- Exact definition of `H2` from merged `reductions/OeisA93818.conjecture.R1.lean` on `main`. -/
def H2 : Prop :=
  ∀ p : ℕ, 13 < p → ∃ n > 0, OeisA93818.a n = p

end OMA.R_OeisA93818_conjecture_R1

namespace OMA.Disproof_OeisA93818_conjecture_R1_H2

private lemma harmonic_eq_sum_Icc (n : ℕ) :
    harmonic n = ∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹ := by
  unfold harmonic
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

private lemma odd_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma harmonic_num_odd (n : ℕ) (hn : 0 < n) : ¬ (2 ∣ (harmonic n).num.natAbs) := by
  by_cases h1 : n = 1
  · subst h1
    simp [harmonic]
  · have h2 : 2 ≤ n := by omega
    set k := Nat.log 2 n
    have hk_pos : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by simpa using h2)
    have hpow_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    set S := Finset.Icc 1 n
    have hmem : 2 ^ k ∈ S := Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by norm_num), hpow_le⟩
    let oddPart : ℕ → ℕ := fun i => i / 2 ^ (i.factorization 2)
    have hodd_each : ∀ i ∈ S, Odd (oddPart i) := by
      intro i hi
      have hi0 : i ≠ 0 := by
        have := (Finset.mem_Icc.mp hi).1
        omega
      have hndvd : ¬ (2 ∣ oddPart i) := by
        intro hd
        have h1 : 2 ^ (i.factorization 2) ∣ i := Nat.ordProj_dvd i 2
        have h2' : 2 ^ (i.factorization 2 + 1) ∣ i := by
          rw [pow_succ]
          obtain ⟨q, hq⟩ := hd
          refine ⟨q, ?_⟩
          have hmul : 2 ^ (i.factorization 2) * oddPart i = i := Nat.mul_div_cancel' h1
          rw [hq] at hmul
          linarith
        exact absurd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hi0).mp h2') (by omega)
      exact Nat.odd_iff.mpr (by omega)
    set B : ℕ := ∏ i ∈ S, oddPart i
    have hB_odd : Odd B := odd_prod_finset S oddPart hodd_each
    have hdvd_other : ∀ i ∈ S.erase (2 ^ k), i ∣ 2 ^ (k - 1) * B := by
      intro i hi
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hine : i ≠ 2 ^ k := Finset.ne_of_mem_erase hi
      have hi_le : i ≤ n := (Finset.mem_Icc.mp hiS).2
      have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hiS).1
      have hnot_pow : ¬ (2 ^ k ∣ i) := by
        intro ⟨q, hq⟩
        have hq0 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · simp at hq; omega
          · exact hqpos
        have hq2 : q < 2 := by
          by_contra hge
          have : 2 ^ (k + 1) ≤ i := by
            rw [pow_succ, hq]
            exact Nat.mul_le_mul_left _ (by omega)
          omega
        have : q = 1 := by omega
        subst this
        exact hine (by simpa using hq)
      have hv_lt : i.factorization 2 < k := by
        by_contra hge
        have hle : k ≤ i.factorization 2 := by omega
        exact hnot_pow ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr hle)
      have hpow_dvd : 2 ^ (i.factorization 2) ∣ 2 ^ (k - 1) :=
        Nat.pow_dvd_pow 2 (by omega)
      have hodd_dvd : oddPart i ∣ B := Finset.dvd_prod_of_mem oddPart hiS
      have hi_eq : i = 2 ^ (i.factorization 2) * oddPart i :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd i 2)).symm
      rw [hi_eq]
      exact mul_dvd_mul hpow_dvd hodd_dvd
    set T : ℕ := ∑ i ∈ S.erase (2 ^ k), (2 ^ (k - 1) * B) / i
    have hsum_q : (2 ^ k * B : ℚ) * harmonic n = (B + 2 * T : ℚ) := by
      rw [harmonic_eq_sum_Icc, Finset.mul_sum, ← Finset.add_sum_erase _ _ hmem]
      have hfirst : (2 ^ k * B : ℚ) * ((2 ^ k : ℕ) : ℚ)⁻¹ = (B : ℚ) := by
        have hne : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hfirst]
      have hrest : ∑ x ∈ S.erase (2 ^ k), (2 ^ k * B : ℚ) * (x : ℚ)⁻¹ = (2 * T : ℚ) := by
        rw [show (2 * T : ℚ) = ∑ x ∈ S.erase (2 ^ k), (2 * (((2 ^ (k - 1) * B) / x : ℕ) : ℚ)) by
          simp only [T, Nat.cast_sum, Finset.mul_sum]]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
        have hi_ne : (i : ℚ) ≠ 0 := by positivity
        have hdiv : (i : ℚ) * (((2 ^ (k - 1) * B) / i : ℕ) : ℚ) = ((2 ^ (k - 1) * B : ℕ) : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' (hdvd_other i hi)
        have h2k : (2 ^ k : ℚ) = 2 * (2 ^ (k - 1) : ℚ) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [h2k]
        have hdiv' : (((2 ^ (k - 1) * B) / i : ℕ) : ℚ) = (2 ^ (k - 1) * B : ℚ) / (i : ℚ) := by
          rw [eq_div_iff hi_ne]
          simpa [mul_comm] using hdiv
        rw [hdiv']
        ring
      rw [hrest]
    have hrat_eq : ((2 ^ k * B : ℤ) * (harmonic n).num : ℚ) =
        ((B + 2 * T : ℤ) * (harmonic n).den : ℚ) := by
      have h1 := congrArg (fun q : ℚ => q * ((harmonic n).den : ℚ)) hsum_q
      rw [mul_assoc, Rat.mul_den_eq_num] at h1
      push_cast
      linarith
    have hint_eq : (2 ^ k * B : ℤ) * (harmonic n).num = (B + 2 * T : ℤ) * (harmonic n).den := by
      exact_mod_cast hrat_eq
    have h2_dvd_lhs : (2 : ℤ) ∣ (2 ^ k * B : ℤ) * (harmonic n).num := by
      have h2k : (2 : ℤ) ∣ (2 ^ k : ℤ) := by
        have : k = (k - 1) + 1 := by omega
        rw [this, pow_succ]
        exact dvd_mul_left 2 _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2k _) _
    rw [hint_eq] at h2_dvd_lhs
    have h2_dvd_den : 2 ∣ (harmonic n).den := by
      have hodd_rhs : ¬ ((2 : ℤ) ∣ (B + 2 * T : ℤ)) := by
        obtain ⟨m, hm⟩ := hB_odd
        omega
      rcases Int.prime_two.dvd_or_dvd h2_dvd_lhs with h | h
      · exact absurd h hodd_rhs
      · exact Int.natCast_dvd_natCast.mp h
    intro h2_dvd_num
    have hcop : Nat.Coprime (harmonic n).num.natAbs (harmonic n).den := (harmonic n).reduced
    have h2_dvd_1 : 2 ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd h2_dvd_num h2_dvd_den
    omega

theorem main : ¬ OMA.R_OeisA93818_conjecture_R1.H2 := by
  intro h
  obtain ⟨n, hn, ha⟩ := h 14 (by norm_num)
  have h2_dvd_a : 2 ∣ OeisA93818.a n := by rw [ha]; norm_num
  have h2_dvd_num : 2 ∣ (harmonic n).num.natAbs := dvd_trans h2_dvd_a (Nat.gcd_dvd_left _ _)
  exact harmonic_num_odd n hn h2_dvd_num

#print axioms main

end OMA.Disproof_OeisA93818_conjecture_R1_H2
