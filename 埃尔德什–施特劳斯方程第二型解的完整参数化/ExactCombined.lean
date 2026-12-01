/-
Copyright (c) 2026 WZMStudio. Released under the Apache 2.0 license.
Independent formalization of the canonical Type II parametrization.
This file does not prove the Erdős–Straus conjecture.
-/
import FormalConjectures.ErdosProblems.«242»

/-! Complete normalized Type II parameters, their inverse, uniqueness, and order. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Erdos242.TypeII

/-- Positive normalized parameters, with the two divisible denominators labelled. -/
def Parameters (p x y z a b c d : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime a b ∧
  x = a * b * c ∧ y = p * a * c * d ∧ z = p * b * c * d ∧
  4 * a * b * c * d = p * d + a + b

private theorem clear_denominators {p x y z : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (4 / p : ℚ) = 1 / x + 1 / y + 1 / z ↔
      4 * x * y * z = p * (y * z + x * z + x * y) := by
  have hpq : (p : ℚ) ≠ 0 := by positivity
  have hxq : (x : ℚ) ≠ 0 := by positivity
  have hyq : (y : ℚ) ≠ 0 := by positivity
  have hzq : (z : ℚ) ≠ 0 := by positivity
  constructor
  · intro h
    have hq : (4 : ℚ) * x * y * z = p * (y * z + x * z + x * y) := by
      field_simp [hpq, hxq, hyq, hzq] at h
      nlinarith only [h]
    exact_mod_cast hq
  · intro h
    have hq : (4 : ℚ) * x * y * z = p * (y * z + x * z + x * y) := by
      exact_mod_cast h
    field_simp [hpq, hxq, hyq, hzq]
    nlinarith only [hq]

/-- Necessity uses gcd reduction and Euclid's lemma, not a search over residues. -/
theorem parametrization_iff {p x y z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hpx : ¬ p ∣ x) :
    ((4 / p : ℚ) = 1 / x + 1 / y + 1 / z ∧ p ∣ y ∧ p ∣ z) ↔
      ∃ a b c d : ℕ, Parameters p x y z a b c d := by
  constructor
  · rintro ⟨he, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
    have hu : 0 < u := by nlinarith
    have hv : 0 < v := by nlinarith
    have he0 := (clear_denominators hp.pos hx hy hz).mp he
    have he1 : 4 * x * u * v = p * u * v + x * (u + v) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hp.pos)
      nlinarith only [he0]
    obtain ⟨a, b, hab, huab, hvab⟩ := Nat.exists_coprime u v
    let g := Nat.gcd u v
    change u = a * g at huab
    change v = b * g at hvab
    have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
    have ha : 0 < a := by nlinarith [huab]
    have hb : 0 < b := by nlinarith [hvab]
    have he2 : 4 * x * a * b * g = p * a * b * g + x * (a + b) := by
      apply Nat.eq_of_mul_eq_mul_right hg
      rw [huab, hvab] at he1
      nlinarith only [he1]
    have hcop : Nat.Coprime (a * b) (a + b) :=
      (Nat.coprime_self_add_right.mpr hab).mul_left
        (Nat.coprime_add_self_right.mpr hab.symm)
    have habx : a * b ∣ x := by
      apply hcop.dvd_of_dvd_mul_right
      apply (Nat.dvd_add_iff_right (show a * b ∣ p * a * b * g from
        ⟨p * g, by ring⟩)).mpr
      rw [← he2]
      exact ⟨4 * x * g, by ring⟩
    obtain ⟨c, hxc⟩ := habx
    have hc : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro hc0
      rw [hc0, mul_zero] at hxc
      omega
    have he3 : 4 * a * b * c * g = p * g + c * (a + b) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb)
      rw [hxc] at he2
      nlinarith only [he2]
    have hpc : ¬ p ∣ c := by
      intro h
      apply hpx
      rw [hxc]
      exact dvd_mul_of_dvd_right h (a * b)
    have hcg : c ∣ g := by
      apply (hp.coprime_iff_not_dvd.mpr hpc).symm.dvd_of_dvd_mul_left
      apply (Nat.dvd_add_iff_left (show c ∣ c * (a + b) from dvd_mul_right _ _)).mpr
      rw [← he3]
      exact ⟨4 * a * b * g, by ring⟩
    obtain ⟨d, hgd⟩ := hcg
    have hd : 0 < d := by nlinarith [hgd]
    refine ⟨a, b, c, d, ha, hb, hc, hd, hab, hxc, ?_, ?_, ?_⟩
    · change p * u = p * a * c * d
      change g = c * d at hgd
      change u = a * g at huab
      rw [huab, hgd]
      ring
    · change p * v = p * b * c * d
      change g = c * d at hgd
      change v = b * g at hvab
      rw [hvab, hgd]
      ring
    · apply Nat.eq_of_mul_eq_mul_left hc
      rw [hgd] at he3
      nlinarith only [he3]
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hab, rfl, rfl, rfl, he⟩
    refine ⟨?_, ⟨a * c * d, by ring⟩, ⟨b * c * d, by ring⟩⟩
    apply (clear_denominators hp.pos hx hy hz).mpr
    calc
      4 * (a * b * c) * (p * a * c * d) * (p * b * c * d) =
          (4 * a * b * c * d) * (p * p * a * b * c * c * d) := by ring
      _ = (p * d + a + b) * (p * p * a * b * c * c * d) := by rw [he]
      _ = p * (p * a * c * d * (p * b * c * d) +
          a * b * c * (p * b * c * d) + a * b * c * (p * a * c * d)) := by ring

/-- The inverse map is explicit; the normalization removes all duplicate parameters. -/
theorem parameter_recovery {p x y z a b c d : ℕ} (hp : 0 < p)
    (h : Parameters p x y z a b c d) :
    Nat.gcd y z = p * c * d ∧
    a = y / Nat.gcd y z ∧ b = z / Nat.gcd y z ∧
    c = x / (a * b) ∧ d = Nat.gcd y z / (p * c) := by
  rcases h with ⟨ha, hb, hc, hd, hab, hx, hy, hz, he⟩
  have ht : 0 < p * c * d := by positivity
  have hg : Nat.gcd y z = p * c * d := by
    calc
      Nat.gcd y z = Nat.gcd ((p * c * d) * a) ((p * c * d) * b) := by
        rw [hy, hz]
        congr 1 <;> ring
      _ = (p * c * d) * Nat.gcd a b := Nat.gcd_mul_left _ _ _
      _ = p * c * d := by rw [hab.gcd_eq_one, mul_one]
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · rw [hg, hy, show p * a * c * d = (p * c * d) * a by ring]
    exact (Nat.mul_div_cancel_left a ht).symm
  · rw [hg, hz, show p * b * c * d = (p * c * d) * b by ring]
    exact (Nat.mul_div_cancel_left b ht).symm
  · rw [hx]
    exact (Nat.mul_div_cancel_left c (Nat.mul_pos ha hb)).symm
  · rw [hg]
    exact (Nat.mul_div_cancel_left d (Nat.mul_pos hp hc)).symm

theorem parameters_unique {p x y z a b c d a' b' c' d' : ℕ} (hp : 0 < p)
    (h : Parameters p x y z a b c d) (h' : Parameters p x y z a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  obtain ⟨hg, ha, hb, hc, hd⟩ := parameter_recovery hp h
  obtain ⟨hg', ha', hb', hc', hd'⟩ := parameter_recovery hp h'
  have ea : a = a' := ha.trans ha'.symm
  have eb : b = b' := hb.trans hb'.symm
  have ec : c = c' := by rw [hc, hc', ea, eb]
  exact ⟨ea, eb, ec, by rw [hd, hd', ec]⟩

/-- Exact translation of the platform's strict denominator order. -/
theorem parameter_order {p x y z a b c d : ℕ} (hp : 0 < p)
    (h : Parameters p x y z a b c d) :
    (x < y ∧ y < z) ↔ (a < b ∧ b < p * d) := by
  rcases h with ⟨ha, hb, hc, hd, hab, rfl, rfl, rfl, he⟩
  have hxy : a * b * c < p * a * c * d ↔ b < p * d := by
    rw [show a * b * c = b * (a * c) by ring,
      show p * a * c * d = (p * d) * (a * c) by ring]
    exact Nat.mul_lt_mul_right (Nat.mul_pos ha hc)
  have hyz : p * a * c * d < p * b * c * d ↔ a < b := by
    rw [show p * a * c * d = a * (p * c * d) by ring,
      show p * b * c * d = b * (p * c * d) by ring]
    exact Nat.mul_lt_mul_right (by positivity)
  rw [hxy, hyz, and_comm]

theorem ordered_parametrization_iff {p x y z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hpx : ¬ p ∣ x) :
    ((4 / p : ℚ) = 1 / x + 1 / y + 1 / z ∧ p ∣ y ∧ p ∣ z ∧ x < y ∧ y < z) ↔
      ∃ a b c d : ℕ, Parameters p x y z a b c d ∧ a < b ∧ b < p * d := by
  constructor
  · rintro ⟨he, hpy, hpz, hxy, hyz⟩
    obtain ⟨a, b, c, d, h⟩ := (parametrization_iff hp hx hy hz hpx).mp ⟨he, hpy, hpz⟩
    exact ⟨a, b, c, d, h, (parameter_order hp.pos h).mp ⟨hxy, hyz⟩⟩
  · rintro ⟨a, b, c, d, h, hab, hbd⟩
    obtain ⟨he, hpy, hpz⟩ := (parametrization_iff hp hx hy hz hpx).mpr ⟨a, b, c, d, h⟩
    exact ⟨he, hpy, hpz, (parameter_order hp.pos h).mpr ⟨hab, hbd⟩⟩

end Erdos242.TypeII

#print axioms Erdos242.TypeII.parametrization_iff
#print axioms Erdos242.TypeII.parameter_recovery
#print axioms Erdos242.TypeII.parameters_unique
#print axioms Erdos242.TypeII.parameter_order
#print axioms Erdos242.TypeII.ordered_parametrization_iff


/- Expanded root guards and a type-only check of the still-open parent problem. -/

set_option autoImplicit false

namespace TypeIIExactAudit

/-- Checks only the parent's type; it is deliberately not a proof of the parent. -/
theorem parent_type : (type_of% @_root_.Erdos242.erdos_242) =
    (∀ (n : ℕ), 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) := rfl

/-- Fully expanded independent target, with the solution resolved from `_root_`. -/
theorem expanded_target {p x y z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hpx : ¬ p ∣ x) :
    ((4 / p : ℚ) = 1 / x + 1 / y + 1 / z ∧ p ∣ y ∧ p ∣ z) ↔
    ∃ a b c d : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime a b ∧
      x = a * b * c ∧ y = p * a * c * d ∧ z = p * b * c * d ∧
      4 * a * b * c * d = p * d + a + b :=
  @_root_.Erdos242.TypeII.parametrization_iff p x y z hp hx hy hz hpx

theorem expanded_ordered_target {p x y z : ℕ} (hp : p.Prime)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hpx : ¬ p ∣ x) :
    ((4 / p : ℚ) = 1 / x + 1 / y + 1 / z ∧ p ∣ y ∧ p ∣ z ∧ x < y ∧ y < z) ↔
    ∃ a b c d : ℕ,
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime a b ∧
        x = a * b * c ∧ y = p * a * c * d ∧ z = p * b * c * d ∧
        4 * a * b * c * d = p * d + a + b) ∧ a < b ∧ b < p * d :=
  @_root_.Erdos242.TypeII.ordered_parametrization_iff p x y z hp hx hy hz hpx

/-- A nonempty strict example; the theorem still does not assert solvability for all primes. -/
theorem example_five :
    (4 / 5 : ℚ) = 1 / 2 + 1 / 5 + 1 / 10 ∧
    _root_.Erdos242.TypeII.Parameters 5 2 5 10 1 2 1 1 := by
  norm_num [_root_.Erdos242.TypeII.Parameters, Nat.Coprime]

end TypeIIExactAudit

#print axioms Erdos242.TypeII.parametrization_iff
#print axioms Erdos242.TypeII.parameter_recovery
#print axioms Erdos242.TypeII.parameters_unique
#print axioms Erdos242.TypeII.parameter_order
#print axioms Erdos242.TypeII.ordered_parametrization_iff
#print axioms TypeIIExactAudit.parent_type
#print axioms TypeIIExactAudit.expanded_target
#print axioms TypeIIExactAudit.expanded_ordered_target
#print axioms TypeIIExactAudit.example_five
