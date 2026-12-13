import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace OeisA396843
open PowerSeries

def SourceEquation (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 0 ∧ coeff 1 A = 1 ∧
    A.subst (X * A - 3 * X * A ^ 2) = X ^ 2

noncomputable def series : PowerSeries ℤ := Classical.epsilon SourceEquation

noncomputable def a (n : ℕ) : ℤ := coeff n series

end OeisA396843

open PowerSeries OeisA396843

noncomputable section

def u (f : ℤ⟦X⟧) := X * f - 3 * X * f ^ 2
def o (f : ℤ⟦X⟧) := f.subst (u f)
lemma hs (f : ℤ⟦X⟧) : HasSubst (u f) := .of_constantCoeff_zero' (by simp [u])

lemma K (h a b : ℤ⟦X⟧) {e} (H : X ^ e ∣ u a - u b) : X ^ e ∣ h.subst (u a) - h.subst (u b) :=
  X_pow_dvd_iff.2 fun n hn => by
    rw [map_sub, coeff_subst' (hs _), coeff_subst' (hs _), sub_eq_zero]
    refine finsum_congr fun k => ?_
    obtain ⟨q, hq⟩ := H.trans (sub_dvd_pow_sub_pow _ _ k)
    rw [sub_eq_iff_eq_add.1 hq]; simp [coeff_X_pow_mul', hn.not_ge]

lemma L {f g : ℤ⟦X⟧} {k} (hg : constantCoeff g = 0 ∧ coeff 1 g = 1)
    (H : X ^ (k + 2) ∣ f - g) : X ^ (k + 4) ∣ o f - o g - X * (f - g) := by
  obtain ⟨q, hq⟩ := H
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 hg.1
  obtain ⟨r, hr⟩ : X ^ 2 ∣ X * g - X := X_pow_dvd_iff.2 fun n hn => by
    interval_cases n <;> simp_all [coeff_succ_X_mul]
  obtain rfl := eq_add_of_sub_eq hq
  set f := X ^ (k + 2) * q + X * g
  set p := X ^ (k + 1) * q + g
  obtain ⟨E, hE⟩ := K r f (X * g) (e := k + 3) ⟨q * (1 - 3 * (f + X * g)), by unfold u; simp [f]; ring⟩
  have e1 := congrArg (subst (u f)) hr
  have e2 := congrArg (subst (u (X * g))) hr
  simp only [o, subst_mul (hs _), subst_sub (hs _), subst_pow (hs _), subst_X (hs _)] at e1 e2 ⊢
  generalize subst (u f) r = A at *; generalize subst (u (X * g)) r = B at *
  have hp : u f ^ (k + 2) = X ^ (2 * (k + 2)) * (p - 3 * X * p ^ 2) ^ (k + 2) := by
    rw [pow_mul, ← mul_pow]; unfold u; simp [f, p]; ring
  have h1 : f.subst (u f) = u f ^ (k + 2) * q.subst (u f) + u f * g.subst (u f) := by
    conv_lhs => simp only [f]
    rw [subst_add (hs _), subst_mul (hs _), subst_mul (hs _), subst_pow (hs _), subst_X (hs _)]
  refine ⟨X ^ k * (p - 3 * X * p ^ 2) ^ (k + 2) * q.subst (u f) - 3 * q * (p + g) +
      q * (1 - 3 * (f + X * g)) * X * (p - 3 * X * p ^ 2 + g - 3 * X * g ^ 2) * A +
      X ^ 3 * (g - 3 * X * g ^ 2) ^ 2 * E, ?_⟩
  unfold u at *
  linear_combination h1 + e1 - e2 + (X * (X * g) - 3 * X * (X * g) ^ 2) ^ 2 * hE +
    subst (X * f - 3 * X * f ^ 2) q * hp

def st : ℕ → ℤ⟦X⟧
  | 0 => X
  | n + 1 => st n - C (coeff (n + 3) (o (st n))) * X ^ (n + 2)

lemma st0 (n) : constantCoeff (st n) = 0 ∧ coeff 1 (st n) = 1 := by
  induction n <;> simp_all [st, coeff_mul_X_pow']

lemma stc (n) : X ^ (n + 3) ∣ o (st n) - X ^ 2 := by
  induction n with
  | zero => exact ⟨-3, by rw [st, o, subst_X (hs _)]; unfold u; ring⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨W, hW⟩ := L (f := st (n + 1)) (st0 n) ⟨-C (coeff (n + 3) (o (st n))), by rw [st]; ring⟩
    have : coeff (n + 3) (o (st n)) = constantCoeff q := by
      simpa [coeff_X_pow, coeff_X_pow_mul'] using congr(coeff (n + 3) $hq)
    obtain ⟨V, hV⟩ := X_dvd_iff.2 (by simp : constantCoeff (q - C (constantCoeff q)) = 0)
    exact ⟨W + V, by rw [← this] at hV; rw [st] at *; linear_combination hW + hq + X ^ (n + 3) * hV⟩

lemma stab {n m} (h : n ≤ m) : X ^ (n + 2) ∣ st m - st n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [st, sub_right_comm]; exact dvd_sub ih ((pow_dvd_pow X (by omega)).mul_left _)

def se : ℤ⟦X⟧ := mk fun n => coeff n (st n)

lemma sea (n) : X ^ (n + 2) ∣ se - st n := X_pow_dvd_iff.2 fun k hk => by
  rw [map_sub, se, coeff_mk]
  rcases le_total k n with h | h <;> have := X_pow_dvd_iff.1 (stab h) k (by omega) <;>
    simp at this <;> linarith

lemma U {f g : ℤ⟦X⟧} (hf : constantCoeff f = 0 ∧ coeff 1 f = 1) (hg : constantCoeff g = 0 ∧ coeff 1 g = 1)
    (k) (h : X ^ (k + 3) ∣ o f - o g) : X ^ (k + 2) ∣ f - g := by
  induction k with
  | zero => exact X_pow_dvd_iff.2 fun n hn => by interval_cases n <;> simp [hf, hg]
  | succ k ih =>
    obtain ⟨W, hW⟩ := L hg (ih ((pow_dvd_pow X (by omega)).trans h))
    obtain ⟨V, hV⟩ := h
    exact ⟨V - W, mul_left_cancel₀ X_ne_zero (by linear_combination hV - hW)⟩

@[simp] lemma cn {n m : ℕ} [m.AtLeastTwo] (h : n ≠ 0) : coeff n (no_index (OfNat.ofNat m : ℤ⟦X⟧)) = 0 := by
  rw [← map_ofNat C, coeff_C, if_neg h]

end

theorem OMA.solution : a 5 = 975 := by
  have hS : SourceEquation series := Classical.epsilon_spec ⟨se, by simp [se, st], by simpa [se] using (st0 1).2, by
    show o se = X ^ 2; ext n
    obtain ⟨W, hW⟩ := L (st0 n) (sea n)
    obtain ⟨q, hq⟩ := stc n; obtain ⟨p, hp⟩ := sea n
    simpa [sub_eq_zero, coeff_X_pow_mul'] using
      congr(coeff n $(show o se - X ^ 2 = X ^ (n + 3) * (X * W + p + q) by linear_combination hW + hq + X * hp))⟩
  have h := U ⟨hS.1, hS.2.1⟩ (g := X + 3 * X ^ 2 + 15 * X ^ 3 + 117 * X ^ 4 + 975 * X ^ 5)
    ⟨by simp, by simp [coeff_mul_X_pow']⟩ 4 ?_
  · simpa [a, coeff_X, coeff_mul_X_pow', sub_eq_zero, map_ofNat] using X_pow_dvd_iff.1 h 5 (by norm_num)
  rw [o, u, hS.2.2, o, ← coe_substAlgHom (hs _)]
  simp only [map_add, map_mul, map_pow, map_ofNat, coe_substAlgHom, subst_X (hs _)]
  refine X_pow_dvd_iff.2 fun n hn => ?_
  unfold u; ring_nf
  interval_cases n <;> simp [coeff_X_pow_mul', map_ofNat]

#print axioms OMA.solution
