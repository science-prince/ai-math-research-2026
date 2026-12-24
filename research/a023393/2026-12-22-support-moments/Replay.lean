import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Set BigOperators

namespace HullRank
theorem rank_charge {ι : Type*} (s : Finset ι) (l : ι → ℝ) (z W : ℝ)
    (hlocal : ∀ i ∈ s, z ≤ l i) (hsum : (∑ i ∈ s, l i) ≤ W) :
    (s.card : ℝ) * z ≤ W := by
  calc
    (s.card : ℝ) * z = ∑ _i ∈ s, z := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, l i := Finset.sum_le_sum hlocal
    _ ≤ W := hsum

theorem allocate {f : ℝ → ℝ} (h : ConvexOn ℝ (Ici 0) f)
    (h0 : f 0 = 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x + f y ≤ f (x + y) := by
  by_cases hxy : x + y = 0
  · have hxx : x = 0 := by linarith
    have hyy : y = 0 := by linarith
    simp [hxx, hyy, h0]
  have hp : 0 < x + y := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
  have ha : 0 ≤ x / (x + y) := div_nonneg hx hp.le
  have hb : 0 ≤ y / (x + y) := div_nonneg hy hp.le
  have hs : x / (x + y) + y / (x + y) = 1 := by
    rw [← add_div, div_self hxy]
  have hs' : y / (x + y) + x / (x + y) = 1 := by
    simpa [add_comm] using hs
  have hx' : f x ≤ (x / (x + y)) * f (x + y) := by
    have hh := h.2 (show x + y ∈ Ici 0 from hp.le) (show (0 : ℝ) ∈ Ici 0 by simp) ha hb hs
    simpa [smul_eq_mul, h0, div_mul_cancel₀ _ hxy] using hh
  have hy' : f y ≤ (y / (x + y)) * f (x + y) := by
    have hh := h.2 (show x + y ∈ Ici 0 from hp.le) (show (0 : ℝ) ∈ Ici 0 by simp) hb ha hs'
    simpa [smul_eq_mul, h0, div_mul_cancel₀ _ hxy] using hh
  calc
    f x + f y ≤ (x / (x + y)) * f (x + y) + (y / (x + y)) * f (x + y) :=
      add_le_add hx' hy'
    _ = f (x + y) := by rw [← add_mul, hs, one_mul]

theorem allocate_on_finset {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    (h0 : f 0 = 0) : (∑ i ∈ s, f (w i)) ≤ f (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' := hw a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw i (Finset.mem_insert_of_mem hi)
    exact (add_le_add (le_refl (f (w a))) (ih hs)).trans
      (allocate hf h0 ha' (Finset.sum_nonneg hs))

theorem delete_charge {w t W U : ℝ} (h₁ : w + U ≤ W) (h₂ : t < w) :
    U < W-t := by linarith


theorem angular_dual_finset {ι : Type*} (s : Finset ι)
    (moment angle cap : ι → ℝ) (t cycle : ℝ)
    (hlocal : ∀ i ∈ s, moment i - t * angle i ≤ cap i)
    (htotal : (∑ i ∈ s, angle i) = cycle) :
    (∑ i ∈ s, moment i) ≤ t * cycle + ∑ i ∈ s, cap i := by
  calc
    (∑ i ∈ s, moment i) ≤ ∑ i ∈ s, (cap i + t * angle i) :=
      Finset.sum_le_sum fun i hi => (sub_le_iff_le_add).mp (hlocal i hi)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htotal, add_comm]

#print axioms angular_dual_finset
#print axioms rank_charge
#print axioms allocate
#print axioms allocate_on_finset
#print axioms delete_charge
end HullRank
