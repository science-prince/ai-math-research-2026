import Mathlib

set_option maxHeartbeats 1000000

/-!
Independent formalization of the classical Vieta descent for the three-variable
Markov--Hurwitz equation.  This is not the Markov uniqueness conjecture.
-/
namespace MarkovHurwitz

def Solution (k x y z : ℤ) : Prop :=
  0 < k ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2 + y^2 + z^2 = k*x*y*z

inductive Generated : ℤ → ℤ → ℤ → ℤ → Prop
  | unit : Generated 3 1 1 1
  | triple : Generated 1 3 3 3
  | swap {k x y z} : Generated k x y z → Generated k y x z
  | rotate {k x y z} : Generated k x y z → Generated k y z x
  | vieta {k x y z} : Generated k x y z → Generated k x y (k*x*y-z)

theorem Solution.swap {k x y z : ℤ} (h : Solution k x y z) : Solution k y x z := by
  rcases h with ⟨hk, hx, hy, hz, he⟩
  exact ⟨hk, hy, hx, hz, by nlinarith [he]⟩

theorem Solution.rotate {k x y z : ℤ} (h : Solution k x y z) : Solution k y z x := by
  rcases h with ⟨hk, hx, hy, hz, he⟩
  exact ⟨hk, hy, hz, hx, by nlinarith [he]⟩

theorem Solution.vieta {k x y z : ℤ} (h : Solution k x y z) :
    Solution k x y (k*x*y-z) := by
  rcases h with ⟨hk, hx, hy, hz, he⟩
  have hp : 0 < k*x*y-z := by
    by_contra hn
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_of_lt hz)
    nlinarith [sq_nonneg y]
  refine ⟨hk, hx, hy, hp, ?_⟩
  nlinarith [mul_nonneg (sq_nonneg (k*x*y)) (show 0 ≤ (1 : ℤ) by norm_num)]

theorem generated_sound {k x y z : ℤ} (h : Generated k x y z) : Solution k x y z := by
  induction h with
  | unit => norm_num [Solution]
  | triple => norm_num [Solution]
  | swap _ ih => exact ih.swap
  | rotate _ ih => exact ih.rotate
  | vieta _ ih => exact ih.vieta

/-- Outside the two constant seeds, the other root is at most the middle
coordinate and strictly smaller than the maximum. -/
theorem ordered_descent {k x y z : ℤ} (h : Solution k x y z)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    0 < k*x*y-z ∧
      ((k*x*y-z ≤ y ∧ k*x*y-z < z) ∨ (k = 3 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
        (k = 1 ∧ x = 3 ∧ y = 3 ∧ z = 3)) := by
  have hdpos := h.vieta.2.2.2.1
  rcases h with ⟨hk, hx, hy, hz, he⟩
  have hkx : 3 ≤ k*x := by
    by_contra hn
    have hm := mul_le_mul_of_nonneg_right (show k*x ≤ 2 by omega)
      (show 0 ≤ y*z by positivity)
    nlinarith [sq_nonneg (y-z)]
  have hf : x^2 + 2*y^2 - k*x*y^2 ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_right hkx (sq_nonneg y)
    nlinarith
  refine ⟨hdpos, ?_⟩
  by_cases hzc : y < z
  · left
    have hdy : k*x*y-z ≤ y := by
      by_contra hn
      have hd : y < k*x*y-z := lt_of_not_ge hn
      have hm := mul_pos (sub_pos.mpr hzc) (sub_pos.mpr hd)
      nlinarith [he]
    exact ⟨hdy, lt_of_le_of_lt hdy hzc⟩
  have hzy : z = y := by omega
  have hxye : x = y := by nlinarith
  have hkxe : k*x = 3 := by
    have hy2 : 0 < y^2 := sq_pos_of_pos hy
    nlinarith
  have hcases : (k = 3 ∧ x = 1) ∨ (k = 1 ∧ x = 3) := by
    have hk3 : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega⟩)

theorem ordered_generated {k x y z : ℤ} (h : Solution k x y z)
    (hxy : x ≤ y) (hyz : y ≤ z) : Generated k x y z := by
  generalize hn : (x+y+z).toNat = n
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    obtain ⟨hdpos, ⟨hdy, hdlt⟩ | hunit | htriple⟩ := ordered_descent h hxy hyz
    · let d := k*x*y-z
      have hd : Solution k x y d := h.vieta
      have hmeasure : (x+y+d).toNat < n := by
        rw [← hn]
        exact (Int.toNat_lt_toNat (by linarith [h.2.1, h.2.2.1, h.2.2.2.1])).2
          (by dsimp [d]; linarith)
      have hg : Generated k x y d := by
        by_cases hdx : d ≤ x
        · have ht : Generated k d x y := ih (x+y+d).toNat hmeasure hd.rotate.rotate
            hdx hxy (by congr 1 <;> ring)
          exact ht.rotate
        · have ht : Generated k x d y := ih (x+y+d).toNat hmeasure hd.swap.rotate
            (le_of_lt (lt_of_not_ge hdx)) hdy (by congr 1 <;> ring)
          have ht' := ht.swap.rotate
          exact ht'
      have hv := hg.vieta
      convert hv using 1 <;> dsimp [d] <;> ring
    · rcases hunit with ⟨rfl, rfl, rfl, rfl⟩
      exact Generated.unit
    · rcases htriple with ⟨rfl, rfl, rfl, rfl⟩
      exact Generated.triple

theorem solution_generated {k x y z : ℤ} (h : Solution k x y z) : Generated k x y z := by
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact ordered_generated h hxy hyz
    · by_cases hxz : x ≤ z
      · exact (ordered_generated h.swap.rotate hxz (by omega)).swap.rotate
      · exact (ordered_generated h.rotate.rotate (by omega) hxy).rotate
  · by_cases hxz : x ≤ z
    · exact (ordered_generated h.swap (by omega) hxz).swap
    · by_cases hyz : y ≤ z
      · exact (ordered_generated h.rotate hyz (by omega)).rotate.rotate
      · exact (ordered_generated h.rotate.swap (by omega) (by omega)).swap.rotate.rotate

/-- Complete generation of all positive integral solutions, for every coefficient. -/
theorem generation_iff {k x y z : ℤ} : Solution k x y z ↔ Generated k x y z :=
  ⟨solution_generated, generated_sound⟩

theorem coefficient_classification (k : ℤ) :
    (∃ x y z, Solution k x y z) ↔ k = 1 ∨ k = 3 := by
  constructor
  · rintro ⟨x, y, z, h⟩
    have hg := solution_generated h
    clear h
    induction hg with
    | unit => exact Or.inr rfl
    | triple => exact Or.inl rfl
    | swap _ ih => exact ih
    | rotate _ ih => exact ih
    | vieta _ ih => exact ih
  · rintro (rfl | rfl)
    · exact ⟨3, 3, 3, generated_sound Generated.triple⟩
    · exact ⟨1, 1, 1, generated_sound Generated.unit⟩

end MarkovHurwitz
