/-
Copyright 2026 WZMStudio.
Licensed under the Apache License, Version 2.0.

Independent formalization of the weighted five-cycle blow-up cost formula.
This does not prove the general Erdős 23 conjecture.
-/
import FormalConjectures.ErdosProblems.«23»

/-! Exact two-color split cost for arbitrary nonnegative five-cycle part sizes. -/

namespace Erdos23.WeightedC5

/-- Monochromatic edge cost when part sizes are `a,b,c,d,e` and one color
occupies `u,v,w,x,y` vertices (or real mass) in those parts. -/
def cost (a b c d e u v w x y : ℝ) : ℝ :=
  u*v + (a-u)*(b-v) + v*w + (b-v)*(c-w) +
  w*x + (c-w)*(d-x) + x*y + (d-x)*(e-y) +
  y*u + (e-y)*(a-u)

/-- The least weight of a cycle edge. -/
def leastWeight (a b c d e : ℝ) : ℝ :=
  min (a*b) (min (b*c) (min (c*d) (min (d*e) (e*a))))

private lemma interval_lower (f : ℝ → ℝ) (a u m : ℝ)
    (hu : 0 ≤ u) (hua : u ≤ a)
    (hlin : a * f u = (a-u) * f 0 + u * f a)
    (h0 : m ≤ f 0) (h1 : m ≤ f a) : m ≤ f u := by
  by_cases ha : a = 0
  · have : u = 0 := by linarith
    simpa [this] using h0
  · have ha' : 0 < a := lt_of_le_of_ne (hu.trans hua) (Ne.symm ha)
    have h := mul_nonneg (sub_nonneg.mpr hua) (sub_nonneg.mpr h0)
    have h' := mul_nonneg hu (sub_nonneg.mpr h1)
    nlinarith

/-- Lower-bound certificate with any lower bound on the five edge weights.
The five applications of interval interpolation reduce to 32 endpoint cuts. -/
theorem cost_lower (a b c d e u v w x y m : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hua : u ≤ a) (hv : 0 ≤ v) (hvb : v ≤ b)
    (hw : 0 ≤ w) (hwc : w ≤ c) (hx : 0 ≤ x) (hxd : x ≤ d)
    (hy : 0 ≤ y) (hye : y ≤ e)
    (hab : m ≤ a*b) (hbc : m ≤ b*c) (hcd : m ≤ c*d)
    (hde : m ≤ d*e) (hea : m ≤ e*a) : m ≤ cost a b c d e u v w x y := by
  apply interval_lower (fun z => cost a b c d e z v w x y) a u m hu hua
    (by unfold cost; ring)
  all_goals
    apply interval_lower (fun z => cost a b c d e _ z w x y) b v m hv hvb
      (by unfold cost; ring)
  all_goals
    apply interval_lower (fun z => cost a b c d e _ _ z x y) c w m hw hwc
      (by unfold cost; ring)
  all_goals
    apply interval_lower (fun z => cost a b c d e _ _ _ z y) d x m hx hxd
      (by unfold cost; ring)
  all_goals
    apply interval_lower (fun z => cost a b c d e _ _ _ _ z) e y m hy hye
      (by unfold cost; ring)
  all_goals
    simp only [cost, sub_self, sub_zero, zero_mul, mul_zero, zero_add, add_zero]
    linarith only [hab, hbc, hcd, hde, hea, mul_nonneg ha hb, mul_nonneg hb hc, mul_nonneg hc hd,
      mul_nonneg hd he, mul_nonneg he ha]

/-- The exact lower bound for every fractional or integral two-color split. -/
theorem leastWeight_le_cost (a b c d e u v w x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hua : u ≤ a) (hv : 0 ≤ v) (hvb : v ≤ b)
    (hw : 0 ≤ w) (hwc : w ≤ c) (hx : 0 ≤ x) (hxd : x ≤ d)
    (hy : 0 ≤ y) (hye : y ≤ e) :
    leastWeight a b c d e ≤ cost a b c d e u v w x y := by
  apply cost_lower a b c d e u v w x y _ ha hb hc hd he hu hua hv hvb hw hwc hx hxd hy hye
  all_goals simp only [leastWeight]; order

/-- A minimizing cut always colors every part uniformly. No positive-size
assumption is necessary, so the theorem also includes missing parts. -/
theorem endpoint_attainment (a b c d e : ℝ) :
    ∃ u v w x y : ℝ,
      (u = 0 ∨ u = a) ∧ (v = 0 ∨ v = b) ∧ (w = 0 ∨ w = c) ∧
      (x = 0 ∨ x = d) ∧ (y = 0 ∨ y = e) ∧
      cost a b c d e u v w x y = leastWeight a b c d e := by
  have hm : leastWeight a b c d e = a*b ∨ leastWeight a b c d e = b*c ∨
      leastWeight a b c d e = c*d ∨ leastWeight a b c d e = d*e ∨
      leastWeight a b c d e = e*a := by
    unfold leastWeight
    rcases min_choice (a*b) (min (b*c) (min (c*d) (min (d*e) (e*a)))) with h | h
    · exact Or.inl h
    · rw [h]
      rcases min_choice (b*c) (min (c*d) (min (d*e) (e*a))) with h | h
      · exact Or.inr (Or.inl h)
      · rw [h]
        rcases min_choice (c*d) (min (d*e) (e*a)) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rw [h]
          rcases min_choice (d*e) (e*a) with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rcases hm with h | h | h | h | h
  · refine ⟨0, 0, c, 0, e, ?_⟩
    simp [cost, ← h]
  · refine ⟨a, 0, 0, d, 0, ?_⟩
    simp [cost, ← h]
  · refine ⟨0, b, 0, 0, e, ?_⟩
    simp [cost, ← h]
  · refine ⟨a, 0, c, 0, 0, ?_⟩
    simp [cost, ← h]
  · refine ⟨0, b, 0, d, 0, ?_⟩
    simp [cost, ← h]

/-- The minimum monochromatic cost on the full box is attained and equals
the least adjacent-part product. This is the single research target. -/
theorem minimum_monochromatic_cost (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∀ u v w x y : ℝ,
      0 ≤ u → u ≤ a → 0 ≤ v → v ≤ b → 0 ≤ w → w ≤ c →
      0 ≤ x → x ≤ d → 0 ≤ y → y ≤ e →
      leastWeight a b c d e ≤ cost a b c d e u v w x y) ∧
    (∃ u v w x y : ℝ,
      0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ 0 ≤ w ∧ w ≤ c ∧
      0 ≤ x ∧ x ≤ d ∧ 0 ≤ y ∧ y ≤ e ∧
      cost a b c d e u v w x y = leastWeight a b c d e) := by
  constructor
  · intro u v w x y
    exact leastWeight_le_cost a b c d e u v w x y ha hb hc hd he
  · obtain ⟨u, v, w, x, y, hu, hv, hw, hx, hy, hcost⟩ := endpoint_attainment a b c d e
    refine ⟨u, v, w, x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcost⟩
    all_goals aesop

/-- For natural part sizes the minimum is achieved by natural split sizes,
so the real relaxation has no gap. -/
theorem natural_attainment (a b c d e : ℕ) :
    ∃ u v w x y : ℕ, u ≤ a ∧ v ≤ b ∧ w ≤ c ∧ x ≤ d ∧ y ≤ e ∧
      cost a b c d e u v w x y = leastWeight a b c d e := by
  obtain ⟨u, v, w, x, y, hu, hv, hw, hx, hy, hcost⟩ :=
    endpoint_attainment (a : ℝ) b c d e
  have lift (a : ℕ) (u : ℝ) (h : u = 0 ∨ u = a) :
      ∃ k : ℕ, k ≤ a ∧ (k : ℝ) = u := by
    rcases h with rfl | rfl
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · exact ⟨a, le_rfl, rfl⟩
  obtain ⟨u', hu', rfl⟩ := lift a u hu
  obtain ⟨v', hv', rfl⟩ := lift b v hv
  obtain ⟨w', hw', rfl⟩ := lift c w hw
  obtain ⟨x', hx', rfl⟩ := lift d x hx
  obtain ⟨y', hy', rfl⟩ := lift e y hy
  exact ⟨u', v', w', x', y', hu', hv', hw', hx', hy', hcost⟩

end Erdos23.WeightedC5
