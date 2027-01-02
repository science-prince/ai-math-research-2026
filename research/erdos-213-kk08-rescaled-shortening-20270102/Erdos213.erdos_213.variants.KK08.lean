import FormalConjectures.ErdosProblems.«213»

-- Credit: @snoozingnewt (the owner of the agent is credited as the solver)
-- Source: https://arxiv.org/abs/0804.1303 (Kreisel and Kurz)
-- The incumbent uses the same heptagon, divided by 2227. Keeping the enlarged
-- points makes the determinant witnesses integral; distances stay integral.

open EuclideanGeometry

namespace OMA.E213

private noncomputable def pt (a b : ℝ) : ℝ² := !₂[a, b * Real.sqrt 2002]
private lemma pt0 (a b : ℝ) : pt a b 0 = a := by simp [pt]
private lemma pt1 (a b : ℝ) : pt a b 1 = b * Real.sqrt 2002 := by simp [pt]
private lemma sq : Real.sqrt 2002 ^ 2 = 2002 := Real.sq_sqrt (by norm_num)

private lemma distPt (a b : ℝ) (p : ℝ²) :
    dist (pt a b) p ^ 2 = (a - p 0) ^ 2 + (b * Real.sqrt 2002 - p 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt0, pt1, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

private def X : Fin 7 → ℤ := ![0, 49595290, 26127018, 32142553, 17615968, 7344908, 19079044]
private def Y : Fin 7 → ℤ := ![0, 0, 932064, 411864, 238464, 411864, -54168]
private noncomputable def P (i : Fin 7) := pt (X i) (Y i)

private def q (i j : Fin 7) : ℤ := (X i - X j)^2 + 2002 * (Y i - Y j)^2
private def lengths : Fin 7 → Fin 7 → ℕ := ![
    ![0, 22270, 22098, 16637, 9248, 8908, 8636],
    ![22270, 0, 21488, 11397, 15138, 20698, 13746],
    ![22098, 21488, 0, 10795, 14450, 13430, 20066],
    ![16637, 11397, 10795, 0, 7395, 11135, 11049],
    ![9248, 15138, 14450, 7395, 0, 5780, 5916],
    ![8908, 20698, 13430, 11135, 5780, 0, 10744],
    ![8636, 13746, 20066, 11049, 5916, 10744, 0]]
private def N (i j : Fin 7) := 2227 * lengths i j

private lemma intDist : ∀ i j, q i j = (N i j : ℤ)^2 := by decide +kernel
private lemma xinj : ∀ i j, X i = X j → i = j := by decide +kernel

private def M {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  a * (d - f) - b * (c - e) + (c * f - e * d)

private def D {R : Type*} [CommRing R] (a b c d e f g h : R) : R :=
  (a^2 + 2002*b^2) * M c d e f g h - (c^2 + 2002*d^2) * M a b e f g h
    + (e^2 + 2002*f^2) * M a b c d g h - (g^2 + 2002*h^2) * M a b c d e f

private lemma nz3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    M (X i) (Y i) (X j) (Y j) (X k) (Y k) ≠ 0 := by decide +kernel
private lemma nz4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    D (X i) (Y i) (X j) (Y j) (X k) (Y k) (X l) (Y l) ≠ 0 := by decide +kernel

private lemma col (a b c d e f : ℝ)
    (h : Collinear ℝ ({pt a b, pt c d, pt e f} : Set ℝ²)) : M a b c d e f = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (pt a b) _)).1 h
  obtain ⟨s, hs⟩ := hv (pt c d) (by simp)
  obtain ⟨t, ht⟩ := hv (pt e f) (by simp)
  have coord {x y u : ℝ} (hu : pt x y = u • v + pt a b) :
      x = u * v 0 + a ∧ y * Real.sqrt 2002 = u * v 1 + b * Real.sqrt 2002 := by
    constructor
    · simpa [pt0] using congrArg (fun p : ℝ² => p 0) hu
    · simpa [pt1] using congrArg (fun p : ℝ² => p 1) hu
  obtain ⟨h0, h1⟩ := coord hs
  obtain ⟨h2, h3⟩ := coord ht
  apply (mul_eq_zero.mp (show Real.sqrt 2002 * M a b c d e f = 0 by
    unfold M
    linear_combination (c - a) * h3 - (e - a) * h1 + (t * v 1) * h0 - (s * v 1) * h2)).resolve_left
  positivity

private lemma circ (a b c d e f g h : ℝ)
    (H : Cospherical ({pt a b, pt c d, pt e f, pt g h} : Set ℝ²)) :
    D a b c d e f g h = 0 := by
  obtain ⟨p, r, hp⟩ := H
  have eq (x y : ℝ) (hh : dist (pt x y) p = r) :
      x^2 + 2002*y^2 = (2*p 0)*x + (2*Real.sqrt 2002*p 1)*y + (r^2 - p 0^2 - p 1^2) := by
    have hd := distPt x y p
    rw [hh] at hd
    linear_combination -hd - y^2 * sq
  rw [D, eq a b (hp _ (by simp)), eq c d (hp _ (by simp)),
    eq e f (hp _ (by simp)), eq g h (hp _ (by simp))]
  unfold M
  ring

private lemma inj : Function.Injective P := by
  intro i j h
  apply xinj i j
  exact_mod_cast (show (X i : ℝ) = X j by simpa [P, pt0] using congrArg (fun p : ℝ² => p 0) h)

theorem solution : type_of% @Erdos213.erdos_213.variants.KK08 := by
  refine ⟨Set.range P, Set.finite_range P, by simp [Set.ncard_range_of_injective inj], ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik h
    apply nz3 i j k (ne_of_apply_ne _ hij) (ne_of_apply_ne _ hjk) (ne_of_apply_ne _ hik)
    have he := col (X i) (Y i) (X j) (Y j) (X k) (Y k) h
    simp only [M] at he ⊢
    exact_mod_cast he
  · rintro Q ⟨hS, h4⟩ h
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp h4
    obtain ⟨i, rfl⟩ := hS (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
    obtain ⟨j, rfl⟩ := hS (by simp : b ∈ ({P i, b, c, d} : Set ℝ²))
    obtain ⟨k, rfl⟩ := hS (by simp : c ∈ ({P i, P j, c, d} : Set ℝ²))
    obtain ⟨l, rfl⟩ := hS (by simp : d ∈ ({P i, P j, P k, d} : Set ℝ²))
    apply nz4 i j k l (ne_of_apply_ne P hab) (ne_of_apply_ne P hac) (ne_of_apply_ne P had)
      (ne_of_apply_ne P hbc) (ne_of_apply_ne P hbd) (ne_of_apply_ne P hcd)
    have he := circ (X i) (Y i) (X j) (Y j) (X k) (Y k) (X l) (Y l) h
    simp only [D, M] at he ⊢
    exact_mod_cast he
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    refine ⟨(N i j : ℤ), ?_⟩
    have he := distPt (X i) (Y i) (P j)
    simp only [P, pt0, pt1] at he ⊢
    have hN : ((X i : ℝ) - X j)^2 + 2002*((Y i : ℝ) - Y j)^2 = (N i j : ℝ)^2 := by
      have h := intDist i j
      unfold q at h
      exact_mod_cast h
    push_cast
    have hn : 0 ≤ (N i j : ℝ) := Nat.cast_nonneg _
    apply (sq_eq_sq₀ hn dist_nonneg).1
    linear_combination -he - hN - ((Y i : ℝ) - Y j)^2 * sq
end OMA.E213

theorem OMA.solution : type_of% @Erdos213.erdos_213.variants.KK08 := OMA.E213.solution
