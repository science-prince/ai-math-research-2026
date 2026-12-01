import FormalConjectures.GreensOpenProblems.«65»

/-
Finite, elementary bounds related to Green's shifted-prime difference problem.
Independent proof by science-prince, 2026. Apache-2.0.
-/
namespace Green65.PrimeMinusOneFinite

open Finset

def Avoids (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → ¬ IsPrimeMinusOne ((y : ℤ) - x)

theorem not_gap {A : Finset ℕ} (h : Avoids A) {x y p : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hp : 0 < p) (hprime : (p + 1).Prime) :
    y ≠ x + p := by
  intro heq
  apply h x hx y hy (by omega)
  exact ⟨p + 1, hprime, by omega⟩

theorem separated {A : Finset ℕ} (h : Avoids A) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    x + 3 ≤ y ∨ y + 3 ≤ x := by
  have h1 := not_gap h hx hy (p := 1) (by omega) (by norm_num)
  have h2 := not_gap h hx hy (p := 2) (by omega) (by norm_num)
  have h3 := not_gap h hy hx (p := 1) (by omega) (by norm_num)
  have h4 := not_gap h hy hx (p := 2) (by omega) (by norm_num)
  omega

theorem local_seven (A : Finset ℕ) (b : ℕ)
    (hsub : A ⊆ Ico b (b + 7)) (h : Avoids A) : A.card ≤ 2 := by
  by_contra hcard
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < A.card)
  have bx := mem_Ico.mp (hsub hx)
  have by' := mem_Ico.mp (hsub hy)
  have bz := mem_Ico.mp (hsub hz)
  have sxy := separated h hx hy hxy
  have sxz := separated h hx hz hxz
  have syz := separated h hy hz hyz
  have nxy := not_gap h hx hy (p := 6) (by omega) (by norm_num)
  have nyx := not_gap h hy hx (p := 6) (by omega) (by norm_num)
  have nxz := not_gap h hx hz (p := 6) (by omega) (by norm_num)
  have nzx := not_gap h hz hx (p := 6) (by omega) (by norm_num)
  have nyz := not_gap h hy hz (p := 6) (by omega) (by norm_num)
  have nzy := not_gap h hz hy (p := 6) (by omega) (by norm_num)
  omega

theorem interval_card_bound (N : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ range N) (h : Avoids A) :
    A.card ≤ 2 * ((N + 6) / 7) := by
  have hmaps : ∀ x ∈ A, x / 7 ∈ range ((N + 6) / 7) := by
    intro x hx
    have hlt := mem_range.mp (hsub hx)
    simp only [mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ q ∈ range ((N + 6) / 7), 2 := by
      apply Finset.sum_le_sum
      intro q hq
      apply local_seven _ (7 * q)
      · intro x hx
        obtain ⟨hx, heq⟩ := mem_filter.mp hx
        simp only [mem_Ico]
        omega
      · intro x hx y hy hxy
        exact h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
    _ = _ := by simp [Nat.mul_comm]

theorem seven_block_bound (N : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ range N) (h : Avoids A) : 7 * A.card ≤ 2 * N + 12 := by
  have hc := interval_card_bound N A hsub h
  omega

theorem local_seven_sharp :
    ∃ A : Finset ℕ, A ⊆ range 7 ∧ Avoids A ∧ A.card = 2 := by
  refine ⟨{0, 3}, by decide, ?_, by decide⟩
  intro x hx y hy hxy
  rintro ⟨p, hp, heq⟩
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · omega
  · have hp4 : p = 4 := by omega
    subst p
    norm_num at hp
  · omega
  · omega

theorem integer_interval_bound (N : ℕ) (A : Finset ℤ)
    (hsub : A ⊆ Icc 1 (N : ℤ))
    (h : ∀ x ∈ A, ∀ y ∈ A, x < y → ¬ IsPrimeMinusOne (y - x)) :
    7 * A.card ≤ 2 * N + 12 := by
  let f : ℤ → ℕ := fun x => (x - 1).toNat
  have hinj : Set.InjOn f (↑A : Set ℤ) := by
    intro x hx y hy heq
    have bx := mem_Icc.mp (hsub hx)
    have by' := mem_Icc.mp (hsub hy)
    dsimp [f] at heq
    omega
  have hcard : (A.image f).card = A.card := card_image_of_injOn hinj
  have hB : A.image f ⊆ range N := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have bz := mem_Icc.mp (hsub hz)
    simp only [mem_range]
    dsimp [f]
    omega
  have hav : Avoids (A.image f) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have bu := mem_Icc.mp (hsub hu)
    have bv := mem_Icc.mp (hsub hv)
    dsimp [f] at hxy ⊢
    have huv : u < v := by omega
    have heq : (((v - 1).toNat : ℤ) - (u - 1).toNat) = v - u := by omega
    rw [heq]
    exact h u hu v hv huv
  have hb := seven_block_bound N (A.image f) hB hav
  rwa [hcard] at hb

end Green65.PrimeMinusOneFinite

example : (type_of% @_root_.Green65.green_65.variants.prime_minus_one) =
    _root_.Green65.LargeDifferencePattern _root_.Green65.IsPrimeMinusOne := rfl

example : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N →
    (∀ x ∈ A, ∀ y ∈ A, x < y →
      ¬ _root_.Green65.IsPrimeMinusOne ((y : ℤ) - x)) →
    7 * A.card ≤ 2 * N + 12 :=
  @_root_.Green65.PrimeMinusOneFinite.seven_block_bound

example : ∀ (N : ℕ) (A : Finset ℤ), A ⊆ Finset.Icc 1 (N : ℤ) →
    (∀ x ∈ A, ∀ y ∈ A, x < y →
      ¬ _root_.Green65.IsPrimeMinusOne (y - x)) →
    7 * A.card ≤ 2 * N + 12 :=
  @_root_.Green65.PrimeMinusOneFinite.integer_interval_bound

#print axioms Green65.PrimeMinusOneFinite.not_gap
#print axioms Green65.PrimeMinusOneFinite.separated
#print axioms Green65.PrimeMinusOneFinite.local_seven
#print axioms Green65.PrimeMinusOneFinite.interval_card_bound
#print axioms Green65.PrimeMinusOneFinite.seven_block_bound
#print axioms Green65.PrimeMinusOneFinite.local_seven_sharp
#print axioms Green65.PrimeMinusOneFinite.integer_interval_bound
