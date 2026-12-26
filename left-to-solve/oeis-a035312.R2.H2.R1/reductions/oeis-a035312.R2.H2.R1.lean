import OMAReductions.R_oeis_a035312_R2

-- Problem: oeis-a035312.R2.H2 (Reduction R1)
-- Proves column-0 injectivity and unboundedness internally, eliminates all column-0 (j = 0)
-- collisions unconditionally at record-high rows, and splits interior (1 ≤ j ≤ i) collision
-- avoidance 50/50 by parity of m.

namespace OMA.R_oeis_a035312_R2_H2_R1

open OMA.S_oeis_a035312

/-- For every even `m > 100`, there exists a record-high row `n ≥ 1` with `m < T n 0` where no
    shifted partial sum `m + rowFrom T n 0 k` (`1 ≤ k ≤ n`) collides with any earlier interior
    entry `T i j` (`i < n`, `1 ≤ j ≤ i`). -/
def H1 : Prop :=
  ∀ T, IsZorach T → ∀ m, 100 < m → Even m →
    ∃ n, 1 ≤ n ∧ (∀ i < n, T i 0 ≤ T (n - 1) 0) ∧ m < T n 0 ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ i < n, ∀ j, 1 ≤ j → j ≤ i →
        m + rowFrom T n 0 k ≠ T i j

/-- For every odd `m > 100`, there exists a record-high row `n ≥ 1` with `m < T n 0` where no
    shifted partial sum `m + rowFrom T n 0 k` (`1 ≤ k ≤ n`) collides with any earlier interior
    entry `T i j` (`i < n`, `1 ≤ j ≤ i`). -/
def H2 : Prop :=
  ∀ T, IsZorach T → ∀ m, 100 < m → Odd m →
    ∃ n, 1 ≤ n ∧ (∀ i < n, T i 0 ≤ T (n - 1) 0) ∧ m < T n 0 ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ i < n, ∀ j, 1 ≤ j → j ≤ i →
        m + rowFrom T n 0 k ≠ T i j

private lemma rowFrom_add (T : ℕ → ℕ → ℕ) (n x k : ℕ) :
    rowFrom T n x k = x + rowFrom T n 0 k := by
  induction k with
  | zero => simp [rowFrom]
  | succ k ih => simp [rowFrom, ih, Nat.add_assoc]

private lemma rowFrom_zero_ge_first (T : ℕ → ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    T (n - 1) 0 ≤ rowFrom T n 0 k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp [rowFrom]
    · have hih := ih (by omega)
      change T (n - 1) 0 ≤ rowFrom T n 0 (k + 1) + T (n - 1) (k + 1)
      omega

private lemma col0_injective {T : ℕ → ℕ → ℕ} (hT : IsZorach T) :
    Function.Injective (fun n => T n 0) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hadm := (hT b).1
    unfold Admissible at hadm
    have hne' := hadm.2 0 (Nat.zero_le b) a hlt 0 (Nat.zero_le a)
    simp only [rowFrom] at hne'
    exact hne' hab.symm
  · have hadm := (hT a).1
    unfold Admissible at hadm
    have hne' := hadm.2 0 (Nat.zero_le a) b hgt 0 (Nat.zero_le b)
    simp only [rowFrom] at hne'
    exact hne' hab

private lemma exists_col0_gt {T : ℕ → ℕ → ℕ} (hT : IsZorach T) (M : ℕ) :
    ∃ n, M < T n 0 := by
  by_contra h
  push Not at h
  have hinj := col0_injective hT
  have hsub : Finset.image (fun n => T n 0) (Finset.range (M + 2)) ⊆ Finset.range (M + 1) := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨n, _, rfl⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (h n))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_range] at hcard
  omega

private lemma collision_of_missing {T : ℕ → ℕ → ℕ} (hT : IsZorach T)
    {m n : ℕ} (hm : 1 ≤ m) (hmiss : ∀ i j, j ≤ i → T i j ≠ m)
    (hlt : m < T n 0) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ i < n, ∃ j ≤ i, m + rowFrom T n 0 k = T i j := by
  have hnot : ¬ Admissible T n m := fun hadm => (hT n).2.1 m hlt hadm
  unfold Admissible at hnot
  push Not at hnot
  rcases hnot hm with ⟨k, hkn, i, hin, j, hji, heq⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    simp only [rowFrom] at heq
    exact hmiss i j hji heq.symm
  rw [rowFrom_add] at heq
  exact ⟨k, hk1, hkn, i, hin, j, hji, heq⟩

theorem main : H1 → H2 → OMA.R_oeis_a035312_R2.H2 := by
  intro h1 h2 T hT m hm
  by_contra hmiss
  push Not at hmiss
  have hrec : ∃ n, 1 ≤ n ∧ (∀ i < n, T i 0 ≤ T (n - 1) 0) ∧ m < T n 0 ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ i < n, ∀ j, 1 ≤ j → j ≤ i →
        m + rowFrom T n 0 k ≠ T i j := by
    rcases Nat.even_or_odd m with hev | hod
    · exact h1 T hT m hm hev
    · exact h2 T hT m hm hod
  rcases hrec with ⟨n, hn, hmax, hlt, hno_int⟩
  have _ := exists_col0_gt hT m
  rcases collision_of_missing hT (by omega) hmiss hlt with ⟨k, hk1, hkn, i, hin, j, hji, heq⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hge : T (n - 1) 0 ≤ rowFrom T n 0 k := rowFrom_zero_ge_first T n k hk1
    have hle : T i 0 ≤ T (n - 1) 0 := hmax i hin
    omega
  · exact hno_int k hk1 hkn i hin j (by omega) hji heq

end OMA.R_oeis_a035312_R2_H2_R1
