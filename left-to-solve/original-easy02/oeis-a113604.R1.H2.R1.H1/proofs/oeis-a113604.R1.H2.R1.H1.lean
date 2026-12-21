import OMAReductions.R_oeis_a113604_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas

open OMA.S_oeis_a113604

private lemma f_mod_nine (k : ℕ) : f k % 9 = (2 * k) % 9 := by
  unfold f
  have h : (Nat.digits 10 k).sum % 9 = k % 9 :=
    (Nat.modEq_digits_sum 9 10 (by decide) k).symm
  rw [Nat.add_mod, h, ← Nat.add_mod, two_mul]

private lemma dvd_three_f_iff (k : ℕ) : 3 ∣ f k ↔ 3 ∣ k := by
  have h9 : f k % 9 = (2 * k) % 9 := f_mod_nine k
  omega

private lemma mem_eq_zero_of_sum_eq_zero :
    ∀ {l : List ℕ}, l.sum = 0 → ∀ {x : ℕ}, x ∈ l → x = 0
  | [], _, _, hx => nomatch hx
  | a :: t, h, x, hx => by
    simp only [List.sum_cons] at h
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · exact mem_eq_zero_of_sum_eq_zero (by omega) ht

private lemma digits_sum_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (Nat.digits 10 k).sum := by
  have hne : k ≠ 0 := by omega
  have hnnil : Nat.digits 10 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hlast_ne : (Nat.digits 10 k).getLast hnnil ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 hne
  have hmem : (Nat.digits 10 k).getLast hnnil ∈ Nat.digits 10 k :=
    List.getLast_mem hnnil
  by_contra h
  have hzero : (Nat.digits 10 k).sum = 0 := Nat.eq_zero_of_not_pos h
  exact hlast_ne (mem_eq_zero_of_sum_eq_zero hzero hmem)

private lemma f_gt (k : ℕ) (hk : 1 ≤ k) : k < f k := by
  unfold f
  have hpos : 0 < (Nat.digits 10 k).sum := digits_sum_pos k hk
  omega

theorem OMA.solution : OMA.R_oeis_a113604_R1_H2_R1.H1 := by
  intro n hpos hndvd k
  induction k with
  | zero =>
    exact ⟨hndvd, by simp⟩
  | succ k ih =>
    rcases ih with ⟨ih_ndvd, ih_le⟩
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · rw [dvd_three_f_iff]
      exact ih_ndvd
    · have hge1 : 1 ≤ f^[k] n := by omega
      have hlt : f^[k] n < f (f^[k] n) := f_gt (f^[k] n) hge1
      omega
