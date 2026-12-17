import OMAReductions.R_oeis_a401145_R1_H2_R1

/-!
# Proof of oeis-a401145.R1.H2.R1.H1

Explicit two-part prime witnesses `a` (`1 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))`)
for every even `n` with `4 ≤ n ≤ 200`.
-/

namespace OMA.P_oeis_a401145_R1_H2_R1_H1

private theorem check_m (m : ℕ) (hm1 : 2 ≤ m) (hm2 : m ≤ 100) :
    ∃ a : ℕ, 1 ≤ a ∧ 2 * a < m + m ∧ Nat.Prime ((m + m) + a * ((m + m) - a)) := by
  match m with
  | 2 => exact ⟨1, by norm_num⟩
  | 3 => exact ⟨1, by norm_num⟩
  | 4 => exact ⟨3, by norm_num⟩
  | 5 => exact ⟨1, by norm_num⟩
  | 6 => exact ⟨1, by norm_num⟩
  | 7 => exact ⟨3, by norm_num⟩
  | 8 => exact ⟨1, by norm_num⟩
  | 9 => exact ⟨5, by norm_num⟩
  | 10 => exact ⟨3, by norm_num⟩
  | 11 => exact ⟨1, by norm_num⟩
  | 12 => exact ⟨1, by norm_num⟩
  | 13 => exact ⟨5, by norm_num⟩
  | 14 => exact ⟨3, by norm_num⟩
  | 15 => exact ⟨1, by norm_num⟩
  | 16 => exact ⟨5, by norm_num⟩
  | 17 => exact ⟨1, by norm_num⟩
  | 18 => exact ⟨1, by norm_num⟩
  | 19 => exact ⟨15, by norm_num⟩
  | 20 => exact ⟨1, by norm_num⟩
  | 21 => exact ⟨1, by norm_num⟩
  | 22 => exact ⟨3, by norm_num⟩
  | 23 => exact ⟨5, by norm_num⟩
  | 24 => exact ⟨5, by norm_num⟩
  | 25 => exact ⟨3, by norm_num⟩
  | 26 => exact ⟨1, by norm_num⟩
  | 27 => exact ⟨1, by norm_num⟩
  | 28 => exact ⟨5, by norm_num⟩
  | 29 => exact ⟨3, by norm_num⟩
  | 30 => exact ⟨7, by norm_num⟩
  | 31 => exact ⟨3, by norm_num⟩
  | 32 => exact ⟨1, by norm_num⟩
  | 33 => exact ⟨1, by norm_num⟩
  | 34 => exact ⟨3, by norm_num⟩
  | 35 => exact ⟨1, by norm_num⟩
  | 36 => exact ⟨11, by norm_num⟩
  | 37 => exact ⟨5, by norm_num⟩
  | 38 => exact ⟨1, by norm_num⟩
  | 39 => exact ⟨5, by norm_num⟩
  | 40 => exact ⟨3, by norm_num⟩
  | 41 => exact ⟨1, by norm_num⟩
  | 42 => exact ⟨1, by norm_num⟩
  | 43 => exact ⟨5, by norm_num⟩
  | 44 => exact ⟨5, by norm_num⟩
  | 45 => exact ⟨1, by norm_num⟩
  | 46 => exact ⟨3, by norm_num⟩
  | 47 => exact ⟨3, by norm_num⟩
  | 48 => exact ⟨1, by norm_num⟩
  | 49 => exact ⟨3, by norm_num⟩
  | 50 => exact ⟨1, by norm_num⟩
  | 51 => exact ⟨5, by norm_num⟩
  | 52 => exact ⟨5, by norm_num⟩
  | 53 => exact ⟨1, by norm_num⟩
  | 54 => exact ⟨23, by norm_num⟩
  | 55 => exact ⟨3, by norm_num⟩
  | 56 => exact ⟨1, by norm_num⟩
  | 57 => exact ⟨1, by norm_num⟩
  | 58 => exact ⟨21, by norm_num⟩
  | 59 => exact ⟨3, by norm_num⟩
  | 60 => exact ⟨1, by norm_num⟩
  | 61 => exact ⟨3, by norm_num⟩
  | 62 => exact ⟨3, by norm_num⟩
  | 63 => exact ⟨1, by norm_num⟩
  | 64 => exact ⟨3, by norm_num⟩
  | 65 => exact ⟨7, by norm_num⟩
  | 66 => exact ⟨1, by norm_num⟩
  | 67 => exact ⟨9, by norm_num⟩
  | 68 => exact ⟨1, by norm_num⟩
  | 69 => exact ⟨19, by norm_num⟩
  | 70 => exact ⟨9, by norm_num⟩
  | 71 => exact ⟨1, by norm_num⟩
  | 72 => exact ⟨5, by norm_num⟩
  | 73 => exact ⟨15, by norm_num⟩
  | 74 => exact ⟨5, by norm_num⟩
  | 75 => exact ⟨7, by norm_num⟩
  | 76 => exact ⟨3, by norm_num⟩
  | 77 => exact ⟨1, by norm_num⟩
  | 78 => exact ⟨1, by norm_num⟩
  | 79 => exact ⟨9, by norm_num⟩
  | 80 => exact ⟨3, by norm_num⟩
  | 81 => exact ⟨5, by norm_num⟩
  | 82 => exact ⟨3, by norm_num⟩
  | 83 => exact ⟨1, by norm_num⟩
  | 84 => exact ⟨5, by norm_num⟩
  | 85 => exact ⟨9, by norm_num⟩
  | 86 => exact ⟨7, by norm_num⟩
  | 87 => exact ⟨1, by norm_num⟩
  | 88 => exact ⟨5, by norm_num⟩
  | 89 => exact ⟨9, by norm_num⟩
  | 90 => exact ⟨1, by norm_num⟩
  | 91 => exact ⟨3, by norm_num⟩
  | 92 => exact ⟨1, by norm_num⟩
  | 93 => exact ⟨5, by norm_num⟩
  | 94 => exact ⟨3, by norm_num⟩
  | 95 => exact ⟨1, by norm_num⟩
  | 96 => exact ⟨1, by norm_num⟩
  | 97 => exact ⟨11, by norm_num⟩
  | 98 => exact ⟨5, by norm_num⟩
  | 99 => exact ⟨5, by norm_num⟩
  | 100 => exact ⟨23, by norm_num⟩
  | 0 | 1 => omega
  | _ + 101 => omega

lemma solution_aux : OMA.R_oeis_a401145_R1_H2_R1.H1 := by
  intro n h4 h200 heven
  obtain ⟨m, rfl⟩ := heven
  exact check_m m (by omega) (by omega)

end OMA.P_oeis_a401145_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a401145_R1_H2_R1.H1 :=
  OMA.P_oeis_a401145_R1_H2_R1_H1.solution_aux
