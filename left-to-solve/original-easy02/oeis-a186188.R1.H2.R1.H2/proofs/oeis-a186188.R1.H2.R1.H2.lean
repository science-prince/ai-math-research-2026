import OMAReductions.R_oeis_a186188_R1_H2_R1

section

open OMA.S_oeis_a186188 OMA.R_oeis_a186188_R1 OMA.R_oeis_a186188_R1_H2_R1

private lemma kol_two' : kol 2 = 2 := by decide

private lemma A156077_one : A156077 1 = 1 := by decide

private lemma A156077_mono {m n : ℕ} (h : m ≤ n) : A156077 m ≤ A156077 n :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

private lemma A156077_lt {n : ℕ} (hn : 2 ≤ n) : A156077 n < n := by
  have hss : (Finset.Icc 1 n).filter (fun k => kol k = 1) ⊂ Finset.Icc 1 n := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
    simp [kol_two']
  have hlt := Finset.card_lt_card hss
  simpa [A156077, Nat.card_Icc] using hlt

private lemma A156077_iter_one (k : ℕ) : A156077^[k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, A156077_one]

private lemma A156077_iter_pos (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ A156077^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hle := A156077_mono ih
    rwa [A156077_one] at hle

private lemma A156077_iter_eq_one_of_le {n j k : ℕ} (hjk : j ≤ k) (hj : A156077^[j] n = 1) :
    A156077^[k] n = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm, Function.iterate_add_apply, hj, A156077_iter_one]

private lemma exists_iter_one (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, 0 < k ∧ A156077^[k] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1
      exact ⟨1, by omega, by simp [A156077_one]⟩
    · have h2 : 2 ≤ n := by omega
      have hlt : A156077 n < n := A156077_lt h2
      have hpos : 1 ≤ A156077 n := by
        have hle := A156077_mono hn
        rwa [A156077_one] at hle
      obtain ⟨k, hkpos, hkeq⟩ := ih (A156077 n) hlt hpos
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, hkeq]

private lemma le_iff_iter_eq_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    A186188 n ≤ k ↔ A156077^[k] n = 1 := by
  have hne : ({j : ℕ | 0 < j ∧ A156077^[j] n = 1}).Nonempty := exists_iter_one n hn
  constructor
  · intro hle
    have hmem : A186188 n ∈ {j : ℕ | 0 < j ∧ A156077^[j] n = 1} := Nat.sInf_mem hne
    exact A156077_iter_eq_one_of_le hle hmem.2
  · intro heq
    exact Nat.sInf_le ⟨by omega, heq⟩

theorem OMA.solution : OMA.R_oeis_a186188_R1_H2_R1.H2 := by
  intro n k hn hk
  refine ⟨le_iff_iter_eq_one hn (by omega), ?_⟩
  have hpos : 1 ≤ A156077^[k - 1] n := A156077_iter_pos (k - 1) n hn
  have hiff := le_iff_iter_eq_one (n := n) (k := k - 1) hn (by omega)
  constructor
  · intro hle
    by_contra hlt
    have heq : A156077^[k - 1] n = 1 := by omega
    have hle' := hiff.mpr heq
    omega
  · intro hge
    by_contra hlt
    have hle' : A186188 n ≤ k - 1 := by omega
    have heq := hiff.mp hle'
    omega

end
