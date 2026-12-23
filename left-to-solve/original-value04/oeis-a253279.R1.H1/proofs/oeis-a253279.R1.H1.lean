import OMAReductions.R_oeis_a253279_R1

open OMA.S_oeis_a253279

private def corner (m : ℕ) : ℤ × ℤ :=
  let r : ℤ := (m / 4 : ℕ)
  match m % 4 with
  | 0 => (-r, r)
  | 1 => (r + 1, r)
  | 2 => (r + 1, -r - 1)
  | _ => (-r - 1, -r - 1)

private lemma steps_succ (m : ℕ) :
    steps (m + 1) = steps m ++ List.replicate ((m + 2) / 2) (dir (m + 1)) := by
  simp [steps, List.range_succ, List.flatMap_append]

private lemma replicate_sum (c : ℕ) (v : ℤ × ℤ) :
    (List.replicate c v).sum = ((c : ℤ) * v.1, (c : ℤ) * v.2) := by
  induction c with
  | zero => simp; rfl
  | succ c ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.cast_succ]
    ext <;> simp <;> ring

private lemma steps_sum (m : ℕ) : (steps m).sum = corner m := by
  induction m with
  | zero => simp [steps, corner]; rfl
  | succ m ih =>
    rw [steps_succ, List.sum_append, ih, replicate_sum]
    unfold corner dir
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (m + 1) % 4 = 1 := by omega
      have h2 : (m + 1) / 4 = m / 4 := by omega
      have h3 : (m + 2) / 2 = 2 * (m / 4) + 1 := by omega
      simp only [h, h1, h2, h3, Prod.mk_add_mk]
      ext <;> push_cast <;> omega
    · have h1 : (m + 1) % 4 = 2 := by omega
      have h2 : (m + 1) / 4 = m / 4 := by omega
      have h3 : (m + 2) / 2 = 2 * (m / 4) + 1 := by omega
      simp only [h, h1, h2, h3, Prod.mk_add_mk]
      ext <;> push_cast <;> omega
    · have h1 : (m + 1) % 4 = 3 := by omega
      have h2 : (m + 1) / 4 = m / 4 := by omega
      have h3 : (m + 2) / 2 = 2 * (m / 4) + 2 := by omega
      simp only [h, h1, h2, h3, Prod.mk_add_mk]
      ext <;> push_cast <;> omega
    · have h1 : (m + 1) % 4 = 0 := by omega
      have h2 : (m + 1) / 4 = m / 4 + 1 := by omega
      have h3 : (m + 2) / 2 = 2 * (m / 4) + 2 := by omega
      simp only [h, h1, h2, h3, Prod.mk_add_mk]
      ext <;> push_cast <;> omega

private lemma steps_length_ge (M : ℕ) : M ≤ (steps M).length := by
  induction M with
  | zero => simp [steps]
  | succ m ih =>
    rw [steps_succ, List.length_append, List.length_replicate]
    omega

private lemma steps_prefix (M N : ℕ) (hMN : M ≤ N) :
    ∃ rest, steps N = steps M ++ rest := by
  induction hMN with
  | refl => exact ⟨[], by simp⟩
  | @step m _ ih =>
    obtain ⟨rest, hrest⟩ := ih
    refine ⟨rest ++ List.replicate ((m + 2) / 2) (dir (m + 1)), ?_⟩
    rw [steps_succ, hrest, List.append_assoc]

private lemma take_steps_mono {M N t : ℕ} (hMN : M ≤ N) (ht : t ≤ (steps M).length) :
    (steps N).take t = (steps M).take t := by
  obtain ⟨rest, hrest⟩ := steps_prefix M N hMN
  rw [hrest, List.take_append_of_le_length ht]

private lemma exists_seg {t : ℕ} (ht : (steps 5).length ≤ t) :
    ∃ m : ℕ, 5 ≤ m ∧ (steps m).length ≤ t ∧ t ≤ (steps (m + 1)).length := by
  have hle : ∀ k : ℕ, (steps 5).length ≤ t →
      (t < (steps (k + 6)).length → ∃ m, 5 ≤ m ∧ (steps m).length ≤ t ∧ t ≤ (steps (m + 1)).length) := by
    intro k
    induction k with
    | zero =>
      intro h5 h6
      exact ⟨5, le_rfl, h5, le_of_lt h6⟩
    | succ k ih =>
      intro h5 h7
      by_cases h6 : t < (steps (k + 6)).length
      · exact ih h5 h6
      · exact ⟨k + 6, by omega, by omega, le_of_lt h7⟩
  have hbound : t < (steps (t + 6)).length := by
    have := steps_length_ge (t + 6)
    omega
  exact hle t ht hbound

private lemma take_steps_far {m t : ℕ} (hm : 5 ≤ m)
    (ht : (steps m).length ≤ t) (ht' : t ≤ (steps (m + 1)).length) :
    2 ≤ |(((steps (m + 1)).take t).sum).1| ∨ 2 ≤ |(((steps (m + 1)).take t).sum).2| := by
  rw [steps_succ] at ht' ⊢
  rw [List.length_append, List.length_replicate] at ht'
  let r := t - (steps m).length
  have ht_eq : t = (steps m).length + r := by omega
  have hsum : ((steps m ++ List.replicate ((m + 2) / 2) (dir (m + 1))).take t).sum =
      corner m + ((r : ℤ) * (dir (m + 1)).1, (r : ℤ) * (dir (m + 1)).2) := by
    rw [ht_eq, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_replicate,
      Nat.min_eq_left (by omega : r ≤ (m + 2) / 2),
      List.sum_append, steps_sum, replicate_sum]
  rw [hsum]
  unfold corner dir
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · right
    have h1 : (m + 1) % 4 = 1 := by omega
    have hq : 2 ≤ m / 4 := by omega
    simp only [h, h1, Prod.mk_add_mk, mul_zero, add_zero]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hq
  · left
    have h1 : (m + 1) % 4 = 2 := by omega
    have hq : 1 ≤ m / 4 := by omega
    simp only [h, h1, Prod.mk_add_mk, mul_zero, add_zero]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (by omega : 2 ≤ m / 4 + 1)
  · right
    have h1 : (m + 1) % 4 = 3 := by omega
    have hq : 1 ≤ m / 4 := by omega
    simp only [h, h1, Prod.mk_add_mk, mul_zero, add_zero]
    rw [abs_of_nonpos (by omega)]
    omega
  · left
    have h1 : (m + 1) % 4 = 0 := by omega
    have hq : 1 ≤ m / 4 := by omega
    simp only [h, h1, Prod.mk_add_mk, mul_zero, add_zero]
    rw [abs_of_nonpos (by omega)]
    omega

private lemma not_adj_origin_of_ge_ten {n : ℕ} (hn : 10 ≤ n) : ¬ Adj (pos 1) (pos n) := by
  have hlen5 : (steps 5).length = 9 := by decide
  have ht5 : (steps 5).length ≤ n - 1 := by omega
  obtain ⟨m, hm5, hmlo, hmhi⟩ := exists_seg ht5
  have hmn : m + 1 ≤ n := by
    have := steps_length_ge m
    omega
  have htake : (steps n).take (n - 1) = (steps (m + 1)).take (n - 1) :=
    take_steps_mono hmn hmhi
  have hfar := take_steps_far hm5 hmlo hmhi
  have hpos1 : pos 1 = (0, 0) := by decide
  intro hadj
  unfold Adj pos at hadj
  rw [htake] at hadj
  change |0 - (((steps (m + 1)).take (n - 1)).sum).1| +
      |0 - (((steps (m + 1)).take (n - 1)).sum).2| = 1 at hadj
  rw [zero_sub, zero_sub, abs_neg, abs_neg] at hadj
  have h1 := abs_nonneg (((steps (m + 1)).take (n - 1)).sum).1
  have h2 := abs_nonneg (((steps (m + 1)).take (n - 1)).sum).2
  rcases hfar with h | h <;> omega

private lemma adj_origin_imp {q : ℕ} (hq : 1 ≤ q) (hadj : Adj (pos 1) (pos q)) :
    q = 2 ∨ q = 4 ∨ q = 6 ∨ q = 8 := by
  by_cases h10 : 10 ≤ q
  · exact absurd hadj (not_adj_origin_of_ge_ten h10)
  · interval_cases q <;> (try simp) <;> (exfalso; unfold Adj at hadj; revert hadj; decide)

private lemma preset_cases (q : ℕ) :
    preset q = 0 ∨ preset q = 3 ∨ preset q = 4 ∨ preset q = 5 := by
  unfold preset
  split_ifs <;> simp

private lemma val_eq_zero_of_gt {L : List ℕ} {q : ℕ} (hq : max L.length 8 < q) :
    val L q = 0 := by
  unfold val preset
  split_ifs <;> omega

private lemma le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) :
    x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma mem_of_getD {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma next_ge_two {L : List ℕ}
    (hlen : 2 ≤ L.length)
    (h0 : L.getD 0 0 = 1)
    (hge2 : ∀ j, 1 ≤ j → j < L.length → 2 ≤ L.getD j 0) :
    2 ≤ next L := by
  unfold next
  by_cases hp : preset (L.length + 1) ≠ 0
  · rw [if_pos hp]
    rcases preset_cases (L.length + 1) with h | h | h | h <;> omega
  · rw [if_neg hp]
    push Not at hp
    let n := L.length + 1
    let S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ L ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
      ∀ q : ℕ, 1 ≤ q → q ≠ n → Adj (pos q) (pos n) →
        val L q ≠ 0 → 1 < Nat.gcd m (val L q)}
    let P : ℕ := (Finset.Icc 2 (max L.length 8)).prod (fun q => if val L q ≠ 0 then val L q else 1)
    let M : ℕ := max (L.foldr max 0) 5 + 1
    have hP_pos : 0 < P := Finset.prod_pos fun q _ => by split_ifs <;> omega
    have hM_ge6 : 6 ≤ M := by omega
    have hMP_ge : M ≤ M * P := Nat.le_mul_of_pos_right M hP_pos
    have hMP_mem : M * P ∈ S := by
      refine ⟨by omega, ?_, by omega, by omega, by omega, ?_⟩
      · intro hmem
        have := le_foldr_max hmem
        omega
      · intro q hq1 hqn hadj hval_ne
        have hq_ne1 : q ≠ 1 := by
          intro hqeq
          subst hqeq
          have hn_cases := adj_origin_imp (by omega : 1 ≤ n) hadj
          rcases hn_cases with h | h | h | h
          · omega
          · have hl : L.length = 3 := by omega
            simp [preset, hl] at hp
          · have hl : L.length = 5 := by omega
            simp [preset, hl] at hp
          · have hl : L.length = 7 := by omega
            simp [preset, hl] at hp
        have hq_ge2 : 2 ≤ q := by omega
        have hq_le : q ≤ max L.length 8 := by
          by_contra hgt
          exact hval_ne (val_eq_zero_of_gt (by omega))
        have hq_in : q ∈ Finset.Icc 2 (max L.length 8) := Finset.mem_Icc.mpr ⟨hq_ge2, hq_le⟩
        have hdvd_P : val L q ∣ P := by
          have := Finset.dvd_prod_of_mem (fun r => if val L r ≠ 0 then val L r else 1) hq_in
          rw [if_pos hval_ne] at this
          exact this
        have hdvd_MP : val L q ∣ M * P := dvd_mul_of_dvd_right hdvd_P M
        have hgcd : Nat.gcd (M * P) (val L q) = val L q := Nat.gcd_eq_right hdvd_MP
        rw [hgcd]
        unfold val at hval_ne ⊢
        rw [if_neg (by omega : q ≠ 0)] at hval_ne ⊢
        by_cases hql : q ≤ L.length
        · rw [if_pos hql]
          exact hge2 (q - 1) (by omega) (by omega)
        · rw [if_neg hql] at hval_ne ⊢
          rcases preset_cases q with h | h | h | h <;> omega
    have hne : S.Nonempty := ⟨M * P, hMP_mem⟩
    have hmem : sInf S ∈ S := Nat.sInf_mem hne
    have hpos : 0 < sInf S := hmem.1
    have hnotmem : sInf S ∉ L := hmem.2.1
    have h1_mem : 1 ∈ L := by
      rw [← h0]
      exact mem_of_getD (by omega)
    have hne1 : sInf S ≠ 1 := fun h => hnotmem (h ▸ h1_mem)
    change 2 ≤ sInf S
    omega

private lemma build_inv (k : ℕ) :
    (build k).length = k + 2 ∧
    (build k).getD 0 0 = 1 ∧
    ∀ j, 1 ≤ j → j < (build k).length → 2 ≤ (build k).getD j 0 := by
  induction k with
  | zero =>
    refine ⟨by simp [build], by simp [build], ?_⟩
    intro j hj1 hj2
    simp only [build, List.length_cons, List.length_nil] at hj2
    have : j = 1 := by omega
    subst this
    simp [build]
  | succ k ih =>
    obtain ⟨hlen, h0, hge2⟩ := ih
    have hnext : 2 ≤ next (build k) := next_ge_two (by omega) h0 hge2
    refine ⟨?_, ?_, ?_⟩
    · simp [build, hlen]
    · simp only [build]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_left (by omega),
        ← List.getD_eq_getElem _ _ (by omega)]
      exact h0
    · intro j hj1 hj2
      simp only [build, List.length_append, List.length_singleton] at hj2
      simp only [build]
      by_cases hj : j < (build k).length
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj,
          ← List.getD_eq_getElem _ _ hj]
        exact hge2 j hj1 hj
      · have heq : j = (build k).length := by omega
        subst heq
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
        simpa using hnext

theorem OMA.solution : OMA.R_oeis_a253279_R1.H1 := by
  intro n hn
  have hn1_le : 1 ≤ n := hn
  obtain ⟨hlen, h0, hge2⟩ := build_inv n
  change 1 ≤ (build n)[n - 1]?.getD 0
  rw [← List.getD_eq_getElem?_getD]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.sub_self, h0, le_refl]
  · have := hge2 (n - 1) (by omega) (by omega)
    omega
