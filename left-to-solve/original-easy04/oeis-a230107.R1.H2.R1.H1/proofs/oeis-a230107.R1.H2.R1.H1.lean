import OMAReductions.R_oeis_a230107_R1_H2_R1

open OMA.S_oeis_a230107
open OMA.R_oeis_a230107_R1_H2_R1

private lemma dsum3_eq (x : ℕ) (hx : x < 1000) :
    (Nat.digits 10 x).sum = x % 10 + (x / 10) % 10 + (x / 100) % 10 := by
  by_cases h0 : x = 0
  · subst h0; decide
  · have h1 : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) :=
      Nat.digits_eq_cons_digits_div (by decide) h0
    rw [h1, List.sum_cons]
    by_cases h10 : x / 10 = 0
    · rw [h10]; simp [Nat.div_eq_of_lt (by omega : x < 100)]
    · have h2 : Nat.digits 10 (x / 10) = (x / 10) % 10 :: Nat.digits 10 ((x / 10) / 10) :=
        Nat.digits_eq_cons_digits_div (by decide) h10
      rw [h2, List.sum_cons, Nat.div_div_eq_div_mul]
      by_cases h100 : x / 100 = 0
      · rw [h100]; simp
      · have h3 : Nat.digits 10 (x / 100) = (x / 100) % 10 :: Nat.digits 10 ((x / 100) / 10) :=
          Nat.digits_eq_cons_digits_div (by decide) h100
        rw [h3, List.sum_cons]
        have h1000 : (x / 100) / 10 = 0 := by omega
        rw [h1000]; simp [Nat.add_assoc]

private def step3 (x : ℕ) : ℕ :=
  x + (x % 10 + (x / 10) % 10 + (x / 100) % 10)

private lemma step3_eq (x : ℕ) (hx : x < 1000) : step x = step3 x := by
  unfold step step3
  rw [dsum3_eq x hx]

private def findPred3 (n : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
    let y := n - (fuel + 1)
    if y < n ∧ step3 y = n then some y else findPred3 n fuel

private lemma findPred3_sound (n fuel y : ℕ) (hn : n < 1000)
    (h : findPred3 n fuel = some y) : y < n ∧ step y = n := by
  induction fuel with
  | zero => simp [findPred3] at h
  | succ fuel ih =>
    unfold findPred3 at h
    dsimp only at h
    split_ifs at h with hc
    · injection h with hy
      subst hy
      refine ⟨hc.1, ?_⟩
      rw [step3_eq _ (by omega)]
      exact hc.2
    · exact ih h

private def hasPredOrSelf (n : ℕ) : Bool :=
  if n = 0 ∨ n % 3 ≠ 0 ∨ n % 9 = 0 then true
  else if n = 3 ∨ n = 42 ∨ n = 75 ∨ n = 132 ∨ n = 165 ∨ n = 222 ∨ n = 255 then true
  else (findPred3 n 27).isSome

private def checkAll300 : ℕ → Bool
  | 0 => true
  | k + 1 => hasPredOrSelf (k + 1) && checkAll300 k

private lemma checkAll300_ok : checkAll300 300 = true := by decide

private lemma checkAll300_sound : ∀ m n : ℕ, checkAll300 m = true → n ≤ m → hasPredOrSelf n = true := by
  intro m
  induction m with
  | zero =>
    intro n _ hn
    have : n = 0 := by omega
    subst this; decide
  | succ m ih =>
    intro n hm hn
    simp only [checkAll300, Bool.and_eq_true] at hm
    by_cases hnm : n = m + 1
    · subst hnm; exact hm.1
    · exact ih n hm.2 (by omega)

private lemma step_iter_eq_step3_iter (k n : ℕ) (h : ∀ j < k, step3^[j] n < 1000) :
    step^[k] n = step3^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have h0 : n < 1000 := h 0 (Nat.zero_lt_succ k)
    rw [step3_eq n h0]
    exact ih (step3 n) (fun j hj => by
      have := h (j + 1) (Nat.add_lt_add_right hj 1)
      simpa only [Function.iterate_succ_apply] using this)

private def checkOrbitLt1000 : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => decide (n < 1000) && checkOrbitLt1000 k (step3 n)

private lemma checkOrbitLt1000_sound (k n : ℕ) (h : checkOrbitLt1000 k n = true) :
    ∀ j < k, step3^[j] n < 1000 := by
  induction k generalizing n with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [checkOrbitLt1000, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j =>
      simp only [Function.iterate_succ_apply]
      exact ih (step3 n) h.2 j (by omega)

private lemma step_iter_of_step3 (k n m : ℕ)
    (hb : checkOrbitLt1000 k n = true) (hv : step3^[k] n = m) :
    step^[k] n = m := by
  rw [step_iter_eq_step3_iter k n (checkOrbitLt1000_sound k n hb), hv]

private lemma step_iter_3_14 : step^[14] 3 = 111 := step_iter_of_step3 14 3 111 (by decide) (by decide)
private lemma step_iter_42_7 : step^[7] 42 = 111 := step_iter_of_step3 7 42 111 (by decide) (by decide)
private lemma step_iter_75_4 : step^[4] 75 = 111 := step_iter_of_step3 4 75 111 (by decide) (by decide)
private lemma step_iter_3_25 : step^[25] 3 = 204 := step_iter_of_step3 25 3 204 (by decide) (by decide)
private lemma step_iter_165_3 : step^[3] 165 = 204 := step_iter_of_step3 3 165 204 (by decide) (by decide)
private lemma step_iter_3_26 : step^[26] 3 = 210 := step_iter_of_step3 26 3 210 (by decide) (by decide)
private lemma step_iter_132_7 : step^[7] 132 = 210 := step_iter_of_step3 7 132 210 (by decide) (by decide)
private lemma step_iter_3_35 : step^[35] 3 = 303 := step_iter_of_step3 35 3 303 (by decide) (by decide)
private lemma step_iter_222_8 : step^[8] 222 = 303 := step_iter_of_step3 8 222 303 (by decide) (by decide)
private lemma step_iter_3_36 : step^[36] 3 = 309 := step_iter_of_step3 36 3 309 (by decide) (by decide)
private lemma step_iter_255_4 : step^[4] 255 = 309 := step_iter_of_step3 4 255 309 (by decide) (by decide)

theorem OMA.solution : OMA.R_oeis_a230107_R1_H2_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpos hle h3 h9
    have hchk := checkAll300_sound 300 n checkAll300_ok hle
    unfold hasPredOrSelf at hchk
    have hnot_skip : ¬(n = 0 ∨ n % 3 ≠ 0 ∨ n % 9 = 0) := by omega
    rw [if_neg hnot_skip] at hchk
    by_cases hself : n = 3 ∨ n = 42 ∨ n = 75 ∨ n = 132 ∨ n = 165 ∨ n = 222 ∨ n = 255
    · rcases hself with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 0, rfl⟩
      · exact ⟨7, 14, by rw [step_iter_42_7, step_iter_3_14]⟩
      · exact ⟨4, 14, by rw [step_iter_75_4, step_iter_3_14]⟩
      · exact ⟨7, 26, by rw [step_iter_132_7, step_iter_3_26]⟩
      · exact ⟨3, 25, by rw [step_iter_165_3, step_iter_3_25]⟩
      · exact ⟨8, 35, by rw [step_iter_222_8, step_iter_3_35]⟩
      · exact ⟨4, 36, by rw [step_iter_255_4, step_iter_3_36]⟩
    · rw [if_neg hself] at hchk
      cases hfp : findPred3 n 27 with
      | none => rw [hfp] at hchk; simp at hchk
      | some y =>
        have ⟨hylt, hystep⟩ := findPred3_sound n 27 y (by omega) hfp
        have ⟨hy3, hy9⟩ := pred_div_three_not_nine hystep h3 h9
        have hypos : 0 < y := by omega
        have hymerge := ih y hylt hypos (by omega) hy3 hy9
        exact merges_of_step hystep hymerge
