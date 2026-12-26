import OMAReductions.R_oeis_a007063_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Reduction oeis-a007063.R1.H1.R1.H2.R1 of step oeis-a007063.R1.H1.R1.H2
-- Credit: @albertpotter2300

namespace OMA.R_oeis_a007063_R1_H1_R1_H2_R1

private lemma five_pow_two_ge (t : ℕ) : 2 * t + 3 ≤ 5 * 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    omega

private lemma thresh_strictMono : StrictMono (fun t : ℕ => 5 * 2 ^ t - t - 3) := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  have hge := five_pow_two_ge t
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  omega

private lemma thresh_unbounded (i : ℕ) : ∃ k : ℕ, i ≤ 5 * 2 ^ k - k - 3 := by
  refine ⟨i, ?_⟩
  have hpow : i < 2 ^ i := Nat.lt_two_pow_self
  omega

private lemma exists_interval {i : ℕ} (hi : 2 ≤ i) :
    (∃ k : ℕ, i = 5 * 2 ^ k - k - 3) ∨
    (∃ k : ℕ, 1 ≤ k ∧ 5 * 2 ^ (k - 1) - (k - 1) - 3 < i ∧ i < 5 * 2 ^ k - k - 3) := by
  classical
  let k := Nat.find (thresh_unbounded i)
  have hk_le : i ≤ 5 * 2 ^ k - k - 3 := Nat.find_spec (thresh_unbounded i)
  by_cases heq : i = 5 * 2 ^ k - k - 3
  · exact Or.inl ⟨k, heq⟩
  · have hlt : i < 5 * 2 ^ k - k - 3 := by omega
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hlt
      norm_num at hlt
      omega
    have hprev_not : ¬ (i ≤ 5 * 2 ^ (k - 1) - (k - 1) - 3) :=
      Nat.find_min (thresh_unbounded i) (by omega)
    exact Or.inr ⟨k, hk_pos, by omega, hlt⟩

private lemma f_pure_descent {i : ℕ} {f : ℕ → ℕ}
    (hf0 : f 0 = 2 * i - 2)
    (hfstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    ∀ t : ℕ, (∀ s < t, 5 * 2 ^ s - s - 3 < i) → f t = 2 * i - (5 * 2 ^ t - 2 * t - 3) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa using hf0
  | succ t ih =>
    intro hgt
    have ht : f t = 2 * i - (5 * 2 ^ t - 2 * t - 3) :=
      ih fun s hs => hgt s (Nat.lt_succ_of_lt hs)
    have hgt_t : 5 * 2 ^ t - t - 3 < i := hgt t (Nat.lt_succ_self t)
    have hge := five_pow_two_ge t
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have hft_gt : i + t < f t := by omega
    have hft_ne0 : f t ≠ 0 := by omega
    have hft_ne : f t ≠ i + t := by omega
    have hft_nlt : ¬ f t < i + t := by omega
    rw [hfstep t, if_neg (by tauto), if_neg hft_nlt]
    omega

private lemma f_first_bounce {i k : ℕ} {f : ℕ → ℕ}
    (hk : 1 ≤ k)
    (hlo : 5 * 2 ^ (k - 1) - (k - 1) - 3 < i)
    (hhi : i < 5 * 2 ^ k - k - 3)
    (hf0 : f 0 = 2 * i - 2)
    (hfstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    f (k + 1) = 2 * (5 * 2 ^ k - k - 3 - i) := by
  have hgt : ∀ s < k, 5 * 2 ^ s - s - 3 < i := by
    intro s hs
    have hsle : s ≤ k - 1 := by omega
    have hmono : 5 * 2 ^ s - s - 3 ≤ 5 * 2 ^ (k - 1) - (k - 1) - 3 :=
      thresh_strictMono.monotone hsle
    omega
  have hfk := f_pure_descent hf0 hfstep k hgt
  have hge_k := five_pow_two_ge k
  have hge_k1 := five_pow_two_ge (k - 1)
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hfk_pos : 0 < f k := by omega
  have hfk_lt : f k < i + k := by omega
  rw [hfstep k, if_neg (by omega), if_pos hfk_lt]
  omega

private lemma family1_hit {i k : ℕ} {f : ℕ → ℕ}
    (heq : i = 5 * 2 ^ k - k - 3)
    (hf0 : f 0 = 2 * i - 2)
    (hfstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    ∃ t, f t = i + t := by
  have hgt : ∀ s < k, 5 * 2 ^ s - s - 3 < i := by
    intro s hs
    rw [heq]
    exact thresh_strictMono hs
  have hfk := f_pure_descent hf0 hfstep k hgt
  have hge := five_pow_two_ge k
  exact ⟨k, by omega⟩

private lemma family2_hit {i m : ℕ} {f : ℕ → ℕ}
    (hm : 1 ≤ m)
    (hlo : 5 * 2 ^ (2 * m - 1) - (2 * m - 1) - 3 < i)
    (hhi : i < 5 * 2 ^ (2 * m) - 2 * m - 3)
    (hrel : 3 * (5 * 2 ^ (2 * m) - 2 * m - 3 - i) = 5 * 4 ^ m - 2)
    (hf0 : f 0 = 2 * i - 2)
    (hfstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    ∃ t, f t = i + t := by
  have hbounce := f_first_bounce (by omega : 1 ≤ 2 * m) hlo hhi hf0 hfstep
  have hpow4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have hge := five_pow_two_ge (2 * m)
  refine ⟨2 * m + 1, ?_⟩
  rw [hbounce]
  omega

private lemma family3_hit {i m : ℕ} {f : ℕ → ℕ}
    (hlo : 5 * 2 ^ (3 * m + 2 - 1) - (3 * m + 2 - 1) - 3 < i)
    (hhi : i < 5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3)
    (hrel : 7 * (5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3 - i) = 15 * 2 ^ (3 * m + 2) - 4)
    (hf0 : f 0 = 2 * i - 2)
    (hfstep : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) :
    ∃ t, f t = i + t := by
  set k := 3 * m + 2
  have hbounce := f_first_bounce (by omega : 1 ≤ k) hlo hhi hf0 hfstep
  have hge := five_pow_two_ge k
  have hpow_ge : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfk1_gt : i + (k + 1) < f (k + 1) := by omega
  refine ⟨k + 2, ?_⟩
  rw [hfstep (k + 1), if_neg (by omega), if_neg (by omega)]
  omega

/-- Even-`i` trajectories outside the three unconditionally solved infinite closed-form hit families,
already advanced past the monotone descent phase to the first bounce `f (k + 1) = 2 * (5 * 2^k - k - 3 - i)`. -/
def H1 : Prop :=
  ∀ i k : ℕ, 1 ≤ k → 5 * 2 ^ (k - 1) - (k - 1) - 3 < i → i < 5 * 2 ^ k - k - 3 →
    i % 2 = 0 →
    (∀ m : ℕ, 1 ≤ m → 3 * (5 * 2 ^ (2 * m) - 2 * m - 3 - i) ≠ 5 * 4 ^ m - 2) →
    (∀ m : ℕ, 7 * (5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3 - i) ≠ 15 * 2 ^ (3 * m + 2) - 4) →
    ∀ f : ℕ → ℕ, f 0 = 2 * i - 2 →
      f (k + 1) = 2 * (5 * 2 ^ k - k - 3 - i) →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = i + t then 0
        else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
      ∃ t, f t = i + t

/-- Odd-`i` trajectories outside the three unconditionally solved infinite closed-form hit families,
already advanced past the monotone descent phase to the first bounce `f (k + 1) = 2 * (5 * 2^k - k - 3 - i)`. -/
def H2 : Prop :=
  ∀ i k : ℕ, 1 ≤ k → 5 * 2 ^ (k - 1) - (k - 1) - 3 < i → i < 5 * 2 ^ k - k - 3 →
    i % 2 = 1 →
    (∀ m : ℕ, 1 ≤ m → 3 * (5 * 2 ^ (2 * m) - 2 * m - 3 - i) ≠ 5 * 4 ^ m - 2) →
    (∀ m : ℕ, 7 * (5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3 - i) ≠ 15 * 2 ^ (3 * m + 2) - 4) →
    ∀ f : ℕ → ℕ, f 0 = 2 * i - 2 →
      f (k + 1) = 2 * (5 * 2 ^ k - k - 3 - i) →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = i + t then 0
        else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
      ∃ t, f t = i + t

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1.H2 := by
  intro h1 h2 i hi f hf0 hfstep
  rcases exists_interval hi with ⟨k, heq⟩ | ⟨k, hk, hlo, hhi⟩
  · exact family1_hit heq hf0 hfstep
  · have hbounce := f_first_bounce hk hlo hhi hf0 hfstep
    by_cases hfam2 : ∃ m : ℕ, 1 ≤ m ∧ 3 * (5 * 2 ^ (2 * m) - 2 * m - 3 - i) = 5 * 4 ^ m - 2
    · rcases hfam2 with ⟨m, hm, hrel⟩
      have hkm : 2 * m = k := by
        have hpow4 : 4 ^ m = 2 ^ (2 * m) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
        have hge2m := five_pow_two_ge (2 * m)
        have hpow_2m : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ']
        have hge2m1 := five_pow_two_ge (2 * m - 1)
        have hlo2m : 5 * 2 ^ (2 * m - 1) - (2 * m - 1) - 3 < i := by omega
        have hhi2m : i < 5 * 2 ^ (2 * m) - 2 * m - 3 := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 5 * 2 ^ (2 * m) - 2 * m - 3 ≤ 5 * 2 ^ (k - 1) - (k - 1) - 3 :=
            thresh_strictMono.monotone (by omega)
          omega
        · have : 5 * 2 ^ k - k - 3 ≤ 5 * 2 ^ (2 * m - 1) - (2 * m - 1) - 3 :=
            thresh_strictMono.monotone (by omega)
          omega
      subst hkm
      exact family2_hit hm hlo hhi hrel hf0 hfstep
    · by_cases hfam3 : ∃ m : ℕ, 7 * (5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3 - i) = 15 * 2 ^ (3 * m + 2) - 4
      · rcases hfam3 with ⟨m, hrel⟩
        have hkm : 3 * m + 2 = k := by
          have hge3m := five_pow_two_ge (3 * m + 2)
          have hpow_3m : 2 ^ (3 * m + 2) = 2 * 2 ^ (3 * m + 2 - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 3 * m + 2), pow_succ']
          have hge3m1 := five_pow_two_ge (3 * m + 2 - 1)
          have hpow_ge : 4 ≤ 2 ^ (3 * m + 2) := by
            have : 2 ^ 2 ≤ 2 ^ (3 * m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hlo3m : 5 * 2 ^ (3 * m + 2 - 1) - (3 * m + 2 - 1) - 3 < i := by omega
          have hhi3m : i < 5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3 := by omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : 5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3 ≤ 5 * 2 ^ (k - 1) - (k - 1) - 3 :=
              thresh_strictMono.monotone (by omega)
            omega
          · have : 5 * 2 ^ k - k - 3 ≤ 5 * 2 ^ (3 * m + 2 - 1) - (3 * m + 2 - 1) - 3 :=
              thresh_strictMono.monotone (by omega)
            omega
        subst hkm
        exact family3_hit hlo hhi hrel hf0 hfstep
      · have hnot2 : ∀ m : ℕ, 1 ≤ m → 3 * (5 * 2 ^ (2 * m) - 2 * m - 3 - i) ≠ 5 * 4 ^ m - 2 := by
          intro m hm h
          exact hfam2 ⟨m, hm, h⟩
        have hnot3 : ∀ m : ℕ, 7 * (5 * 2 ^ (3 * m + 2) - (3 * m + 2) - 3 - i) ≠ 15 * 2 ^ (3 * m + 2) - 4 := by
          intro m h
          exact hfam3 ⟨m, h⟩
        rcases Nat.mod_two_eq_zero_or_one i with heven | hodd
        · exact h1 i k hk hlo hhi heven hnot2 hnot3 f hf0 hbounce hfstep
        · exact h2 i k hk hlo hhi hodd hnot2 hnot3 f hf0 hbounce hfstep

end OMA.R_oeis_a007063_R1_H1_R1_H2_R1
