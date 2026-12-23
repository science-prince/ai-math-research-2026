import OMAReductions.R_oeis_a253279_R1
import Mathlib

namespace A253279H2Proof

open OMA.S_oeis_a253279

private lemma steps_succ (M : ℕ) :
    steps (M + 1) = steps M ++ List.replicate ((M + 2) / 2) (dir (M + 1)) := by
  simp [steps, List.range_succ, List.flatMap_append]

private lemma steps_length_ge (M : ℕ) : M ≤ (steps M).length := by
  induction M with
  | zero => simp [steps]
  | succ M ih =>
    rw [steps_succ, List.length_append, List.length_replicate]
    omega

private lemma steps_length_mono {M M' : ℕ} (h : M ≤ M') :
    (steps M).length ≤ (steps M').length := by
  induction h with
  | refl => rfl
  | @step m _ ih =>
    rw [steps_succ, List.length_append]
    exact le_trans ih (Nat.le_add_right _ _)

private lemma steps_take_eq_of_le {M M' r : ℕ} (hMM' : M ≤ M') (hr : r ≤ (steps M).length) :
    (steps M').take r = (steps M).take r := by
  induction hMM' with
  | refl => rfl
  | @step m hle ih =>
    rw [steps_succ, List.take_append_of_le_length (le_trans hr (steps_length_mono hle)), ih]

private def endpoint (M : ℕ) : ℤ × ℤ :=
  match M % 4 with
  | 0 => (-((M / 4 : ℕ) : ℤ), (M / 4 : ℕ))
  | 1 => ((M / 4 : ℕ) + 1, (M / 4 : ℕ))
  | 2 => ((M / 4 : ℕ) + 1, -((M / 4 : ℕ) : ℤ) - 1)
  | _ => (-((M / 4 : ℕ) : ℤ) - 1, -((M / 4 : ℕ) : ℤ) - 1)

private lemma steps_sum (M : ℕ) : (steps M).sum = endpoint M := by
  induction M with
  | zero => simp [steps, endpoint]; rfl
  | succ M ih =>
    rw [steps_succ, List.sum_append, ih, List.sum_replicate]
    have hq : M % 4 = 0 ∨ M % 4 = 1 ∨ M % 4 = 2 ∨ M % 4 = 3 := by omega
    rcases hq with h | h | h | h
    · have h1 : (M + 1) % 4 = 1 := by omega
      have h2 : (M + 1) / 4 = M / 4 := by omega
      have h3 : (M + 2) / 2 = 2 * (M / 4) + 1 := by omega
      simp [endpoint, dir, h, h1, h2, h3, Prod.ext_iff]
      omega
    · have h1 : (M + 1) % 4 = 2 := by omega
      have h2 : (M + 1) / 4 = M / 4 := by omega
      have h3 : (M + 2) / 2 = 2 * (M / 4) + 1 := by omega
      simp [endpoint, dir, h, h1, h2, h3, Prod.ext_iff]
      omega
    · have h1 : (M + 1) % 4 = 3 := by omega
      have h2 : (M + 1) / 4 = M / 4 := by omega
      have h3 : (M + 2) / 2 = 2 * (M / 4) + 2 := by omega
      simp [endpoint, dir, h, h1, h2, h3, Prod.ext_iff]
      omega
    · have h1 : (M + 1) % 4 = 0 := by omega
      have h2 : (M + 1) / 4 = M / 4 + 1 := by omega
      have h3 : (M + 2) / 2 = 2 * (M / 4) + 2 := by omega
      simp [endpoint, dir, h, h1, h2, h3, Prod.ext_iff]
      omega

private lemma exists_seg_aux (r : ℕ) :
    ∀ d M : ℕ, (steps M).length < r → r ≤ (steps (M + d)).length →
      ∃ m : ℕ, M ≤ m ∧ (steps m).length < r ∧ r ≤ (steps (m + 1)).length
  | 0, M, h1, h2 => by simp at h2; omega
  | d + 1, M, h1, h2 => by
    by_cases hmid : r ≤ (steps (M + 1)).length
    · exact ⟨M, le_rfl, h1, hmid⟩
    · have hlt : (steps (M + 1)).length < r := Nat.lt_of_not_ge hmid
      have h2' : r ≤ (steps (M + 1 + d)).length := by
        rwa [Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]
      rcases exists_seg_aux r d (M + 1) hlt h2' with ⟨m, hm1, hm2, hm3⟩
      exact ⟨m, by omega, hm2, hm3⟩

private lemma exists_seg {r M : ℕ} (hgt : (steps M).length < r) :
    ∃ m : ℕ, M ≤ m ∧ (steps m).length < r ∧ r ≤ (steps (m + 1)).length := by
  have hle : r ≤ (steps r).length := steps_length_ge r
  have hMR : M < r := by
    by_contra h
    have : (steps r).length ≤ (steps M).length := steps_length_mono (Nat.le_of_not_lt h)
    omega
  exact exists_seg_aux r (r - M) M hgt (by rwa [Nat.add_sub_of_le hMR.le])

private lemma not_adj_origin_of_preset_zero (n : ℕ) (hn : 3 ≤ n) (hp : preset n = 0) :
    ¬ Adj (pos 1) (pos n) := by
  have hpos1 : pos 1 = (0, 0) := by decide
  rw [hpos1, Adj]
  simp only [zero_sub, abs_neg]
  by_cases hlt : n < 9
  · have hcases : n = 3 ∨ n = 5 ∨ n = 7 := by
      unfold preset at hp
      split_ifs at hp
      omega
    rcases hcases with rfl | rfl | rfl <;> decide
  · have hr8 : 8 ≤ n - 1 := by omega
    have hlen4 : (steps 4).length = 6 := by decide
    have ⟨m, hm4, hmlt, hmle⟩ := exists_seg (M := 4) (r := n - 1) (by omega)
    have htake : (steps n).take (n - 1) = (steps (m + 1)).take (n - 1) := by
      by_cases hle : m + 1 ≤ n
      · exact steps_take_eq_of_le hle hmle
      · exact (steps_take_eq_of_le (Nat.le_of_not_ge hle) (by have := steps_length_ge n; omega)).symm
    have hposn : pos n = endpoint m + (n - 1 - (steps m).length) • dir (m + 1) := by
      unfold pos
      rw [htake, steps_succ, List.take_append, List.take_of_length_le hmlt.le,
        List.take_replicate, List.sum_append, steps_sum, List.sum_replicate]
      have hmin : min (n - 1 - (steps m).length) ((m + 2) / 2) = n - 1 - (steps m).length := by
        rw [steps_succ, List.length_append, List.length_replicate] at hmle
        omega
      rw [hmin]
    rw [hposn]
    have hj_pos : 1 ≤ n - 1 - (steps m).length := by omega
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · by_cases hm4eq : m = 4
      · subst hm4eq
        have hj2 : 2 ≤ n - 1 - (steps 4).length := by omega
        simp [endpoint, dir]
        omega
      · have hk2 : 2 ≤ m / 4 := by omega
        have h1 : (m + 1) % 4 = 1 := by omega
        simp [endpoint, dir, h, h1]
        have : |(m / 4 : ℤ)| = (m / 4 : ℤ) := abs_of_nonneg (by omega)
        have : 0 ≤ |-(m / 4 : ℤ) + ↑(n - 1 - (steps m).length)| := abs_nonneg _
        omega
    · have hk1 : 1 ≤ m / 4 := by omega
      have h1 : (m + 1) % 4 = 2 := by omega
      simp [endpoint, dir, h, h1]
      have : |(m / 4 : ℤ) + 1| = (m / 4 : ℤ) + 1 := abs_of_nonneg (by omega)
      have : 0 ≤ |(m / 4 : ℤ) + -↑(n - 1 - (steps m).length)| := abs_nonneg _
      omega
    · have hk1 : 1 ≤ m / 4 := by omega
      have h1 : (m + 1) % 4 = 3 := by omega
      simp [endpoint, dir, h, h1]
      have : |-(m / 4 : ℤ) - 1| = (m / 4 : ℤ) + 1 := by rw [abs_of_nonpos (by omega)]; omega
      have : 0 ≤ |(m / 4 : ℤ) + 1 + -↑(n - 1 - (steps m).length)| := abs_nonneg _
      omega
    · have hk1 : 1 ≤ m / 4 := by omega
      have h1 : (m + 1) % 4 = 0 := by omega
      simp [endpoint, dir, h, h1]
      have : |-(m / 4 : ℤ) - 1| = (m / 4 : ℤ) + 1 := by rw [abs_of_nonpos (by omega)]; omega
      have : 0 ≤ |-(m / 4 : ℤ) - 1 + ↑(n - 1 - (steps m).length)| := abs_nonneg _
      omega

private def Inv (k : ℕ) : Prop :=
  let L := build k
  L.length = k + 2 ∧
  L.Nodup ∧
  (∀ x ∈ L, 0 < x) ∧
  L.getD 0 0 = 1 ∧
  (∀ i < L.length,
    (L.getD i 0 = 3 → i = 3) ∧
    (L.getD i 0 = 4 → i = 5) ∧
    (L.getD i 0 = 5 → i = 7))

private lemma getD_eq_of_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) :
    ∃ i < L.length, L.getD i 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi]⟩

private lemma getD_mem {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 ∈ L := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

private lemma nodup_getD_inj {L : List ℕ} (hn : L.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : L.getD i 0 = L.getD j 0) :
    i = j := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff hn).mp h

private lemma inv_all : ∀ k : ℕ, Inv k := by
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · decide
    · intro x hx
      simp [build] at hx
      omega
    · intro i hi
      simp [build] at hi ⊢
      interval_cases i <;> decide
  | succ k ih =>
    rcases ih with ⟨hlen, hnodup, hpos, hzero, hpresets⟩
    set L := build k
    set n := L.length + 1
    set x := next L
    have hn3 : 3 ≤ n := by omega
    have hstep :
        0 < x ∧ x ∉ L ∧
        (x = 3 → L.length = 3) ∧
        (x = 4 → L.length = 5) ∧
        (x = 5 → L.length = 7) := by
      by_cases hpre : preset n ≠ 0
      · have hx : x = preset n := by simp [x, next, n, hpre]
        rw [hx]
        have hcases : (n = 4 ∧ preset n = 3) ∨ (n = 6 ∧ preset n = 4) ∨ (n = 8 ∧ preset n = 5) := by
          unfold preset at hpre ⊢
          split_ifs at hpre ⊢ with h4 h6 h8
          · exact Or.inl ⟨h4, rfl⟩
          · exact Or.inr (Or.inl ⟨h6, rfl⟩)
          · exact Or.inr (Or.inr ⟨h8, rfl⟩)
          · exact (hpre rfl).elim
        rcases hcases with ⟨h4, hp⟩ | ⟨h6, hp⟩ | ⟨h8, hp⟩
        · rw [hp]
          refine ⟨by omega, ?_, fun _ => by omega, by omega, by omega⟩
          intro hmem
          obtain ⟨i, hi, hget⟩ := getD_eq_of_mem hmem
          have hi3 := (hpresets i hi).1 hget
          omega
        · rw [hp]
          refine ⟨by omega, ?_, by omega, fun _ => by omega, by omega⟩
          intro hmem
          obtain ⟨i, hi, hget⟩ := getD_eq_of_mem hmem
          have hi5 := (hpresets i hi).2.1 hget
          omega
        · rw [hp]
          refine ⟨by omega, ?_, by omega, by omega, fun _ => by omega⟩
          intro hmem
          obtain ⟨i, hi, hget⟩ := getD_eq_of_mem hmem
          have hi7 := (hpresets i hi).2.2 hget
          omega
      · push Not at hpre
        let S : Set ℕ :=
          {m : ℕ | 0 < m ∧ m ∉ L ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
            ∀ q : ℕ, 1 ≤ q → q ≠ L.length + 1 → Adj (pos q) (pos (L.length + 1)) →
              val L q ≠ 0 → 1 < Nat.gcd m (val L q)}
        have hx : x = sInf S := by simp [x, next, n, hpre, S]
        have hM_mem : (L.prod * 60) * (L.sum + 6) ∈ S := by
          set M := (L.prod * 60) * (L.sum + 6)
          have hprod_pos : 0 < L.prod := List.prod_pos hpos
          have hM_ge : L.sum + 6 ≤ M := by
            have h1 : 1 ≤ L.prod * 60 := by omega
            calc L.sum + 6 = 1 * (L.sum + 6) := by omega
              _ ≤ (L.prod * 60) * (L.sum + 6) := Nat.mul_le_mul_right _ h1
          have hM_not_mem : M ∉ L := by
            intro hmem
            have hle : M ≤ L.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) M hmem
            omega
          refine ⟨by omega, hM_not_mem, by omega, by omega, by omega, ?_⟩
          intro q hq1 _ hq_adj hval_ne
          have hval_ne1 : val L q ≠ 1 := by
            unfold val
            by_cases hq0 : q = 0
            · omega
            · by_cases hq_le : q ≤ L.length
              · simp only [hq0, hq_le, ↓reduceIte]
                intro h1
                have hqsub : q - 1 < L.length := by omega
                have h0lt : 0 < L.length := by omega
                have heq0 : q - 1 = 0 :=
                  nodup_getD_inj hnodup hqsub h0lt (by rw [h1, hzero])
                have hqeq1 : q = 1 := by omega
                rw [hqeq1] at hq_adj
                exact not_adj_origin_of_preset_zero n hn3 hpre hq_adj
              · simp only [hq0, hq_le, ↓reduceIte]
                unfold preset
                split_ifs <;> omega
          have hval_ge2 : 2 ≤ val L q := by omega
          have hdvd : val L q ∣ M := by
            unfold val at hval_ne ⊢
            by_cases hq0 : q = 0
            · omega
            · by_cases hq_le : q ≤ L.length
              · simp only [hq0, hq_le, ↓reduceIte] at hval_ne ⊢
                have hmem : L.getD (q - 1) 0 ∈ L := getD_mem (by omega)
                have hd1 : L.getD (q - 1) 0 ∣ L.prod := List.dvd_prod hmem
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd1 60) (L.sum + 6)
              · simp only [hq0, hq_le, ↓reduceIte] at hval_ne ⊢
                unfold preset at hval_ne ⊢
                have hd60 : (if q = 4 then 3 else if q = 6 then 4 else if q = 8 then 5 else 0) ∣ 60 := by
                  split_ifs at hval_ne ⊢
                  · decide
                  · decide
                  · decide
                  · exact (hval_ne rfl).elim
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd60 L.prod) (L.sum + 6)
          have hgcd : Nat.gcd M (val L q) = val L q := Nat.gcd_eq_right hdvd
          omega
        have hx_mem : x ∈ S := by
          rw [hx]
          exact Nat.sInf_mem ⟨_, hM_mem⟩
        rcases hx_mem with ⟨hx_pos, hx_not_mem, hx3, hx4, hx5, _⟩
        exact ⟨hx_pos, hx_not_mem, fun h => (hx3 h).elim, fun h => (hx4 h).elim,
          fun h => (hx5 h).elim⟩
    rcases hstep with ⟨hx_pos, hx_not_mem, hx3, hx4, hx5⟩
    change Inv (k + 1)
    unfold Inv
    have hb : build (k + 1) = L ++ [x] := rfl
    rw [hb]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen]
    · exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton x, by
        intro y hy z hz
        simp only [List.mem_singleton] at hz
        subst hz
        intro hyx
        subst hyx
        exact hx_not_mem hy⟩
    · intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hpos y hy
      · exact hx_pos
    · have h0lt : 0 < L.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0lt, ← List.getD_eq_getElem?_getD, hzero]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < L.length
      · have hget : (L ++ [x]).getD i 0 = L.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
        rw [hget]
        exact hpresets i hilt
      · have hieq : i = L.length := by omega
        subst hieq
        have hget : (L ++ [x]).getD L.length 0 = x := by
          simp [List.getD_eq_getElem?_getD]
        rw [hget]
        exact ⟨hx3, hx4, hx5⟩

private lemma build_getD_of_le {m n i : ℕ} (hmn : m ≤ n) (hi : i < (build m).length) :
    (build n).getD i 0 = (build m).getD i 0 := by
  induction hmn with
  | refl => rfl
  | @step r hmr ih =>
    have hmr' : m ≤ r := hmr
    have hlen_m : (build m).length = m + 2 := (inv_all m).1
    have hlen_r : (build r).length = r + 2 := (inv_all r).1
    have hir : i < (build r).length := by omega
    have hget : (build (r + 1)).getD i 0 = (build r).getD i 0 := by
      simp [build, List.getD_eq_getElem?_getD, List.getElem?_append_left hir]
    rw [hget, ih]

theorem injOn_a : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj hij
  have hi1 : 1 ≤ i := hi
  have hj1 : 1 ≤ j := hj
  set N := max i j
  have hli : i - 1 < (build i).length := by
    have := (inv_all i).1; omega
  have hlj : j - 1 < (build j).length := by
    have := (inv_all j).1; omega
  have hlNi : i - 1 < (build N).length := by
    have := (inv_all N).1; omega
  have hlNj : j - 1 < (build N).length := by
    have := (inv_all N).1; omega
  have heq : (build N).getD (i - 1) 0 = (build N).getD (j - 1) 0 := by
    rw [build_getD_of_le (le_max_left i j) hli,
        build_getD_of_le (le_max_right i j) hlj]
    exact hij
  have hsub : i - 1 = j - 1 :=
    nodup_getD_inj (inv_all N).2.1 hlNi hlNj heq
  omega

end A253279H2Proof

theorem OMA.solution : OMA.R_oeis_a253279_R1.H2 :=
  A253279H2Proof.injOn_a
