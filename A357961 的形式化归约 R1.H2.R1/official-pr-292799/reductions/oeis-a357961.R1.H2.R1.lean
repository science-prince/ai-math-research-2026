import OMAReductions.R_oeis_a357961_R1
import Mathlib

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction oeis-a357961.R1.H2.R1: Upper displacement bound and dyadic window-return reduction

We establish unconditionally for OEIS A357961 (`a`):
1. Positivity (`a_pos`) and injectivity (`a_inj`) on positive integers `n ≥ 1`.
2. The binary Hamming-weight bound `2 ^ weight m ≤ m + 1` and the sharp upper displacement bound
   `a n ≤ n + Nat.log 2 n` for all `n ≥ 1` (`a_le_add_log`).
3. A window-return cycle closure theorem (`window_return_implies_cycle`): for any threshold `B ≥ 1`,
   if every escaping edge `x ∈ [1, B]` with `B < a x` eventually returns to `[1, B]`, then every
   `n ∈ [1, B]` lies in a finite cycle.

Using `a_le_add_log`, every edge escaping `[1, 2^m]` lands in the `m`-element dyadic escape window
`(2^m, 2^m + m]`. We therefore reduce `OMA.R_oeis_a357961_R1.H2` (`n > 100`) to two independent,
necessary structural hypotheses:
* `H1`: For every `m ≥ 7` and every `y ∈ (2^m, 2^m + m]`, the forward orbit of `y` eventually
  reaches a non-increasing step `a (a^[k] y) ≤ a^[k] y`.
* `H2`: Every strict descent vertex `z ≥ 1` (`a z < z`) has a bounded forward orbit.
-/

namespace OMA.R_oeis_a357961_R1_H2_R1

open OMA.S_oeis_a357961

/-- Every vertex in the dyadic escape window `(2^m, 2^m + m]` (`m ≥ 7`) eventually reaches a
non-increasing step along its forward orbit. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → ∀ y : ℕ, 2 ^ m < y → y ≤ 2 ^ m + m → ∃ k : ℕ, a (a^[k] y) ≤ a^[k] y

/-- Every strict descent vertex `z ≥ 1` (`a z < z`) has a bounded forward orbit. -/
def H2 : Prop :=
  ∀ z : ℕ, 1 ≤ z → a z < z → ∃ M : ℕ, ∀ k : ℕ, a^[k] z ≤ M

lemma infinite_unused (l : List ℕ) : {m : ℕ | 0 < m ∧ m ∉ l}.Infinite := by
  have h1 : (Set.Ioi (0 : ℕ)).Infinite := Set.Ioi_infinite 0
  have h2 : ({m : ℕ | m ∈ l} : Set ℕ).Finite := l.finite_toSet
  have hEq : {m : ℕ | 0 < m ∧ m ∉ l} = Set.Ioi (0 : ℕ) \ {m : ℕ | m ∈ l} := by
    ext m
    simp [Set.mem_Ioi]
  rw [hEq]
  exact h1.sdiff h2

lemma next_spec (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  unfold next
  exact Nat.nth_mem_of_infinite (infinite_unused l) _

lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma a_one : a 1 = 1 := rfl

lemma a_succ_eq_next (k : ℕ) : a (k + 2) = next (terms k) := by
  simp [a, terms]

lemma a_mem_terms (k : ℕ) : ∀ i : ℕ, i ≤ k → a (i + 1) ∈ terms k := by
  induction k with
  | zero =>
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    simp [a, terms]
  | succ k ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [a_succ_eq_next]
      simp [terms]
    · have hle : i ≤ k := Nat.lt_succ_iff.mp hlt
      exact List.mem_cons_of_mem _ (ih i hle)

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp [a, terms]
    | succ j =>
      rw [a_succ_eq_next]
      exact (next_spec (terms j)).1

lemma a_inj_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  cases i with
  | zero => omega
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero => omega
      | succ k =>
        rw [a_succ_eq_next]
        have hmem : a (i' + 1) ∈ terms k := a_mem_terms k i' (by omega)
        intro heq
        rw [heq] at hmem
        exact (next_spec (terms k)).2 hmem

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (a_inj_lt hi hlt)
  · exact heq
  · exact absurd h.symm (a_inj_lt hj hgt)

lemma a_iter_pos (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : 1 ≤ a^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact a_pos _ ih

lemma a_iter_inj (k : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : a^[k] i = a^[k] j) : i = j := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (a_inj (a_iter_pos i hi k) (a_iter_pos j hj k) h)

lemma nth_unused_le (l : List ℕ) (r : ℕ) :
    Nat.nth (fun m => 0 < m ∧ m ∉ l) r ≤ l.length + r + 1 := by
  classical
  by_contra hle_not
  have hgt : l.length + r + 1 < Nat.nth (fun m => 0 < m ∧ m ∉ l) r := Nat.lt_of_not_ge hle_not
  let p : ℕ → Prop := fun m => 0 < m ∧ m ∉ l
  have hp : {m : ℕ | p m}.Infinite := infinite_unused l
  let I : Finset ℕ := Finset.Icc 1 (l.length + r + 1)
  let S : Finset ℕ := I.filter (fun m => m ∉ l)
  let T : Finset ℕ := I.filter (fun m => m ∈ l)
  have hpart : S.card + T.card = I.card := by
    have h := Finset.card_filter_add_card_filter_not (s := I) (p := fun m => m ∈ l)
    simpa [S, T, add_comm] using h
  have hI : I.card = l.length + r + 1 := by
    simp [I]
  have hT : T.card ≤ l.length := by
    have hsub : T ⊆ l.toFinset := by
      intro m hm
      simp only [T, Finset.mem_filter, List.mem_toFinset] at hm ⊢
      exact hm.2
    exact (Finset.card_le_card hsub).trans l.toFinset_card_le
  have hS : r + 1 ≤ S.card := by omega
  have hsubR : S ⊆ (Finset.range (Nat.nth p r)).filter p := by
    intro m hm
    simp only [S, I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, p] at hm ⊢
    exact ⟨by omega, ⟨by omega, hm.2⟩⟩
  have hcnt : ((Finset.range (Nat.nth p r)).filter p).card = r := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite hp r
  have hle : S.card ≤ r := by
    calc S.card ≤ ((Finset.range (Nat.nth p r)).filter p).card := Finset.card_le_card hsubR
      _ = r := hcnt
  omega

lemma weight_pow_le (m : ℕ) : 2 ^ weight m ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [weight]
    · have hdig : Nat.digits 2 m = m % 2 :: Nat.digits 2 (m / 2) :=
        Nat.digits_def' (by norm_num) hm
      have hw : weight m = m % 2 + weight (m / 2) := by
        unfold weight
        rw [hdig, List.sum_cons]
      have ih' : 2 ^ weight (m / 2) ≤ m / 2 + 1 := ih (m / 2) (Nat.div_lt_self hm (by norm_num))
      rw [hw, pow_add]
      have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
      rcases hmod with h0 | h1
      · rw [h0]
        omega
      · rw [h1]
        omega

lemma weight_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ weight m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm0 : 0 < m := by omega
    have hdig : Nat.digits 2 m = m % 2 :: Nat.digits 2 (m / 2) :=
      Nat.digits_def' (by norm_num) hm0
    have hw : weight m = m % 2 + weight (m / 2) := by
      unfold weight
      rw [hdig, List.sum_cons]
    rw [hw]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have hd : 1 ≤ m / 2 := by omega
      have ih' := ih (m / 2) (Nat.div_lt_self hm0 (by norm_num)) hd
      omega
    · omega

lemma a_succ_le (n : ℕ) (hn : 1 ≤ n) : a (n + 1) ≤ n + weight (a n) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [a_succ_eq_next]
    unfold next
    have hhead : (terms k).headD 0 = a (k + 1) := by
      simp [a]
    rw [hhead]
    have hle := nth_unused_le (terms k) (weight (a (k + 1)) - 1)
    rw [terms_length] at hle
    have hw : 1 ≤ weight (a (k + 1)) := weight_pos _ (a_pos _ (by omega))
    omega

lemma a_le_add_log (n : ℕ) (hn : 1 ≤ n) : a n ≤ n + Nat.log 2 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [a_one]
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hih : a (k + 1) ≤ k + 1 + Nat.log 2 (k + 1) := ih hk
      have hlog_le : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
      have ha_bound : a (k + 1) + 1 ≤ 2 * (k + 1) + 1 := by omega
      have hpow : k + 1 + 1 < 2 ^ (Nat.log 2 (k + 1 + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (k + 1 + 1)
      have hpow2 : 2 * (k + 1) + 1 < 2 ^ (Nat.log 2 (k + 1 + 1) + 2) := by
        have : 2 ^ (Nat.log 2 (k + 1 + 1) + 2) = 2 * 2 ^ (Nat.log 2 (k + 1 + 1) + 1) := by
          rw [pow_succ']
        omega
      have hwpow : 2 ^ weight (a (k + 1)) < 2 ^ (Nat.log 2 (k + 1 + 1) + 2) := by
        calc 2 ^ weight (a (k + 1)) ≤ a (k + 1) + 1 := weight_pow_le _
          _ ≤ 2 * (k + 1) + 1 := ha_bound
          _ < 2 ^ (Nat.log 2 (k + 1 + 1) + 2) := hpow2
      have hw_lt : weight (a (k + 1)) < Nat.log 2 (k + 1 + 1) + 2 :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hwpow
      have hstep := a_succ_le (k + 1) hk
      omega

lemma cycle_of_bounded_orbit {n M : ℕ} (hn : 1 ≤ n) (hM : ∀ k : ℕ, a^[k] n ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ a^[k] n = n := by
  let f : Fin (M + 2) → Fin (M + 1) := fun i => ⟨a^[i.1] n, Nat.lt_succ_of_le (hM i.1)⟩
  have hcard : Fintype.card (Fin (M + 1)) < Fintype.card (Fin (M + 2)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have heq : a^[i.1] n = a^[j.1] n := congrArg Fin.val hfeq
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j.1 - i.1, by omega, ?_⟩
    apply a_iter_inj i.1 (a_iter_pos n hn (j.1 - i.1)) hn
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
    exact heq.symm
  · refine ⟨i.1 - j.1, by omega, ?_⟩
    apply a_iter_inj j.1 (a_iter_pos n hn (i.1 - j.1)) hn
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]
    exact heq

lemma window_return_implies_cycle {B n : ℕ} (hn1 : 1 ≤ n) (hnB : n ≤ B)
    (hret : ∀ x : ℕ, 1 ≤ x → x ≤ B → B < a x → ∃ k : ℕ, 1 ≤ k ∧ a^[k] (a x) ≤ B) :
    ∃ k : ℕ, 1 ≤ k ∧ a^[k] n = n := by
  classical
  have hstep : ∀ x : {y : ℕ // 1 ≤ y ∧ y ≤ B}, ∃ t : ℕ, 1 ≤ t ∧ a^[t] x.1 ≤ B := by
    intro x
    rcases le_or_gt (a x.1) B with hle | hgt
    · exact ⟨1, le_rfl, by simpa using hle⟩
    · obtain ⟨k, hk1, hkB⟩ := hret x.1 x.2.1 x.2.2 hgt
      refine ⟨k + 1, by omega, ?_⟩
      simpa [Function.iterate_succ_apply] using hkB
  let stepLen : {y : ℕ // 1 ≤ y ∧ y ≤ B} → ℕ := fun x => Classical.choose (hstep x)
  have hstepLen_pos : ∀ x, 1 ≤ stepLen x := fun x => (Classical.choose_spec (hstep x)).1
  have hstepLen_le : ∀ x, a^[stepLen x] x.1 ≤ B := fun x => (Classical.choose_spec (hstep x)).2
  let R : {y : ℕ // 1 ≤ y ∧ y ≤ B} → {y : ℕ // 1 ≤ y ∧ y ≤ B} :=
    fun x => ⟨a^[stepLen x] x.1, a_iter_pos x.1 x.2.1 _, hstepLen_le x⟩
  let x0 : {y : ℕ // 1 ≤ y ∧ y ≤ B} := ⟨n, hn1, hnB⟩
  let T : ℕ → ℕ := fun j =>
    Nat.rec 0 (fun m acc => acc + stepLen (R^[m] x0)) j
  have hT_succ : ∀ m : ℕ, T (m + 1) = T m + stepLen (R^[m] x0) := fun m => rfl
  have hT_strictMono : StrictMono T := by
    refine strictMono_nat_of_lt_succ (fun m => ?_)
    rw [hT_succ]
    have := hstepLen_pos (R^[m] x0)
    omega
  have hR_eq : ∀ j : ℕ, (R^[j] x0).1 = a^[T j] n := by
    intro j
    induction j with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', hT_succ, add_comm, Function.iterate_add_apply, ← ih]
  let f : Fin (B + 2) → Fin (B + 1) :=
    fun i => ⟨(R^[i.1] x0).1, Nat.lt_succ_of_le (R^[i.1] x0).2.2⟩
  have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have heq : a^[T i.1] n = a^[T j.1] n := by
    have hv : (R^[i.1] x0).1 = (R^[j.1] x0).1 := congrArg Fin.val hfeq
    rwa [hR_eq, hR_eq] at hv
  have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hTlt : T i.1 < T j.1 := hT_strictMono hlt
    refine ⟨T j.1 - T i.1, by omega, ?_⟩
    apply a_iter_inj (T i.1) (a_iter_pos n hn1 (T j.1 - T i.1)) hn1
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hTlt)]
    exact heq.symm
  · have hTlt : T j.1 < T i.1 := hT_strictMono hgt
    refine ⟨T i.1 - T j.1, by omega, ?_⟩
    apply a_iter_inj (T j.1) (a_iter_pos n hn1 (T i.1 - T j.1)) hn1
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hTlt)]
    exact heq

theorem main : H1 → H2 → OMA.R_oeis_a357961_R1.H2 := by
  intro h1 h2 n hn100 hn1
  let m : ℕ := Nat.log 2 n + 1
  have hm7 : 7 ≤ m := by
    have hlog6 : 6 ≤ Nat.log 2 n := by
      exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 6 ≤ n)
    omega
  have hnB : n ≤ 2 ^ m := by
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
  refine window_return_implies_cycle hn1 hnB (fun x hx1 hxB hax => ?_)
  have hlogx : Nat.log 2 x ≤ m := by
    calc Nat.log 2 x ≤ Nat.log 2 (2 ^ m) := Nat.log_mono_right hxB
      _ = m := Nat.log_pow (by norm_num) m
  have hay_le : a x ≤ 2 ^ m + m := by
    have hdisp := a_le_add_log x hx1
    omega
  obtain ⟨k, hk⟩ := h1 m hm7 (a x) hax hay_le
  let z : ℕ := a^[k] (a x)
  have hz1 : 1 ≤ z := a_iter_pos (a x) (a_pos x hx1) k
  rcases eq_or_lt_of_le hk with heq | hlt
  · exfalso
    have hfix : a^[k] (a (a x)) = a^[k] (a x) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact heq
    have haax : a (a x) = a x := a_iter_inj k (a_pos _ (a_pos x hx1)) (a_pos x hx1) hfix
    have hax_eq : a x = x := a_inj (a_pos x hx1) hx1 haax
    omega
  · obtain ⟨M, hM⟩ := h2 z hz1 hlt
    obtain ⟨L, hL1, hLcycle⟩ := cycle_of_bounded_orbit hz1 hM
    have hxL : a^[L] x = x := by
      apply a_iter_inj (k + 1) (a_iter_pos x hx1 L) hx1
      have h1' : a^[k + 1] (a^[L] x) = a^[L] (a^[k + 1] x) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      have h2' : a^[k + 1] x = z := Function.iterate_succ_apply a k x
      rw [h1', h2', hLcycle]
    have hL2 : 2 ≤ L := by
      by_contra hLlt
      have hL_eq : L = 1 := by omega
      rw [hL_eq] at hxL
      simp at hxL
      omega
    refine ⟨L - 1, by omega, ?_⟩
    have hret' : a^[L - 1] (a x) = a^[L] x := by
      have : a^[L - 1 + 1] x = a^[L - 1] (a x) := Function.iterate_succ_apply a (L - 1) x
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at this
      exact this.symm
    rw [hret', hxL]
    exact hxB

end OMA.R_oeis_a357961_R1_H2_R1
