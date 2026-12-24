import OMAReductions.R_oeis_a237671_R2

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Repdigit rigidity, maximal-repdigit exclusion, Fibonacci modular coprimality, and first-entry witness for A237671.R2.H2

This reduction of `OMA.R_oeis_a237671_R2.H2` proves five structural theorems and splits the
remaining bases `B ≥ 11` (`B ≠ 12`) by the arithmetic condition `Nat.Coprime (m + 1) (B - 1)`:

1. **Linear-time small-base elimination (`3 ≤ B ≤ 10` and `B = 12`)**: using a single-pass
   linear-time pair scanner `checkBoundedLin`, we certify that `b B` is eventually periodic and
   uniformly bounded for `B ∈ {3, 4, 5, 6, 7, 8, 9, 10, 12}` (including decimal base `B = 10`),
   so `R2.H2` holds vacuously for all of these bases.
2. **Every-digit `≥ 2` rigidity**: any fixed point `x` of `sortDigits B` with `2 * B^m ≤ x < B^(m+1)`
   has exact digit length `m + 1` and every base-`B` digit in `{2, …, B - 1}` (no `0` or `1`).
3. **Maximal-repdigit exclusion and strict MSB upper bound**: under `R2.H2` with `m ≥ 1`,
   `x + 1 = B^(m+1)` is impossible (either `y` drops to the repunit `< 2 * B^m` or overflows `B^(m+1)`),
   while `y + 1 = B^(m+1)` immediately forces both `x` and `y` to be repdigits. Hence in the
   remaining case both MSBs satisfy `2 ≤ x / B^m ≤ B - 2` and `2 ≤ y / B^m ≤ B - 2`, alongside
   the universal column-carry bounds `B ≤ x / B^m + y / B^m` and `B + 1 ≤ x % B + y % B`.
4. **Fibonacci modular invariant (`mod (B - 1)`) and repdigit coprimality**: for every `B ≥ 2` and
   `k`, `b B k ≡ Nat.fib k [MOD (B - 1)]`, hence `Nat.Coprime (Nat.gcd (b B k) (b B (k + 1))) (B - 1)`.
   Consequently, a pair of width-`(m + 1)` repdigits can occur only when `Nat.Coprime (m + 1) (B - 1)`.
5. **First-entry leading-`1` witness**: before reaching `2 * B^m ≤ b B k` (for `m ≥ 1`), the
   sequence must first enter `[B^m, B^(m+1))` at a strictly earlier index `2 ≤ t < k` with
   `B^m ≤ b B t < 2 * B^m` (leading digit `1`).

This splits `B ≥ 11, B ≠ 12` into two sharp subgoals:
- `H1` (`¬ Nat.Coprime (m + 1) (B - 1)`): pure exclusion (`False`), since repdigits are ruled out
  modulo `B - 1`.
- `H2` (`Nat.Coprime (m + 1) (B - 1)`): repdigit rigidity with all five structural invariants.
-/

namespace A237671R2H2R2

open OMA.S_oeis_a237671 OMA.R_oeis_a237671_R2

/-! ### 1. Linear-time exact base elimination -/

private def stepPair (B : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, sortDigits B (p.2 + p.1))

private def bPair (B : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => stepPair B (bPair B k)

private lemma bPair_eq (B k : ℕ) : bPair B k = (b B k, b B (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bPair, stepPair, ih, b]

private lemma bPair_periodic (B N p : ℕ) (h : bPair B N = bPair B (N + p)) :
    ∀ t : ℕ, bPair B (N + t) = bPair B (N + p + t) := by
  intro t
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 : N + (t + 1) = (N + t) + 1 := by omega
    have h2 : N + p + (t + 1) = (N + p + t) + 1 := by omega
    rw [h1, h2, bPair, bPair, ih]

private lemma bPair_fst_lt_of_periodic (B N p bound : ℕ) (hp : 0 < p)
    (hper : bPair B N = bPair B (N + p))
    (hinit : ∀ j < N + p, (bPair B j).1 < bound) :
    ∀ k : ℕ, (bPair B k).1 < bound := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < N + p
    · exact hinit k hk
    · have heq : bPair B (k - p) = bPair B k := by
        have hper' := bPair_periodic B N p hper (k - p - N)
        have h1 : N + (k - p - N) = k - p := by omega
        have h2 : N + p + (k - p - N) = k := by omega
        rwa [h1, h2] at hper'
      rw [← heq]
      exact ih (k - p) (by omega)

private def scanStep (B bound : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, cur => some cur
  | n + 1, cur =>
    if cur.1 < bound then
      scanStep B bound n (stepPair B cur)
    else
      none

private lemma scanStep_spec (B bound : ℕ) (n k : ℕ) (res : ℕ × ℕ)
    (h : scanStep B bound n (bPair B k) = some res) :
    res = bPair B (k + n) ∧ ∀ j, k ≤ j → j < k + n → (bPair B j).1 < bound := by
  induction n generalizing k with
  | zero =>
    simp only [scanStep, Option.some.injEq] at h
    exact ⟨h.symm, fun j hj1 hj2 => by omega⟩
  | succ n ih =>
    simp only [scanStep] at h
    split at h
    · rename_i hlt
      have hstep : stepPair B (bPair B k) = bPair B (k + 1) := rfl
      rw [hstep] at h
      obtain ⟨hres, hall⟩ := ih (k + 1) h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hres, ?_⟩
      intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
      · exact hlt
      · exact hall j (by omega) (by omega)
    · simp at h

private def checkBoundedLin (B N p bound : ℕ) : Bool :=
  match scanStep B bound N (0, 1) with
  | none => false
  | some pN =>
    match scanStep B bound p pN with
    | none => false
    | some pNp => pN == pNp

private lemma bounded_of_checkLin (B N p bound : ℕ) (hp : 0 < p)
    (h : checkBoundedLin B N p bound = true) : ∀ k : ℕ, b B k < bound := by
  unfold checkBoundedLin at h
  cases h1 : scanStep B bound N (0, 1) with
  | none => simp [h1] at h
  | some pN =>
    cases h2 : scanStep B bound p pN with
    | none => simp [h1, h2] at h
    | some pNp =>
      simp only [h1, h2, beq_iff_eq] at h
      obtain ⟨hpN, hlt1⟩ := scanStep_spec B bound N 0 pN h1
      simp only [Nat.zero_add] at hpN hlt1
      rw [hpN] at h2
      obtain ⟨hpNp, hlt2⟩ := scanStep_spec B bound p N pNp h2
      have hper : bPair B N = bPair B (N + p) := by rw [← hpN, h, hpNp]
      have hinit : ∀ j < N + p, (bPair B j).1 < bound := by
        intro j hj
        by_cases hjN : j < N
        · exact hlt1 j (Nat.zero_le j) hjN
        · exact hlt2 j (by omega) hj
      intro k
      have hk := bPair_fst_lt_of_periodic B N p bound hp hper hinit k
      rwa [bPair_eq] at hk

private lemma b_lt_of_bounded {B m₀ : ℕ} (hB : 3 ≤ B)
    (hb : ∀ k : ℕ, b B k < B ^ m₀) :
    ∀ m ≥ m₀, ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
      (∀ j ≤ k + 1, b B j < B ^ (m + 1)) →
      let x := b B k
      let y := b B (k + 1)
      2 * B ^ m ≤ x → x < B ^ (m + 1) → 2 * B ^ m ≤ y → y < B ^ (m + 1) →
      ¬ B ∣ x + y → B ^ (m + 1) + B ^ m ≤ x + y →
      (∃ d < B, x = Nat.ofDigits B (List.replicate (m + 1) d)) ∧
      (∃ e < B, y = Nat.ofDigits B (List.replicate (m + 1) e)) := by
  intro m hm k _ _ x y hx _ _ _ _ _
  have h1 : b B k < B ^ m₀ := hb k
  have h2 : B ^ m₀ ≤ B ^ m := Nat.pow_le_pow_right (by omega) hm
  change 2 * B ^ m ≤ b B k at hx
  omega

private lemma check_B3 : checkBoundedLin 3 1 3 3 = true := by decide
private lemma check_B4 : checkBoundedLin 4 1 16 16 = true := by decide
private lemma check_B5 : checkBoundedLin 5 1 6 5 = true := by decide
private lemma check_B6 : checkBoundedLin 6 1 20 36 = true := by decide +kernel
private lemma check_B7 : checkBoundedLin 7 1 24 49 = true := by decide +kernel
private lemma check_B8 : checkBoundedLin 8 1 16 64 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma check_B9 : checkBoundedLin 9 20 36 6561 = true := by decide +kernel
set_option maxRecDepth 200000 in
private lemma check_B10 : checkBoundedLin 10 76 120 1000 = true := by decide +kernel
private lemma check_B12 : checkBoundedLin 12 1 20 144 = true := by decide +kernel

/-! ### 2. Basic sorted-digit helpers and every-digit `≥ 2` rigidity -/

private lemma pad_value (B m s : ℕ) :
    Nat.ofDigits B (Nat.digitsAppend B m s) = s := by
  simp [Nat.digitsAppend, Nat.ofDigits_digits]

private lemma sort_pad (xs : List ℕ) (k : ℕ) :
    (xs ++ List.replicate k 0).insertionSort (fun x y : ℕ => y ≤ x) =
      xs.insertionSort (fun x y : ℕ => y ≤ x) ++ List.replicate k 0 := by
  apply List.Perm.eq_of_pairwise' (r := (fun x y : ℕ => y ≤ x))
  · exact List.pairwise_insertionSort _ _
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_insertionSort _ _, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (by simp)
    · intro a _ c hc
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
      exact Nat.zero_le _
  · exact (List.perm_insertionSort _ _).trans
      ((List.perm_insertionSort (fun x y : ℕ => y ≤ x) xs).append_right _).symm

private lemma padded_sort (B M x : ℕ) :
    Nat.ofDigits B ((Nat.digitsAppend B M x).insertionSort (fun x y : ℕ => y ≤ x)) =
      sortDigits B x := by
  simp [Nat.digitsAppend, sort_pad, sortDigits]

private lemma sort_value (B : ℕ) (hB : 2 ≤ B) (ds : List ℕ)
    (hd : ∀ d ∈ ds, d < B) :
    sortDigits B (Nat.ofDigits B ds) =
      Nat.ofDigits B (ds.insertionSort (fun x y : ℕ => y ≤ x)) := by
  rw [← padded_sort B ds.length, (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hd⟩]

private lemma sort_fixed (B : ℕ) (hB : 2 ≤ B) (x : ℕ) :
    sortDigits B (sortDigits B x) = sortDigits B x := by
  let ds := (Nat.digits B x).insertionSort (fun x y : ℕ => y ≤ x)
  have hds : ∀ d ∈ ds, d < B := fun d hd =>
    Nat.digits_lt_base hB ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd)
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  change sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B ds
  rw [← padded_sort B ds.length, he,
      (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _).insertionSort_eq]

private lemma term_fixed (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    sortDigits B (b B k) = b B k := by
  cases k with
  | zero => simp [b, sortDigits]
  | succ k =>
    cases k with
    | zero => simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB, List.insertionSort]
    | succ k => exact sort_fixed B hB _

private lemma sort_lt_pow (B m x : ℕ) (hB : 2 ≤ B) (hx : x < B ^ m) :
    sortDigits B x < B ^ m := by
  rw [← padded_sort B m]
  have hl : ((Nat.digitsAppend B m x).insertionSort (fun x y : ℕ => y ≤ x)).length = m := by
    simp [Nat.length_digitsAppend hB m hx]
  have hbound := Nat.ofDigits_lt_base_pow_length (b := B)
    (l := (Nat.digitsAppend B m x).insertionSort (fun x y : ℕ => y ≤ x)) hB
    (fun d hd => Nat.lt_of_mem_digitsAppend hB m d
      ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd))
  rwa [hl] at hbound

private lemma sort_perm {xs ys : List ℕ} (h : xs.Perm ys) :
    xs.insertionSort (fun x y : ℕ => y ≤ x) = ys.insertionSort (fun x y : ℕ => y ≤ x) :=
  List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _)
    (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _)
    (((List.perm_insertionSort (fun x y : ℕ => y ≤ x) _).trans h).trans
      (List.perm_insertionSort (fun x y : ℕ => y ≤ x) _).symm)

private lemma sort_multiple (B s : ℕ) (hB : 2 ≤ B) :
    sortDigits B (B * s) = sortDigits B s := by
  by_cases h : s = 0
  · simp [h]
  unfold sortDigits
  rw [Nat.digits_base_mul hB (by omega)]
  have perm : (0 :: Nat.digits B s).Perm (Nat.digits B s ++ [0]) := by
    simpa only [List.append_nil] using
      (List.perm_middle (l₁ := Nat.digits B s) (l₂ := []) (a := 0)).symm
  rw [sort_perm perm]
  change Nat.ofDigits B (((Nat.digits B s) ++ List.replicate 1 0).insertionSort _) = _
  rw [sort_pad, Nat.ofDigits_append_replicate_zero]

private lemma all_digits_ge_two {B m x : ℕ} (hB : 2 ≤ B)
    (hlo : 2 * B ^ m ≤ x) (hhi : x < B ^ (m + 1)) (hfix : sortDigits B x = x) :
    (Nat.digits B x).length = m + 1 ∧ ∀ d ∈ Nat.digits B x, 2 ≤ d ∧ d < B := by
  let ds := (Nat.digitsAppend B (m + 1) x).insertionSort (fun a b : ℕ => b ≤ a)
  have hlen : ds.length = m + 1 := by simp [ds, Nat.length_digitsAppend hB _ hhi]
  have hval : Nat.ofDigits B ds = x := (padded_sort B (m + 1) x).trans hfix
  have hd : ∀ d ∈ ds, d < B := fun d hh =>
    Nat.lt_of_mem_digitsAppend hB (m + 1) d ((List.mem_insertionSort _).mp hh)
  have hp : ds.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  have hsplit : ds = ds.dropLast ++ [ds.getLast hne] := (List.dropLast_append_getLast hne).symm
  set pre := ds.dropLast
  set dlast := ds.getLast hne
  have hpre_len : pre.length = m := by
    have : (pre ++ [dlast]).length = m + 1 := by rwa [← hsplit]
    simpa using this
  have hpre_lt : Nat.ofDigits B pre < B ^ m := by
    have hb := Nat.ofDigits_lt_base_pow_length (b := B) (l := pre) hB
      (fun d h => hd d (by rw [hsplit]; simp [h]))
    rwa [hpre_len] at hb
  have hx_eq : x = Nat.ofDigits B pre + B ^ m * dlast := by
    rw [← hval, hsplit, Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
  have hdlast_ge : 2 ≤ dlast := by
    by_contra hlt
    have hle : dlast ≤ 1 := by omega
    have hmul : B ^ m * dlast ≤ B ^ m * 1 := Nat.mul_le_mul_left (B ^ m) hle
    omega
  have hall : ∀ d ∈ ds, 2 ≤ d ∧ d < B := by
    intro d hmem
    refine ⟨?_, hd d hmem⟩
    rw [hsplit] at hmem
    rcases List.mem_append.mp hmem with hpre | hlast
    · rw [hsplit] at hp
      have hge := (List.pairwise_append.mp hp).2.2 d hpre dlast (by simp)
      change dlast ≤ d at hge
      omega
    · have := List.mem_singleton.mp hlast
      omega
  have hdig : Nat.digits B x = ds := by
    rw [← hval]
    apply Nat.digits_ofDigits B (by omega) ds (fun d h => (hall d h).2)
    intro hne'
    have := (hall (ds.getLast hne') (List.getLast_mem hne')).1
    omega
  rw [hdig]
  exact ⟨hlen, hall⟩

/-! ### 3. Maximal-repdigit exclusion, strict MSB bounds, and universal carries -/

private lemma max_word_value (B n : ℕ) (hB : 2 ≤ B) :
    Nat.ofDigits B (List.replicate n (B - 1)) + 1 = B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ', ← ih, Nat.mul_add, Nat.mul_one]
    omega

private lemma sorted_high_word (B m : ℕ) (hB : 2 ≤ B) (ds : List ℕ)
    (hl : ds.length = m + 1) (hd : ∀ d ∈ ds, d < B) (hs : ds.Pairwise (fun x y : ℕ => y ≤ x))
    (hhi : (B - 1) * B ^ m ≤ Nat.ofDigits B ds) : ds = List.replicate (m + 1) (B - 1) := by
  induction ds using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton pre d _ =>
    have hl' : pre.length = m := by simpa using hl
    have hd' : ∀ e ∈ pre, e < B := fun e he => hd e (by simp [he])
    have hp := Nat.ofDigits_lt_base_pow_length hB hd'
    rw [hl'] at hp
    have hdB := hd d (by simp)
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hl', Nat.mul_comm (B ^ m)] at hhi
    have hdmax : d = B - 1 := by
      by_contra hf
      have hle : d + 1 ≤ B - 1 := by omega
      have hmul := Nat.mul_le_mul_right (B ^ m) hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    apply List.eq_replicate_iff.mpr
    refine ⟨hl, ?_⟩
    intro e he
    rcases List.mem_append.mp he with hpre | hlast
    · have hlo := (List.pairwise_append.mp hs).2.2 e hpre d (by simp)
      change d ≤ e at hlo
      specialize hd' e hpre
      omega
    · simpa using (List.mem_singleton.mp hlast).trans hdmax

private lemma high_fixed (B m x : ℕ) (hB : 2 ≤ B) (hx : x < B ^ (m + 1))
    (hf : sortDigits B x = x) (hh : (B - 1) * B ^ m ≤ x) : x + 1 = B ^ (m + 1) := by
  let ds := (Nat.digitsAppend B (m + 1) x).insertionSort (fun x y : ℕ => y ≤ x)
  have hl : ds.length = m + 1 := by simp [ds, Nat.length_digitsAppend hB _ hx]
  have hv : Nat.ofDigits B ds = x := (padded_sort B (m + 1) x).trans hf
  have he := sorted_high_word B m hB ds hl
    (fun d hd => Nat.lt_of_mem_digitsAppend hB _ d
      ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd))
    (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _) (hv.symm ▸ hh)
  rw [← hv, he]
  exact max_word_value B _ hB

private lemma perm_of_sort_value {B : ℕ} (hB : 2 ≤ B) {ds ys : List ℕ}
    (hlen : ds.length = ys.length)
    (hd : ∀ d ∈ ds, d < B) (hy : ∀ d ∈ ys, d < B)
    (hv : sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B ys) :
    ds.Perm ys := by
  rw [sort_value B hB ds hd] at hv
  have he := Nat.ofDigits_inj_of_len_eq hB
    ((List.length_insertionSort (fun x y : ℕ => y ≤ x) ds).trans hlen)
    (fun d hh => hd d ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hh)) hy hv
  exact he ▸ (List.perm_insertionSort (fun x y : ℕ => y ≤ x) ds).symm

private lemma input_of_max (B n s : ℕ) (hB : 3 ≤ B) (hs : s < 2 * B ^ n)
    (hr : sortDigits B s + 1 = B ^ n) : s + 1 = B ^ n := by
  have h2 : 2 ≤ B := by omega
  let ys := List.replicate n (B - 1)
  have hy : ∀ d ∈ ys, d < B := by
    intro d hd
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd
    omega
  have hyval : Nat.ofDigits B ys + 1 = B ^ n := max_word_value B n h2
  have hsv : sortDigits B s = Nat.ofDigits B ys := by omega
  by_cases hlo : s < B ^ n
  · let ds := Nat.digitsAppend B n s
    have he := perm_of_sort_value h2 (ds := ds) (ys := ys)
      (by simp [ds, ys, Nat.length_digitsAppend h2 _ hlo])
      (Nat.lt_of_mem_digitsAppend h2 _) hy
      (by simpa [ds, pad_value] using hsv)
    have hds : ds = ys := List.eq_replicate_iff.mpr
      ⟨Nat.length_digitsAppend h2 n hlo, fun d hd => (List.mem_replicate.mp (he.mem_iff.mp hd)).2⟩
    have hv : Nat.ofDigits B ds = s := pad_value B n s
    rw [← hv, hds]
    exact hyval
  · let ds := Nat.digitsAppend B n (s - B ^ n)
    have hlen : ds.length = n := Nat.length_digitsAppend h2 n (by omega)
    have hv : Nat.ofDigits B (ds ++ [1]) = s := by
      rw [Nat.ofDigits_append, hlen, pad_value, Nat.ofDigits_singleton, Nat.mul_one]
      omega
    have hd : ∀ d ∈ ds ++ [1], d < B := by
      intro d hh
      rcases List.mem_append.mp hh with h | h
      · exact Nat.lt_of_mem_digitsAppend h2 n d h
      · rw [List.mem_singleton.mp h]; omega
    have hy' : ∀ d ∈ ys ++ [0], d < B := by
      intro d hh
      rcases List.mem_append.mp hh with h | h
      · exact hy d h
      · rw [List.mem_singleton.mp h]; omega
    have he := perm_of_sort_value h2 (ds := ds ++ [1]) (ys := ys ++ [0])
      (by simp [hlen, ys]) hd hy' (by simpa only [hv, Nat.ofDigits_append_zero] using hsv)
    have hm : 1 ∈ ys ++ [0] := he.mem_iff.mp (by simp)
    simp [ys, List.mem_replicate] at hm
    omega

private lemma ofDigits_pos_of_exists_pos {B : ℕ} (hB : 2 ≤ B) {l : List ℕ}
    (h : ∃ d ∈ l, 0 < d) : 0 < Nat.ofDigits B l := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := h; simp at hm
  | cons d tl ih =>
    rw [Nat.ofDigits_cons]
    obtain ⟨e, he, hpos⟩ := h
    rcases List.mem_cons.mp he with rfl | htl
    · omega
    · have := ih ⟨e, htl, hpos⟩
      have : 0 < B * Nat.ofDigits B tl := Nat.mul_pos (by omega) this
      omega

private lemma sortDigits_pos {B n : ℕ} (hB : 2 ≤ B) (hn : 0 < n) : 0 < sortDigits B n := by
  unfold sortDigits
  have hne : Nat.digits B n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits B n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero B (by omega)
  apply ofDigits_pos_of_exists_pos hB
  refine ⟨(Nat.digits B n).getLast hne, ?_, by omega⟩
  exact (List.mem_insertionSort _).mpr (List.getLast_mem hne)

private lemma b_pos {B : ℕ} (hB : 2 ≤ B) : ∀ k, 1 ≤ k → 1 ≤ b B k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro h; omega
  | one => intro _; simp [b]
  | more k ih1 ih2 =>
    intro _
    simp only [b]
    have h1 : 1 ≤ b B (k + 1) := ih2 (by omega)
    exact sortDigits_pos hB (by omega)

private lemma rep_add (B n d e : ℕ) :
    Nat.ofDigits B (List.replicate n d) + Nat.ofDigits B (List.replicate n e) =
      Nat.ofDigits B (List.replicate n (d + e)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons]
    rw [← ih]
    ring

private lemma rep_scale (B n d : ℕ) :
    Nat.ofDigits B (List.replicate n d) = d * Nat.ofDigits B (List.replicate n 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons]
    rw [ih]
    ring

private lemma rep_fixed {B : ℕ} (hB : 2 ≤ B) (n d : ℕ) (hd : d < B) :
    sortDigits B (Nat.ofDigits B (List.replicate n d)) = Nat.ofDigits B (List.replicate n d) := by
  rw [sort_value B hB _ (fun t ht => (List.mem_replicate.mp ht).2 ▸ hd)]
  rw [(List.pairwise_replicate.mpr (Or.inr (le_refl d)) :
    (List.replicate n d).Pairwise (fun a b => b ≤ a)).insertionSort_eq]

private lemma repunit_lt_two_pow {B m : ℕ} (hB : 3 ≤ B) :
    Nat.ofDigits B (List.replicate (m + 1) 1) < 2 * B ^ m := by
  have hmax : Nat.ofDigits B (List.replicate (m + 1) (B - 1)) + 1 = B ^ (m + 1) :=
    max_word_value B (m + 1) (by omega)
  rw [rep_scale B (m + 1) (B - 1)] at hmax
  set R := Nat.ofDigits B (List.replicate (m + 1) 1)
  have hmul : (B - 1) * R < (B - 1) * (2 * B ^ m) := by
    have hpow : B ^ (m + 1) = B * B ^ m := pow_succ' B m
    have hB2 : B ≤ 2 * (B - 1) := by omega
    have h1 : B * B ^ m ≤ 2 * (B - 1) * B ^ m := Nat.mul_le_mul_right (B ^ m) hB2
    have h2 : 2 * (B - 1) * B ^ m = (B - 1) * (2 * B ^ m) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma rep_max_add_overflow {B m e : ℕ} (hB : 3 ≤ B) (he : 2 ≤ e) (heB : e < B) :
    B ^ (m + 1) ≤
      sortDigits B (Nat.ofDigits B (List.replicate (m + 1) e) + (B ^ (m + 1) - 1)) := by
  have h2 : 2 ≤ B := by omega
  let L : List ℕ := (e - 1) :: (List.replicate m e ++ [1])
  have hL_len : L.length = m + 2 := by simp [L]
  have hL_d : ∀ d ∈ L, 1 ≤ d ∧ d < B := by
    intro d hd
    simp only [L, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | ⟨_, rfl⟩ | rfl
    · omega
    · omega
    · omega
  have hL_val : Nat.ofDigits B L =
      Nat.ofDigits B (List.replicate (m + 1) e) + (B ^ (m + 1) - 1) := by
    have h1 : Nat.ofDigits B L = (e - 1) + B * (Nat.ofDigits B (List.replicate m e) + B ^ m * 1) := by
      simp [L, Nat.ofDigits_cons, Nat.ofDigits_append]
    have h2' : Nat.ofDigits B (List.replicate (m + 1) e) =
        e + B * Nat.ofDigits B (List.replicate m e) := by
      rw [List.replicate_succ, Nat.ofDigits_cons]
    have hpow : B * B ^ m = B ^ (m + 1) := (pow_succ' B m).symm
    have hpos : 1 ≤ B ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    rw [h1, h2', Nat.mul_add, Nat.mul_one, hpow]
    omega
  rw [← hL_val, sort_value B h2 L (fun d h => (hL_d d h).2)]
  set ss := L.insertionSort (fun a b : ℕ => b ≤ a)
  have hss_len : ss.length = m + 2 := by simp [ss, hL_len]
  have hss_ne : ss ≠ [] := by intro h; simp [h] at hss_len
  have hss_split : ss = ss.dropLast ++ [ss.getLast hss_ne] :=
    (List.dropLast_append_getLast hss_ne).symm
  have hdrop_len : ss.dropLast.length = m + 1 := by simp [hss_len]
  have hlast_ge : 1 ≤ ss.getLast hss_ne :=
    (hL_d _ ((List.mem_insertionSort _).mp (List.getLast_mem hss_ne))).1
  rw [hss_split, Nat.ofDigits_append, hdrop_len, Nat.ofDigits_singleton]
  have hmul : B ^ (m + 1) * 1 ≤ B ^ (m + 1) * ss.getLast hss_ne :=
    Nat.mul_le_mul_left (B ^ (m + 1)) hlast_ge
  omega

private lemma no_max_repdigit_fst {B m k : ℕ} (hB : 3 ≤ B) (hm : 1 ≤ m)
    (hprior : ∀ j ≤ k + 1, b B j < B ^ (m + 1))
    (hx_lo : 2 * B ^ m ≤ b B k)
    (hy_lo : 2 * B ^ m ≤ b B (k + 1)) (hy_hi : b B (k + 1) < B ^ (m + 1)) :
    b B k + 1 ≠ B ^ (m + 1) := by
  intro hmax
  have h2 : 2 ≤ B := by omega
  have hBm : 1 ≤ B ^ m := Nat.one_le_pow _ _ (by omega)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp [b] at hx_lo; omega
    · simp [b] at hx_lo; omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hprev1 : b B k' < B ^ (m + 1) := hprior k' (by omega)
  have hprev2 : b B (k' + 1) < B ^ (m + 1) := hprior (k' + 1) (by omega)
  have hsum_max : b B (k' + 1) + b B k' + 1 = B ^ (m + 1) := by
    apply input_of_max B (m + 1) (b B (k' + 1) + b B k') hB (by omega)
    simpa [b] using hmax
  obtain ⟨e, heB, he_eq, _⟩ := complementary_words B (m + 1) (b B (k' + 1)) (b B k') h2
    (by omega) (term_fixed B h2 (k' + 1)) (term_fixed B h2 k') hsum_max
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0] at he_eq
    have hzero : Nat.ofDigits B (List.replicate (m + 1) 0) = 0 := by
      rw [rep_scale, Nat.zero_mul]
    have hbp := b_pos h2 (k' + 1) (by omega)
    omega
  have hy_eq : b B (k' + 2 + 1) = sortDigits B (b B (k' + 1) + b B (k' + 2)) := by
    change sortDigits B (b B (k' + 2) + b B (k' + 1)) = _
    rw [Nat.add_comm]
  by_cases he1 : e = 1
  · subst he1
    have hx_rep : b B (k' + 2) = Nat.ofDigits B (List.replicate (m + 1) (B - 1)) := by
      have hm' := max_word_value B (m + 1) h2
      omega
    have hy_val : b B (k' + 2 + 1) = Nat.ofDigits B (List.replicate (m + 1) 1) := by
      rw [hy_eq, he_eq, hx_rep, rep_add, show 1 + (B - 1) = B by omega, rep_scale B (m + 1) B,
          sort_multiple B _ h2, rep_fixed h2 (m + 1) 1 (by omega)]
    have hlt := repunit_lt_two_pow (m := m) hB
    omega
  · have he2 : 2 ≤ e := by omega
    have hx_sub : b B (k' + 2) = B ^ (m + 1) - 1 := by omega
    have hov := rep_max_add_overflow (m := m) hB he2 heB
    rw [← he_eq, ← hx_sub, ← hy_eq] at hov
    omega

private lemma max_repdigit_snd_solves {B m k : ℕ} (hB : 3 ≤ B)
    (hprior : ∀ j ≤ k + 1, b B j < B ^ (m + 1))
    (hy_lo : 2 * B ^ m ≤ b B (k + 1))
    (hmax : b B (k + 1) + 1 = B ^ (m + 1)) :
    (∃ d < B, b B k = Nat.ofDigits B (List.replicate (m + 1) d)) ∧
    (∃ e < B, b B (k + 1) = Nat.ofDigits B (List.replicate (m + 1) e)) := by
  have h2 : 2 ≤ B := by omega
  have hBm : 1 ≤ B ^ m := Nat.one_le_pow _ _ (by omega)
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp [b] at hy_lo
    omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hprev1 : b B k' < B ^ (m + 1) := hprior k' (by omega)
  have hprev2 : b B (k' + 1) < B ^ (m + 1) := hprior (k' + 1) (by omega)
  have hsum_max : b B (k' + 1) + b B k' + 1 = B ^ (m + 1) := by
    apply input_of_max B (m + 1) (b B (k' + 1) + b B k') hB (by omega)
    simpa [b] using hmax
  obtain ⟨d, hdB, hd_eq, _⟩ := complementary_words B (m + 1) (b B (k' + 1)) (b B k') h2
    (by omega) (term_fixed B h2 (k' + 1)) (term_fixed B h2 k') hsum_max
  refine ⟨⟨d, hdB, hd_eq⟩, ⟨B - 1, by omega, ?_⟩⟩
  have hm' := max_word_value B (m + 1) h2
  omega

private lemma msb_bounds_of_nonmax {B m x : ℕ} (hB : 3 ≤ B)
    (hlo : 2 * B ^ m ≤ x) (hhi : x < B ^ (m + 1)) (hfix : sortDigits B x = x)
    (hnmax : x + 1 ≠ B ^ (m + 1)) :
    2 ≤ x / B ^ m ∧ x / B ^ m ≤ B - 2 := by
  have h2 : 2 ≤ B := by omega
  have hBm_pos : 0 < B ^ m := pow_pos (by omega) m
  have hlt : x < (B - 1) * B ^ m := by
    by_contra hge
    push Not at hge
    exact hnmax (high_fixed B m x h2 hhi hfix hge)
  constructor
  · exact (Nat.le_div_iff_mul_le hBm_pos).mpr (by simpa [Nat.mul_comm] using hlo)
  · have hdiv_lt : x / B ^ m < B - 1 :=
      (Nat.div_lt_iff_lt_mul hBm_pos).mpr (by simpa [Nat.mul_comm] using hlt)
    omega

private lemma msb_le_lsb_of_sorted {B m x : ℕ} (hB : 2 ≤ B)
    (hx : x < B ^ (m + 1)) (hfix : sortDigits B x = x) :
    x / B ^ m ≤ x % B := by
  let ds := (Nat.digitsAppend B (m + 1) x).insertionSort (fun a b : ℕ => b ≤ a)
  have hlen : ds.length = m + 1 := by simp [ds, Nat.length_digitsAppend hB _ hx]
  have hval : Nat.ofDigits B ds = x := (padded_sort B (m + 1) x).trans hfix
  have hd : ∀ d ∈ ds, d < B := fun d hh =>
    Nat.lt_of_mem_digitsAppend hB (m + 1) d ((List.mem_insertionSort _).mp hh)
  have hp : ds.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  cases hds : ds with
  | nil => exact (hne hds).elim
  | cons d0 tl =>
    have hd0 : d0 < B := hd d0 (by simp [hds])
    have hmod : x % B = d0 := by
      rw [← hval, hds, Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    have hsplit : ds = ds.dropLast ++ [ds.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    set pre := ds.dropLast
    set dlast := ds.getLast hne
    have hpre_len : pre.length = m := by
      have : (pre ++ [dlast]).length = m + 1 := by rwa [← hsplit]
      simpa using this
    have hpre_lt : Nat.ofDigits B pre < B ^ m := by
      have hb := Nat.ofDigits_lt_base_pow_length (b := B) (l := pre) hB
        (fun d h => hd d (by rw [hsplit]; simp [h]))
      rwa [hpre_len] at hb
    have hdiv : x / B ^ m = dlast := by
      have hx' : x = Nat.ofDigits B pre + B ^ m * dlast := by
        rw [← hval, hsplit, Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
      rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) m),
          Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
    rw [hdiv, hmod]
    have hmem : dlast ∈ d0 :: tl := by
      rw [← hds, hsplit]; simp
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact le_rfl
    · rw [hds] at hp
      exact (List.pairwise_cons.mp hp).1 dlast htl

private lemma carry_bounds {B m x y : ℕ} (hB : 2 ≤ B)
    (hx_lt : x < B ^ (m + 1)) (hy_lt : y < B ^ (m + 1))
    (hx_fix : sortDigits B x = x) (hy_fix : sortDigits B y = y)
    (hndiv : ¬ B ∣ x + y) (hsum : B ^ (m + 1) + B ^ m ≤ x + y) :
    x / B ^ m ≤ x % B ∧ y / B ^ m ≤ y % B ∧
      B ≤ x / B ^ m + y / B ^ m ∧ B + 1 ≤ x % B + y % B := by
  have hx_mono := msb_le_lsb_of_sorted hB hx_lt hx_fix
  have hy_mono := msb_le_lsb_of_sorted hB hy_lt hy_fix
  have hBm_pos : 0 < B ^ m := pow_pos (by omega) m
  have hx_eq : x = B ^ m * (x / B ^ m) + x % B ^ m := (Nat.div_add_mod x (B ^ m)).symm
  have hy_eq : y = B ^ m * (y / B ^ m) + y % B ^ m := (Nat.div_add_mod y (B ^ m)).symm
  have hx_rem : x % B ^ m < B ^ m := Nat.mod_lt x hBm_pos
  have hy_rem : y % B ^ m < B ^ m := Nat.mod_lt y hBm_pos
  have hmsb_sum : B ≤ x / B ^ m + y / B ^ m := by
    by_contra hlt
    push Not at hlt
    have hle : x / B ^ m + y / B ^ m + 1 ≤ B := by omega
    have hmul : B ^ m * (x / B ^ m + y / B ^ m + 1) ≤ B ^ m * B :=
      Nat.mul_le_mul_left (B ^ m) hle
    have hpow : B ^ m * B = B ^ (m + 1) := (pow_succ B m).symm
    have hbound : x + y < B ^ (m + 1) + B ^ m := by
      have : x + y = B ^ m * (x / B ^ m + y / B ^ m) + x % B ^ m + y % B ^ m := by
        rw [Nat.mul_add]; omega
      rw [Nat.mul_add, Nat.mul_one, hpow] at hmul
      omega
    omega
  have hlsb_sum : B + 1 ≤ x % B + y % B := by
    have hge : B ≤ x % B + y % B := by omega
    have hne : x % B + y % B ≠ B := by
      intro heq
      apply hndiv
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq, Nat.mod_self]
    omega
  exact ⟨hx_mono, hy_mono, hmsb_sum, hlsb_sum⟩

/-! ### 4. Fibonacci modular invariant (`mod (B - 1)`) and repdigit coprimality -/

private lemma ofDigits_modEq_sum (B : ℕ) (hB : 2 ≤ B) (l : List ℕ) :
    Nat.ofDigits B l ≡ l.sum [MOD (B - 1)] := by
  induction l with
  | nil => simp [Nat.ModEq]
  | cons d tl ih =>
    simp only [Nat.ofDigits_cons, List.sum_cons]
    have hB1 : B ≡ 1 [MOD (B - 1)] := by
      change B % (B - 1) = 1 % (B - 1)
      have h := Nat.add_mod_right 1 (B - 1)
      rwa [show 1 + (B - 1) = B by omega] at h
    have hmul : B * Nat.ofDigits B tl ≡ 1 * tl.sum [MOD (B - 1)] := hB1.mul ih
    simpa [Nat.one_mul] using (Nat.ModEq.refl d).add hmul

private lemma sortDigits_modEq (B n : ℕ) (hB : 2 ≤ B) :
    sortDigits B n ≡ n [MOD (B - 1)] := by
  unfold sortDigits
  have h1 := ofDigits_modEq_sum B hB ((Nat.digits B n).insertionSort (fun a b : ℕ => b ≤ a))
  have h2 : ((Nat.digits B n).insertionSort (fun a b : ℕ => b ≤ a)).sum = (Nat.digits B n).sum :=
    (List.perm_insertionSort _ _).sum_eq
  have h3 := ofDigits_modEq_sum B hB (Nat.digits B n)
  rw [Nat.ofDigits_digits] at h3
  rw [h2] at h1
  exact h1.trans h3.symm

private lemma b_modEq_fib (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    b B k ≡ Nat.fib k [MOD (B - 1)] := by
  induction k using Nat.twoStepInduction with
  | zero => simp [b, Nat.fib, Nat.ModEq]
  | one => simp [b, Nat.fib, Nat.ModEq]
  | more k ih1 ih2 =>
    simp only [b, Nat.fib_add_two]
    have h1 := sortDigits_modEq B (b B (k + 1) + b B k) hB
    have h2 : b B (k + 1) + b B k ≡ Nat.fib (k + 1) + Nat.fib k [MOD (B - 1)] := ih2.add ih1
    simpa [Nat.add_comm] using h1.trans h2

private lemma fib_gcd_succ (k : ℕ) : Nat.gcd (Nat.fib k) (Nat.fib (k + 1)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.fib_add_two, Nat.gcd_add_self_right, Nat.gcd_comm, ih]

private lemma gcd_pair_coprime_sub_one (B k : ℕ) (hB : 2 ≤ B) :
    Nat.Coprime (Nat.gcd (b B k) (b B (k + 1))) (B - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (Nat.gcd (b B k) (b B (k + 1))) (B - 1)
  have hg_B : g ∣ B - 1 := Nat.gcd_dvd_right _ _
  have hg_xy : g ∣ Nat.gcd (b B k) (b B (k + 1)) := Nat.gcd_dvd_left _ _
  have hg_x : g ∣ b B k := dvd_trans hg_xy (Nat.gcd_dvd_left _ _)
  have hg_y : g ∣ b B (k + 1) := dvd_trans hg_xy (Nat.gcd_dvd_right _ _)
  have hfk : g ∣ Nat.fib k :=
    (((b_modEq_fib B hB k).of_dvd hg_B).dvd_iff (dvd_refl g)).mp hg_x
  have hfk1 : g ∣ Nat.fib (k + 1) :=
    (((b_modEq_fib B hB (k + 1)).of_dvd hg_B).dvd_iff (dvd_refl g)).mp hg_y
  have hfg : g ∣ Nat.gcd (Nat.fib k) (Nat.fib (k + 1)) := Nat.dvd_gcd hfk hfk1
  rw [fib_gcd_succ k] at hfg
  exact Nat.eq_one_of_dvd_one hfg

/-! ### 5. First-entry leading-`1` witness -/

private lemma exists_first_entry_leading_one {B m k : ℕ} (hB : 3 ≤ B) (hm : 1 ≤ m)
    (hx_lo : 2 * B ^ m ≤ b B k) :
    ∃ t, 2 ≤ t ∧ t < k ∧ (∀ j < t, b B j < B ^ m) ∧ B ^ m ≤ b B t ∧ b B t < 2 * B ^ m := by
  classical
  have h2 : 2 ≤ B := by omega
  have hBm_gt1 : 1 < B ^ m := by
    have hpow := Nat.pow_le_pow_right (n := B) (by omega) hm
    rw [pow_one] at hpow
    omega
  have hex : ∃ t, B ^ m ≤ b B t := ⟨k, by omega⟩
  set t := Nat.find hex
  have ht_ge : B ^ m ≤ b B t := Nat.find_spec hex
  have ht_min : ∀ j < t, b B j < B ^ m := fun j hj => by
    have := Nat.find_min hex hj
    omega
  have ht_le_k : t ≤ k := Nat.find_min' hex (by omega)
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have : t = 0 ∨ t = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at ht_ge; simp [b] at ht_ge; omega
    · rw [h1] at ht_ge; simp [b] at ht_ge; omega
  have hp1 : b B (t - 2) < B ^ m := ht_min (t - 2) (by omega)
  have hp2 : b B (t - 1) < B ^ m := ht_min (t - 1) (by omega)
  set s := b B (t - 1) + b B (t - 2)
  have hbt_eq : b B t = sortDigits B s := by
    have ht' : t = (t - 2) + 2 := by omega
    conv_lhs => rw [ht']
    simp [b, s, show t - 2 + 1 = t - 1 by omega]
  have hs_lt : s < 2 * B ^ m := by omega
  have hs_ge : B ^ m ≤ s := by
    by_contra hlt
    have := sort_lt_pow B m s h2 (by omega)
    omega
  let ds := Nat.digitsAppend B m (s - B ^ m)
  have hds_len : ds.length = m := Nat.length_digitsAppend h2 m (by omega)
  have hds_val : Nat.ofDigits B (ds ++ [1]) = s := by
    rw [Nat.ofDigits_append, hds_len, pad_value, Nat.ofDigits_singleton, Nat.mul_one]
    omega
  have hds_d : ∀ d ∈ ds ++ [1], d < B := by
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact Nat.lt_of_mem_digitsAppend h2 m d h
    · rw [List.mem_singleton.mp h]; omega
  set ss := (ds ++ [1]).insertionSort (fun a b : ℕ => b ≤ a)
  have hss_len : ss.length = m + 1 := by simp [ss, hds_len]
  have hss_val : Nat.ofDigits B ss = b B t := by
    rw [hbt_eq, ← hds_val, sort_value B h2 _ hds_d]
  have hss_d : ∀ d ∈ ss, d < B := fun d hd => hds_d d ((List.mem_insertionSort _).mp hd)
  have hss_p : ss.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hss_ne : ss ≠ [] := by intro h; simp [h] at hss_len
  have hss_split : ss = ss.dropLast ++ [ss.getLast hss_ne] :=
    (List.dropLast_append_getLast hss_ne).symm
  set pre := ss.dropLast
  set dlast := ss.getLast hss_ne
  have hpre_len : pre.length = m := by
    have : (pre ++ [dlast]).length = m + 1 := by rwa [← hss_split]
    simpa using this
  have hpre_lt : Nat.ofDigits B pre < B ^ m := by
    have hb := Nat.ofDigits_lt_base_pow_length (b := B) (l := pre) h2
      (fun d h => hss_d d (by rw [hss_split]; simp [h]))
    rwa [hpre_len] at hb
  have h1_mem : 1 ∈ ss := (List.mem_insertionSort _).mpr (by simp)
  have hdlast_le : dlast ≤ 1 := by
    rw [hss_split] at h1_mem
    rcases List.mem_append.mp h1_mem with hpre | hlast
    · rw [hss_split] at hss_p
      exact (List.pairwise_append.mp hss_p).2.2 1 hpre dlast (by simp)
    · have := List.mem_singleton.mp hlast; omega
  have hbt_lt : b B t < 2 * B ^ m := by
    have hval' : b B t = Nat.ofDigits B pre + B ^ m * dlast := by
      rw [← hss_val, hss_split, Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
    have hmul : B ^ m * dlast ≤ B ^ m * 1 := Nat.mul_le_mul_left (B ^ m) hdlast_le
    omega
  have ht_lt_k : t < k := by
    by_contra hge
    have htk : t = k := by omega
    rw [htk] at hbt_lt
    omega
  exact ⟨t, ht2, ht_lt_k, ht_min, ht_ge, hbt_lt⟩

end A237671R2H2R2

namespace OMA.R_oeis_a237671_R2_H2_R2
open OMA.S_oeis_a237671 A237671R2H2R2

/-- Non-coprime width regime (`¬ Nat.Coprime (m + 1) (B - 1)`) for bases `B ≥ 11, B ≠ 12`:
because `b B k ≡ Nat.fib k [MOD (B - 1)]` forces `Nat.Coprime (Nat.gcd x y) (B - 1)`, no
pair of width-`(m + 1)` repdigits can exist, so the overflowing `≥ 2`-digit configuration with
all proved rigidity invariants must be impossible for sufficiently large `m`. -/
def H1 : Prop := ∀ B : ℕ, 11 ≤ B → B ≠ 12 → ∃ m₀ : ℕ, ∀ m ≥ m₀,
  ¬ Nat.Coprime (m + 1) (B - 1) →
  ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
    (∀ j ≤ k + 1, OMA.S_oeis_a237671.b B j < B ^ (m + 1)) →
    let x := OMA.S_oeis_a237671.b B k
    let y := OMA.S_oeis_a237671.b B (k + 1)
    2 * B ^ m ≤ x → x < B ^ (m + 1) → 2 * B ^ m ≤ y → y < B ^ (m + 1) →
    ¬ B ∣ x + y → B ^ (m + 1) + B ^ m ≤ x + y →
    (∀ d ∈ Nat.digits B x, 2 ≤ d ∧ d < B) →
    (∀ e ∈ Nat.digits B y, 2 ≤ e ∧ e < B) →
    (2 ≤ x / B ^ m ∧ x / B ^ m ≤ B - 2) →
    (2 ≤ y / B ^ m ∧ y / B ^ m ≤ B - 2) →
    (x / B ^ m ≤ x % B ∧ y / B ^ m ≤ y % B ∧
      B ≤ x / B ^ m + y / B ^ m ∧ B + 1 ≤ x % B + y % B) →
    Nat.Coprime (Nat.gcd x y) (B - 1) →
    (∃ t, 2 ≤ t ∧ t < k ∧ (∀ j < t, OMA.S_oeis_a237671.b B j < B ^ m) ∧
      B ^ m ≤ OMA.S_oeis_a237671.b B t ∧ OMA.S_oeis_a237671.b B t < 2 * B ^ m) →
    False

/-- Coprime width regime (`Nat.Coprime (m + 1) (B - 1)`) for bases `B ≥ 11, B ≠ 12`:
in sufficiently wide windows, any overflowing `≥ 2`-digit pair satisfying all proved rigidity,
carry, non-maximal MSB, Fibonacci coprimality, and first-entry leading-`1` invariants must
consist of two constant words. -/
def H2 : Prop := ∀ B : ℕ, 11 ≤ B → B ≠ 12 → ∃ m₀ : ℕ, ∀ m ≥ m₀,
  Nat.Coprime (m + 1) (B - 1) →
  ∀ k ≤ ((B + m).choose (m + 1)) ^ 2 + 1,
    (∀ j ≤ k + 1, OMA.S_oeis_a237671.b B j < B ^ (m + 1)) →
    let x := OMA.S_oeis_a237671.b B k
    let y := OMA.S_oeis_a237671.b B (k + 1)
    2 * B ^ m ≤ x → x < B ^ (m + 1) → 2 * B ^ m ≤ y → y < B ^ (m + 1) →
    ¬ B ∣ x + y → B ^ (m + 1) + B ^ m ≤ x + y →
    (∀ d ∈ Nat.digits B x, 2 ≤ d ∧ d < B) →
    (∀ e ∈ Nat.digits B y, 2 ≤ e ∧ e < B) →
    (2 ≤ x / B ^ m ∧ x / B ^ m ≤ B - 2) →
    (2 ≤ y / B ^ m ∧ y / B ^ m ≤ B - 2) →
    (x / B ^ m ≤ x % B ∧ y / B ^ m ≤ y % B ∧
      B ≤ x / B ^ m + y / B ^ m ∧ B + 1 ≤ x % B + y % B) →
    Nat.Coprime (Nat.gcd x y) (B - 1) →
    (∃ t, 2 ≤ t ∧ t < k ∧ (∀ j < t, OMA.S_oeis_a237671.b B j < B ^ m) ∧
      B ^ m ≤ OMA.S_oeis_a237671.b B t ∧ OMA.S_oeis_a237671.b B t < 2 * B ^ m) →
    (∃ d < B, x = Nat.ofDigits B (List.replicate (m + 1) d)) ∧
    (∃ e < B, y = Nat.ofDigits B (List.replicate (m + 1) e))

theorem main : H1 → H2 → OMA.R_oeis_a237671_R2.H2 := by
  intro hnoncop hcop B hB
  by_cases hsmall : B ≤ 10
  · interval_cases B
    · exact ⟨1, b_lt_of_bounded (by omega) (bounded_of_checkLin 3 1 3 3 (by decide) check_B3)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_checkLin 4 1 16 16 (by decide) check_B4)⟩
    · exact ⟨1, b_lt_of_bounded (by omega) (bounded_of_checkLin 5 1 6 5 (by decide) check_B5)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_checkLin 6 1 20 36 (by decide) check_B6)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_checkLin 7 1 24 49 (by decide) check_B7)⟩
    · exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_checkLin 8 1 16 64 (by decide) check_B8)⟩
    · exact ⟨4, b_lt_of_bounded (by omega) (bounded_of_checkLin 9 20 36 6561 (by decide) check_B9)⟩
    · exact ⟨3, b_lt_of_bounded (by omega) (bounded_of_checkLin 10 76 120 1000 (by decide) check_B10)⟩
  · by_cases h12 : B = 12
    · subst h12
      exact ⟨2, b_lt_of_bounded (by omega) (bounded_of_checkLin 12 1 20 144 (by decide) check_B12)⟩
    · have h11 : 11 ≤ B := by omega
      have h2 : 2 ≤ B := by omega
      obtain ⟨m₁, hm₁⟩ := hnoncop B h11 h12
      obtain ⟨m₂, hm₂⟩ := hcop B h11 h12
      refine ⟨max 1 (max m₁ m₂), fun m hm k hk hprior hx_lo hx_hi hy_lo hy_hi hndiv hsum => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
      have hmm1 : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hmm2 : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      by_cases hymax : b B (k + 1) + 1 = B ^ (m + 1)
      · exact max_repdigit_snd_solves hB hprior hy_lo hymax
      · have hxmax : b B k + 1 ≠ B ^ (m + 1) :=
          no_max_repdigit_fst hB hm1 hprior hx_lo hy_lo hy_hi
        have hxf := term_fixed B h2 k
        have hyf := term_fixed B h2 (k + 1)
        have hdx := (all_digits_ge_two h2 hx_lo hx_hi hxf).2
        have hdy := (all_digits_ge_two h2 hy_lo hy_hi hyf).2
        have hmx := msb_bounds_of_nonmax hB hx_lo hx_hi hxf hxmax
        have hmy := msb_bounds_of_nonmax hB hy_lo hy_hi hyf hymax
        have hcar := carry_bounds h2 hx_hi hy_hi hxf hyf hndiv hsum
        have hgcd := gcd_pair_coprime_sub_one B k h2
        have hentry := exists_first_entry_leading_one hB hm1 hx_lo
        by_cases hc : Nat.Coprime (m + 1) (B - 1)
        · exact hm₂ m hmm2 hc k hk hprior hx_lo hx_hi hy_lo hy_hi hndiv hsum
            hdx hdy hmx hmy hcar hgcd hentry
        · exact (hm₁ m hmm1 hc k hk hprior hx_lo hx_hi hy_lo hy_hi hndiv hsum
            hdx hdy hmx hmy hcar hgcd hentry).elim

end OMA.R_oeis_a237671_R2_H2_R2
