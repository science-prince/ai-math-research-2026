import OMAStatements.S_oeis_a237671

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R5 for OEIS A237671: Zero-Digit Deletion, Carry-Induced `1`-Injection, Fibonacci Cooling Window, and Small-Digit Persistence

We establish five unconditional global structural theorems for the sorted-digit Fibonacci
recurrence `b B` (valid for all bases `B ≥ 3`, and where applicable `B ≥ 2`), and use them
to reduce `OMA.S_oeis_a237671.main` to two symmetric small-digit persistence hypotheses at
record-length transitions:

1. **Exact zero-digit deletion conservation** (`sortDigits_length_add_count_zero`):
   for every base `B ≥ 2` and every `m : ℕ`,
   `(Nat.digits B (sortDigits B m)).length + (Nat.digits B m).count 0 = (Nat.digits B m).length`.
   Every `0` digit in `x + y` deletes exactly one digit upon sorting, and no other mechanism
   changes digit length.
2. **Sort-digits ceiling and carry-induced `1`-injection** (`sortDigits_lt_mul_pow`,
   `record_one_injection`): for all `B ≥ 2`, `1 ≤ c ≤ B`, and `m < c * B ^ L`,
   `sortDigits B m < c * B ^ L`. At every record-length transition `L → L + 1`, the top carry
   injects a fresh digit `1` into `z = b B (k + 2)`, forcing
   `1 ≤ (Nat.digits B z).count 1` and `z / B ^ L = 1` (hence `B ^ L ≤ z < 2 * B ^ L`).
3. **Fibonacci refractory / cooling window** (`fibonacci_cooling_window`): whenever
   `b B k < B ^ L` and `b B (k + 1) < B ^ L`, for every `t : ℕ` with `Nat.fib (t + 2) ≤ B`,
   `b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L ≤ B ^ (L + 1)`. In particular, no two
   consecutive record-length jumps can occur for any `B ≥ 3`, and after any record jump to
   length `L + 1`, no jump to `L + 2` can occur while `Nat.fib (t + 2) ≤ B`.
4. **Pisano-period modular invariant** (`b_mod_sub_one`): for every `B ≥ 2` and `k : ℕ`,
   `b B k ≡ Nat.fib k [MOD B - 1]`.
5. **Small-digit vanishing at record-length transitions** (`record_small_digit_vanishing`):
   defining `((Nat.digits B u).filter (fun d => d ≤ (B - 1) / 2)).length = ((Nat.digits B u).filter (· ≤ (B - 1) / 2)).length`, at every
   record-length transition `k`, the child `b B (k + 2)` has `1 ≤ smallCount B (b B (k + 2))`
   (via `1`-injection), while at least one parent has **zero** small digits:
   `smallCount B (b B k) = 0 ∨ smallCount B (b B (k + 1)) = 0`.

Consequently, `OMA.S_oeis_a237671.main` reduces to proving that above some length threshold
`L₀(B)`, both parents `b B k` (`H1`) and `b B (k + 1)` (`H2`) at any record-length transition
must retain at least one small digit `≤ (B - 1) / 2`.
-/

namespace OMA.R_oeis_a237671_R5

open OMA.S_oeis_a237671

/-! ### Part 1: Basic properties of `sortDigits` and digit lists -/

private theorem sort_pad (xs : List ℕ) (k : ℕ) :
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

private theorem padded_sort (B M x : ℕ) :
    Nat.ofDigits B ((Nat.digitsAppend B M x).insertionSort (fun x y : ℕ => y ≤ x)) =
      sortDigits B x := by
  simp [Nat.digitsAppend, sort_pad, sortDigits]

private theorem sort_fixed (B : ℕ) (hB : 2 ≤ B) (x : ℕ) :
    sortDigits B (sortDigits B x) = sortDigits B x := by
  let ds := (Nat.digits B x).insertionSort (fun x y : ℕ => y ≤ x)
  have hds : ∀ d ∈ ds, d < B := fun d hd =>
    Nat.digits_lt_base hB ((List.mem_insertionSort (fun x y : ℕ => y ≤ x)).mp hd)
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  change sortDigits B (Nat.ofDigits B ds) = Nat.ofDigits B ds
  rw [← padded_sort B ds.length, he,
    (List.pairwise_insertionSort (fun x y : ℕ => y ≤ x) _).insertionSort_eq]

private theorem term_fixed (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    sortDigits B (b B k) = b B k := by
  cases k with
  | zero => simp [b, sortDigits]
  | succ k =>
    cases k with
    | zero => simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB, List.insertionSort]
    | succ k => exact sort_fixed B hB _

private theorem digits_length_le_of_lt_pow (B L x : ℕ) (hB : 2 ≤ B) (hx : x < B ^ L) :
    (Nat.digits B x).length ≤ L := by
  by_cases h0 : x = 0
  · subst h0; simp
  · by_contra! hgt
    have hpow := Nat.base_pow_length_digits_le B x (by omega) h0
    have hle : B ^ (L + 1) ≤ B ^ (Nat.digits B x).length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : B * x < B ^ (L + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hx (by omega)
    omega

private theorem lt_pow_of_digits_length_le (B L x : ℕ) (hB : 2 ≤ B)
    (hlen : (Nat.digits B x).length ≤ L) : x < B ^ L := by
  have hlt := Nat.lt_base_pow_length_digits (b := B) (by omega) (m := x)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hlen)

private theorem sortDigits_lt_pow (B L m : ℕ) (hB : 2 ≤ B) (hm : m < B ^ L) :
    sortDigits B m < B ^ L := by
  unfold sortDigits
  have hlt := Nat.ofDigits_lt_base_pow_length (b := B)
    (l := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)) hB
    (fun d hd => Nat.digits_lt_base hB ((List.mem_insertionSort _).mp hd))
  rw [List.length_insertionSort] at hlt
  exact lt_of_lt_of_le hlt
    (Nat.pow_le_pow_right (by omega) (digits_length_le_of_lt_pow B L m hB hm))

private theorem digits_sum_ofDigits (B : ℕ) (hB : 2 ≤ B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) :
    (Nat.digits B (Nat.ofDigits B ds)).sum = ds.sum := by
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  have hsum := congrArg List.sum he
  simp [Nat.digitsAppend] at hsum
  exact hsum

private theorem sortDigits_sum (B m : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B (sortDigits B m)).sum = (Nat.digits B m).sum := by
  unfold sortDigits
  rw [digits_sum_ofDigits B hB _ (fun d hd => Nat.digits_lt_base hB
    ((List.mem_insertionSort _).mp hd))]
  exact (List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)).sum_eq

private theorem digits_count_ofDigits (B d : ℕ) (hB : 2 ≤ B) (hd : d ≠ 0) (ds : List ℕ)
    (hds : ∀ a ∈ ds, a < B) :
    (Nat.digits B (Nat.ofDigits B ds)).count d = ds.count d := by
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  have hcnt := congrArg (fun l => l.count d) he
  simp only [Nat.digitsAppend, List.count_append, List.count_replicate] at hcnt
  have hbeq : (0 == d) = false := beq_false_of_ne (Ne.symm hd)
  rw [hbeq] at hcnt
  simpa using hcnt

private theorem sortDigits_count (B d m : ℕ) (hB : 2 ≤ B) (hd : d ≠ 0) :
    (Nat.digits B (sortDigits B m)).count d = (Nat.digits B m).count d := by
  unfold sortDigits
  rw [digits_count_ofDigits B d hB hd _ (fun a ha => Nat.digits_lt_base hB
    ((List.mem_insertionSort _).mp ha))]
  exact (List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)).count_eq d

/-! ### Part 2: Exact zero-digit deletion conservation -/

private theorem perm_filter_split {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (fun a => !p a))
  | [] => by simp
  | a :: t => by
    have ih := perm_filter_split p t
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons a).trans (List.perm_middle.symm)

private theorem ofDigits_replicate_zero (B : ℕ) :
    ∀ k : ℕ, Nat.ofDigits B (List.replicate k 0) = 0
  | 0 => by simp
  | k + 1 => by rw [List.replicate_succ, Nat.ofDigits_cons, ofDigits_replicate_zero B k]; simp

private theorem split_sorted_zeros (ds : List ℕ)
    (hp : ds.Pairwise (fun a b : ℕ => b ≤ a)) :
    ds = ds.filter (fun d => d != 0) ++ List.replicate (ds.count 0) 0 := by
  apply List.Perm.eq_of_pairwise' (r := (fun x y : ℕ => y ≤ x))
  · exact hp
  · apply List.pairwise_append.mpr
    refine ⟨hp.filter _, List.pairwise_replicate.mpr (by simp), ?_⟩
    intro a _ c hc
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hc
    exact Nat.zero_le _
  · have hperm : ds.Perm (ds.filter (fun d => d != 0) ++ ds.filter (fun d => !(d != 0))) :=
      perm_filter_split (fun d => d != 0) ds
    have hfilt0 : ds.filter (fun d => !(d != 0)) = List.replicate (ds.count 0) 0 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨?_, ?_⟩
      · rw [List.count_eq_length_filter]
        apply congrArg List.length
        apply congrArg (fun f => List.filter f ds)
        funext d
        cases d <;> rfl
      · intro x hx
        have hx' := (List.mem_filter.mp hx).2
        cases x with
        | zero => rfl
        | succ _ => simp at hx'
    rwa [hfilt0] at hperm

/-- Exact zero-digit deletion identity: sorting the base-`B` digits of `m` removes every `0`
digit and preserves the count of every nonzero digit, so
`len(sortDigits B m) + count 0 (digits B m) = len(digits B m)`. -/
theorem sortDigits_length_add_count_zero (B m : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B (sortDigits B m)).length + (Nat.digits B m).count 0 =
      (Nat.digits B m).length := by
  let ds := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)
  have hperm : ds.Perm (Nat.digits B m) := List.perm_insertionSort _ _
  have hhp : ds.Pairwise (fun a b : ℕ => b ≤ a) := List.pairwise_insertionSort _ _
  have hsplit : ds = ds.filter (fun d => d != 0) ++ List.replicate (ds.count 0) 0 :=
    split_sorted_zeros ds hhp
  let nz := ds.filter (fun d => d != 0)
  have hval : sortDigits B m = Nat.ofDigits B nz := by
    change Nat.ofDigits B ds = Nat.ofDigits B nz
    conv_lhs => rw [hsplit, Nat.ofDigits_append, ofDigits_replicate_zero]
    simp [nz]
  have hnz_lt : ∀ d ∈ nz, d < B := fun d hd =>
    Nat.digits_lt_base hB (hperm.mem_iff.mp (List.mem_filter.mp hd).1)
  have hnz_ne0 : ∀ d ∈ nz, d ≠ 0 := by
    intro d hd
    have h := (List.mem_filter.mp hd).2
    simpa using h
  have hdig : Nat.digits B (sortDigits B m) = nz := by
    rw [hval]
    exact Nat.digits_ofDigits B (by omega) nz hnz_lt (fun hne => hnz_ne0 _ (List.getLast_mem hne))
  have hlen_split := congrArg List.length hsplit
  simp only [List.length_append, List.length_replicate] at hlen_split
  rw [hdig, ← hperm.length_eq, ← hperm.count_eq 0]
  exact hlen_split.symm

/-! ### Part 3: Sort-digits ceiling lemma and Fibonacci refractory window -/

private theorem ofDigits_lt_mul_pow_of_last_lt (B c : ℕ) (hB : 2 ≤ B) :
    ∀ (l : List ℕ) (hne : l ≠ []),
      (∀ d ∈ l, d < B) →
      l.getLast hne < c →
      Nat.ofDigits B l < c * B ^ (l.length - 1)
  | [], hne, _, _ => (hne rfl).elim
  | [d], _, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    simp only [Nat.ofDigits_singleton, List.length_singleton, Nat.sub_self, pow_zero, mul_one]
    exact hlast
  | d :: a :: t, _, hlt, hlast => by
    have hne' : a :: t ≠ [] := List.cons_ne_nil a t
    have hlast' : (a :: t).getLast hne' < c := by simpa using hlast
    have ih := ofDigits_lt_mul_pow_of_last_lt B c hB (a :: t) hne'
      (fun u hu => hlt u (by simp [hu])) hlast'
    have hdB : d < B := hlt d (by simp)
    have hlen : (d :: a :: t).length - 1 = ((a :: t).length - 1) + 1 := by simp
    rw [Nat.ofDigits_cons, hlen, pow_succ']
    have hmul : B * Nat.ofDigits B (a :: t) + B ≤ B * (c * B ^ ((a :: t).length - 1)) := by
      have : Nat.ofDigits B (a :: t) + 1 ≤ c * B ^ ((a :: t).length - 1) := by omega
      have h1 := Nat.mul_le_mul_left B this
      rw [Nat.mul_add, Nat.mul_one] at h1
      exact h1
    have hassoc : c * (B * B ^ ((a :: t).length - 1)) = B * (c * B ^ ((a :: t).length - 1)) := by
      ring
    omega

/-- Sort-digits ceiling lemma: for any `B ≥ 2`, `1 ≤ c ≤ B`, and `m < c * B ^ L`,
sorting the base-`B` digits of `m` preserves the upper bound `sortDigits B m < c * B ^ L`. -/
theorem sortDigits_lt_mul_pow (B L c m : ℕ) (hB : 2 ≤ B) (hc1 : 1 ≤ c) (hcB : c ≤ B)
    (hm : m < c * B ^ L) : sortDigits B m < c * B ^ L := by
  by_cases hlt : m < B ^ L
  · have h1 := sortDigits_lt_pow B L m hB hlt
    have h2 : B ^ L ≤ c * B ^ L := Nat.le_mul_of_pos_left _ hc1
    omega
  · have hge : B ^ L ≤ m := by omega
    have hm_lt_pow : m < B ^ (L + 1) := by
      rw [pow_succ']
      have hmul : c * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right (B ^ L) hcB
      omega
    have hm_len_le : (Nat.digits B m).length ≤ L + 1 :=
      digits_length_le_of_lt_pow B (L + 1) m hB hm_lt_pow
    have hm_len_ge : L + 1 ≤ (Nat.digits B m).length := by
      by_contra! hle
      have := lt_pow_of_digits_length_le B L m hB (by omega)
      omega
    have hm_len : (Nat.digits B m).length = L + 1 := by omega
    by_cases h0 : (Nat.digits B m).count 0 = 0
    · -- No zero digits: sorted list has length L + 1 and last (minimum) digit ≤ m / B^L < c
      let ds := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)
      have hperm : ds.Perm (Nat.digits B m) := List.perm_insertionSort _ _
      have hlen_ds : ds.length = L + 1 := by rw [hperm.length_eq, hm_len]
      have hne_ds : ds ≠ [] := by intro h; simp [h] at hlen_ds
      have hne_m : Nat.digits B m ≠ [] := by intro h; simp [h] at hm_len
      have hlast_m : (Nat.digits B m).getLast hne_m < c := by
        have hpos : m ≠ 0 := by
          have : 1 ≤ B ^ L := Nat.one_le_pow L B (by omega)
          omega
        have hbase := Nat.getLast_digit_ne_zero B hpos
        -- m = Nat.ofDigits B (dropLast) + B^L * getLast
        have hsplit := (List.dropLast_append_getLast hne_m).symm
        have hdrop_len : (Nat.digits B m).dropLast.length = L := by
          rw [List.length_dropLast, hm_len]; omega
        have hm_eq : m = Nat.ofDigits B (Nat.digits B m).dropLast +
            B ^ L * (Nat.digits B m).getLast hne_m := by
          conv_lhs => rw [← Nat.ofDigits_digits B m, hsplit, Nat.ofDigits_append,
            hdrop_len, Nat.ofDigits_singleton]
        by_contra! hgec
        have hmul : B ^ L * c ≤ B ^ L * (Nat.digits B m).getLast hne_m :=
          Nat.mul_le_mul_left (B ^ L) hgec
        have hcomm : B ^ L * c = c * B ^ L := Nat.mul_comm _ _
        omega
      have hlast_mem_ds : (Nat.digits B m).getLast hne_m ∈ ds :=
        hperm.mem_iff.mpr (List.getLast_mem hne_m)
      have hp : ds.Pairwise (fun a b : ℕ => b ≤ a) := List.pairwise_insertionSort _ _
      have hlast_ds_le : ds.getLast hne_ds ≤ (Nat.digits B m).getLast hne_m := by
        have hsplit := (List.dropLast_append_getLast hne_ds).symm
        rw [hsplit] at hlast_mem_ds hp
        rcases List.mem_append.mp hlast_mem_ds with hpre | hlast
        · exact (List.pairwise_append.mp hp).2.2 _ hpre (ds.getLast hne_ds) (by simp)
        · have : (Nat.digits B m).getLast hne_m = ds.getLast hne_ds := by simpa using hlast
          omega
      have hlt_ds := ofDigits_lt_mul_pow_of_last_lt B c hB ds hne_ds
        (fun d hd => Nat.digits_lt_base hB (hperm.mem_iff.mp hd))
        (lt_of_le_of_lt hlast_ds_le hlast_m)
      rw [hlen_ds] at hlt_ds
      simpa [sortDigits, ds] using hlt_ds
    · -- At least one zero digit: length drops to ≤ L, so sortDigits B m < B^L ≤ c * B^L
      have hlen_eq := sortDigits_length_add_count_zero B m hB
      have hsz_len : (Nat.digits B (sortDigits B m)).length ≤ L := by omega
      have h1 := lt_pow_of_digits_length_le B L (sortDigits B m) hB hsz_len
      have h2 : B ^ L ≤ c * B ^ L := Nat.le_mul_of_pos_left _ hc1
      omega

/-- Fibonacci refractory / cooling window: whenever `b B k < B ^ L` and `b B (k + 1) < B ^ L`,
for every `t : ℕ` with `Nat.fib (t + 2) ≤ B`, we have `b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L`.
In particular, `b B (k + 1 + t) < B ^ (L + 1)`, so no further record jump to `L + 2` can occur
while `Nat.fib (t + 2) ≤ B`. -/
theorem fibonacci_cooling_window (B L k : ℕ) (hB : 2 ≤ B)
    (hx : b B k < B ^ L) (hy : b B (k + 1) < B ^ L) :
    ∀ t : ℕ, Nat.fib (t + 2) ≤ B → b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L := by
  intro t
  induction t using Nat.twoStepInduction with
  | zero =>
    intro _
    have hfib2 : Nat.fib (0 + 2) = 1 := by decide
    rw [Nat.add_zero, hfib2, one_mul]
    exact hy
  | one =>
    intro hle
    have hsum : b B (k + 1) + b B k < 2 * B ^ L := by omega
    have hfib : Nat.fib (1 + 2) = 2 := by decide
    rw [hfib] at hle ⊢
    change sortDigits B (b B (k + 1) + b B k) < 2 * B ^ L
    exact sortDigits_lt_mul_pow B L 2 (b B (k + 1) + b B k) hB (by omega) hle hsum
  | more t ih0 ih1 =>
    intro hle
    have hrec : Nat.fib (t + 2 + 2) = Nat.fib (t + 2) + Nat.fib (t + 1 + 2) := by
      rw [show t + 1 + 2 = (t + 2) + 1 by omega]
      exact Nat.fib_add_two
    have hle0 : Nat.fib (t + 2) ≤ B := by omega
    have hle1 : Nat.fib (t + 1 + 2) ≤ B := by omega
    have h0 := ih0 hle0
    have h1 := ih1 hle1
    have hfib_pos : 1 ≤ Nat.fib (t + 2 + 2) := by
      have : 1 ≤ Nat.fib (t + 2) := Nat.fib_pos.mpr (by omega)
      omega
    have hidx : k + 1 + (t + 2) = (k + 1 + t) + 2 := by omega
    have hidx1 : (k + 1 + t) + 1 = k + 1 + (t + 1) := by omega
    rw [hidx, b, hidx1]
    have hsum : b B (k + 1 + (t + 1)) + b B (k + 1 + t) < Nat.fib (t + 2 + 2) * B ^ L := by
      rw [hrec, Nat.add_mul]
      omega
    exact sortDigits_lt_mul_pow B L (Nat.fib (t + 2 + 2)) _ hB hfib_pos hle hsum

/-! ### Part 4: Pisano-period modular invariant -/

private theorem ofDigits_modEq_sum (B : ℕ) (hB : 2 ≤ B) :
    ∀ l : List ℕ, Nat.ofDigits B l ≡ l.sum [MOD B - 1]
  | [] => by simp [Nat.ModEq]
  | d :: t => by
    have ih := ofDigits_modEq_sum B hB t
    have hB1 : B ≡ 1 [MOD B - 1] := by
      change B % (B - 1) = 1 % (B - 1)
      have h : (1 + (B - 1)) % (B - 1) = 1 % (B - 1) := Nat.add_mod_right 1 (B - 1)
      rwa [show 1 + (B - 1) = B by omega] at h
    have hmul : B * Nat.ofDigits B t ≡ 1 * t.sum [MOD B - 1] := hB1.mul ih
    simp only [Nat.ofDigits_cons, List.sum_cons, one_mul] at hmul ⊢
    exact Nat.ModEq.add_left d hmul

private theorem sortDigits_modEq (B m : ℕ) (hB : 2 ≤ B) :
    sortDigits B m ≡ m [MOD B - 1] := by
  have h1 : sortDigits B m ≡ (Nat.digits B (sortDigits B m)).sum [MOD B - 1] := by
    conv_lhs => rw [← Nat.ofDigits_digits B (sortDigits B m)]
    exact ofDigits_modEq_sum B hB _
  have h2 : m ≡ (Nat.digits B m).sum [MOD B - 1] := by
    conv_lhs => rw [← Nat.ofDigits_digits B m]
    exact ofDigits_modEq_sum B hB _
  rw [sortDigits_sum B m hB] at h1
  exact h1.trans h2.symm

/-- Pisano-period modular invariant: `b B k ≡ Nat.fib k [MOD B - 1]` for all `B ≥ 2` and `k`. -/
theorem b_mod_sub_one (B : ℕ) (hB : 2 ≤ B) :
    ∀ k : ℕ, b B k ≡ Nat.fib k [MOD B - 1] := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [b, Nat.ModEq]
  | one => simp [b, Nat.ModEq]
  | more k ih0 ih1 =>
    rw [b, Nat.fib_add_two]
    have hadd : b B (k + 1) + b B k ≡ Nat.fib k + Nat.fib (k + 1) [MOD B - 1] := by
      rw [Nat.add_comm (Nat.fib k)]
      exact ih1.add ih0
    exact (sortDigits_modEq B _ hB).trans hadd

/-! ### Part 5: Carry-induced `1`-injection and small-digit vanishing at record lengths -/

private theorem msb_le_all_digits_of_sorted {B L x : ℕ} (hB : 2 ≤ B)
    (hL : 1 ≤ L) (hx_len : (Nat.digits B x).length = L) (hfix : sortDigits B x = x) :
    ∀ d ∈ Nat.digits B x, x / B ^ (L - 1) ≤ d := by
  have hx_lt : x < B ^ L := lt_pow_of_digits_length_le B L x hB (by omega)
  let ds := (Nat.digits B x).insertionSort (fun a b : ℕ => b ≤ a)
  have hperm : ds.Perm (Nat.digits B x) := List.perm_insertionSort _ _
  have hlen_ds : ds.length = L := by rw [hperm.length_eq, hx_len]
  have hval : Nat.ofDigits B ds = x := hfix
  have hds_lt : ∀ a ∈ ds, a < B := fun a ha =>
    Nat.digits_lt_base hB (hperm.mem_iff.mp ha)
  have hne : ds ≠ [] := by intro h; simp [h] at hlen_ds; omega
  have hp : ds.Pairwise (fun a b : ℕ => b ≤ a) := List.pairwise_insertionSort _ _
  have hsplit := (List.dropLast_append_getLast hne).symm
  have hdrop_len : ds.dropLast.length = L - 1 := by
    rw [List.length_dropLast, hlen_ds]
  have hdrop_lt : Nat.ofDigits B ds.dropLast < B ^ (L - 1) := by
    have hb := Nat.ofDigits_lt_base_pow_length (b := B) (l := ds.dropLast) hB (fun a ha => hds_lt a (by rw [hsplit]; exact List.mem_append_left _ ha))
    rwa [hdrop_len] at hb
  have hdiv : x / B ^ (L - 1) = ds.getLast hne := by
    have hx' : x = Nat.ofDigits B ds.dropLast + B ^ (L - 1) * ds.getLast hne := by
      conv_lhs => rw [← hval, hsplit, Nat.ofDigits_append, hdrop_len, Nat.ofDigits_singleton]
    rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) _),
        Nat.div_eq_of_lt hdrop_lt, Nat.zero_add]
  intro d hd
  rw [hdiv]
  have hmem : d ∈ ds := hperm.mem_iff.mpr hd
  rw [hsplit] at hmem hp
  rcases List.mem_append.mp hmem with hpre | hlast
  · exact (List.pairwise_append.mp hp).2.2 d hpre (ds.getLast hne) (by simp)
  · have : d = ds.getLast hne := by simpa using hlast
    omega

private theorem zero_mem_digits_of_lt_pow_add_prev (B : ℕ) (hB : 2 ≤ B) :
    ∀ L m : ℕ, 1 ≤ L → B ^ L ≤ m → m < B ^ L + B ^ (L - 1) → 0 ∈ Nat.digits B m
  | 0, _, hL, _, _ => by omega
  | 1, m, _, hlo, hhi => by
    simp only [pow_one, Nat.sub_self, pow_zero] at hlo hhi
    have hm : m = B := by omega
    subst hm
    rw [Nat.digits_def' (by omega) (by omega), Nat.mod_self]
    simp
  | k + 2, m, _, hlo, hhi => by
    have hpos : 0 < m := by
      have : 1 ≤ B ^ (k + 2) := Nat.one_le_pow (k + 2) B (by omega)
      omega
    rw [Nat.digits_def' (by omega) hpos]
    apply List.mem_cons_of_mem
    have hlo' : B ^ (k + 1) ≤ m / B := by
      rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]
      exact hlo
    have hhi' : m / B < B ^ (k + 1) + B ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul, ← pow_succ, ← pow_succ]
      exact hhi
    exact zero_mem_digits_of_lt_pow_add_prev B hB (k + 1) (m / B) (by omega) hlo'
      (by simpa using hhi')

private theorem count_one_pos_of_overflow (B L m : ℕ) (hB : 2 ≤ B)
    (hlo : B ^ L ≤ m) (hhi : m < 2 * B ^ L) :
    1 ≤ (Nat.digits B m).count 1 := by
  have hm_lt : m < B ^ (L + 1) := by
    rw [pow_succ']
    have : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right (B ^ L) hB
    omega
  have hlen_le := digits_length_le_of_lt_pow B (L + 1) m hB hm_lt
  have hlen_ge : L + 1 ≤ (Nat.digits B m).length := by
    by_contra! hle
    have := lt_pow_of_digits_length_le B L m hB (by omega)
    omega
  have hlen : (Nat.digits B m).length = L + 1 := by omega
  have hne : Nat.digits B m ≠ [] := by intro h; simp [h] at hlen
  have hsplit := (List.dropLast_append_getLast hne).symm
  have hdrop_len : (Nat.digits B m).dropLast.length = L := by
    rw [List.length_dropLast, hlen]; omega
  have hdrop_lt : Nat.ofDigits B (Nat.digits B m).dropLast < B ^ L := by
    have hb := Nat.ofDigits_lt_base_pow_length (b := B) (l := (Nat.digits B m).dropLast) hB
      (fun d hd => Nat.digits_lt_base hB (by rw [hsplit]; exact List.mem_append_left _ hd))
    rwa [hdrop_len] at hb
  have hm_eq : m = Nat.ofDigits B (Nat.digits B m).dropLast +
      B ^ L * (Nat.digits B m).getLast hne := by
    conv_lhs => rw [← Nat.ofDigits_digits B m, hsplit, Nat.ofDigits_append,
      hdrop_len, Nat.ofDigits_singleton]
  have hlast_eq : (Nat.digits B m).getLast hne = 1 := by
    have hpos : 1 ≤ B ^ L := Nat.one_le_pow L B (by omega)
    have hge1 : 1 ≤ (Nat.digits B m).getLast hne := by
      by_contra! h0
      have : (Nat.digits B m).getLast hne = 0 := by omega
      rw [this, mul_zero, add_zero] at hm_eq
      omega
    have hle1 : (Nat.digits B m).getLast hne ≤ 1 := by
      by_contra! hge2
      have : 2 * B ^ L ≤ B ^ L * (Nat.digits B m).getLast hne := by
        rw [Nat.mul_comm (B ^ L)]
        exact Nat.mul_le_mul_right (B ^ L) hge2
      omega
    omega
  have h1_mem : 1 ∈ Nat.digits B m := by
    rw [← hlast_eq]
    exact List.getLast_mem hne
  exact List.count_pos_iff.mpr h1_mem

/-- Complete structural package proved unconditionally at every record-length transition `k`
for any base `B ≥ 3`:
- exact length alignment `len(x) = len(y) = L`, `1 ≤ L`,
- zero-free sum `(Nat.digits B (x + y)).count 0 = 0`,
- carry-induced `1`-injection `1 ≤ (Nat.digits B z).count 1` and `z / B ^ L = 1`,
- Fibonacci refractory window `∀ t, Nat.fib (t + 2) ≤ B → b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L`,
- child small-digit lower bound `1 ≤ ((Nat.digits B z).filter (fun d => d ≤ (B - 1) / 2)).length`,
- parent small-digit vanishing `((Nat.digits B x).filter (fun d => d ≤ (B - 1) / 2)).length = 0 ∨ ((Nat.digits B y).filter (fun d => d ≤ (B - 1) / 2)).length = 0`. -/
theorem record_transition_package (B k : ℕ) (hB : 3 ≤ B)
    (hrec : ∀ j ≤ k + 1,
      (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) :
    let x := b B k
    let y := b B (k + 1)
    let z := b B (k + 2)
    let L := (Nat.digits B z).length - 1
    1 ≤ L ∧
    (Nat.digits B x).length = L ∧
    (Nat.digits B y).length = L ∧
    (Nat.digits B (x + y)).count 0 = 0 ∧
    1 ≤ (Nat.digits B z).count 1 ∧
    z / B ^ L = 1 ∧
    (∀ t : ℕ, Nat.fib (t + 2) ≤ B → b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L) ∧
    1 ≤ ((Nat.digits B z).filter (fun d => d ≤ (B - 1) / 2)).length ∧
    (((Nat.digits B x).filter (fun d => d ≤ (B - 1) / 2)).length = 0 ∨ ((Nat.digits B y).filter (fun d => d ≤ (B - 1) / 2)).length = 0) := by
  have hB2 : 2 ≤ B := by omega
  intro x y z L
  have h1_len : (Nat.digits B (b B 1)).length = 1 := by
    simp [b, Nat.digits_of_lt B 1 (by decide) hB2]
  have hrec1 : 1 < (Nat.digits B z).length := by
    simpa [h1_len] using hrec 1 (by omega)
  have hL_pos : 1 ≤ L := by omega
  have hz_len : (Nat.digits B z).length = L + 1 := by omega
  have hx_len_le : (Nat.digits B x).length ≤ L := by
    have hlt : (Nat.digits B x).length < (Nat.digits B z).length := hrec k (by omega)
    omega
  have hy_len_le : (Nat.digits B y).length ≤ L := by
    have hlt : (Nat.digits B y).length < (Nat.digits B z).length := hrec (k + 1) (by omega)
    omega
  have hx_lt : x < B ^ L := lt_pow_of_digits_length_le B L x hB2 hx_len_le
  have hy_lt : y < B ^ L := lt_pow_of_digits_length_le B L y hB2 hy_len_le
  have hsum_ge : B ^ L ≤ x + y := by
    by_contra! hlt
    have hz_lt : z < B ^ L := by
      change sortDigits B (y + x) < B ^ L
      rw [Nat.add_comm]
      exact sortDigits_lt_pow B L (x + y) hB2 hlt
    have := digits_length_le_of_lt_pow B L z hB2 hz_lt
    omega
  have hsum_lt_2 : x + y < 2 * B ^ L := by omega
  have hsum_lt_pow : x + y < B ^ (L + 1) := by
    rw [pow_succ']
    have : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right (B ^ L) hB2
    omega
  have hsum_len_le : (Nat.digits B (x + y)).length ≤ L + 1 :=
    digits_length_le_of_lt_pow B (L + 1) (x + y) hB2 hsum_lt_pow
  have hzero_cnt : (Nat.digits B (x + y)).count 0 = 0 := by
    have hdel := sortDigits_length_add_count_zero B (x + y) hB2
    have hz_eq : z = sortDigits B (x + y) := by
      change sortDigits B (y + x) = sortDigits B (x + y)
      rw [Nat.add_comm]
    rw [← hz_eq, hz_len] at hdel
    omega
  have hno0 : 0 ∉ Nat.digits B (x + y) := by
    intro h0
    have := List.count_pos_iff.mpr h0
    omega
  have hsum_strong : B ^ L + B ^ (L - 1) ≤ x + y := by
    by_contra! hlt
    exact hno0 (zero_mem_digits_of_lt_pow_add_prev B hB2 L (x + y) hL_pos hsum_ge hlt)
  have hx_ge : B ^ (L - 1) ≤ x := by omega
  have hy_ge : B ^ (L - 1) ≤ y := by omega
  have hx_len : (Nat.digits B x).length = L := by
    by_contra hne
    have := lt_pow_of_digits_length_le B (L - 1) x hB2 (by omega)
    omega
  have hy_len : (Nat.digits B y).length = L := by
    by_contra hne
    have := lt_pow_of_digits_length_le B (L - 1) y hB2 (by omega)
    omega
  have hz_cnt1 : 1 ≤ (Nat.digits B z).count 1 := by
    have h1 := count_one_pos_of_overflow B L (x + y) hB2 hsum_ge hsum_lt_2
    have hz_eq : z = sortDigits B (x + y) := by
      change sortDigits B (y + x) = sortDigits B (x + y)
      rw [Nat.add_comm]
    rw [hz_eq, sortDigits_count B 1 (x + y) hB2 (by decide)]
    exact h1
  have hz_lt_2 : z < 2 * B ^ L := by
    have hfib3 : Nat.fib 3 = 2 := by decide
    have hcool := fibonacci_cooling_window B L k hB2 hx_lt hy_lt 1 (by rw [hfib3]; omega)
    rw [hfib3] at hcool
    simpa [z, Nat.add_assoc] using hcool
  have hz_ge : B ^ L ≤ z := by
    by_contra! hlt
    have := digits_length_le_of_lt_pow B L z hB2 hlt
    omega
  have hz_msb : z / B ^ L = 1 := by
    have hpos : 0 < B ^ L := pow_pos (by omega) L
    have h1 : 1 ≤ z / B ^ L := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hz_ge)
    have h2 : z / B ^ L < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr hz_lt_2
    omega
  have hcool_all : ∀ t : ℕ, Nat.fib (t + 2) ≤ B → b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L :=
    fibonacci_cooling_window B L k hB2 hx_lt hy_lt
  have hz_small : 1 ≤ ((Nat.digits B z).filter (fun d => d ≤ (B - 1) / 2)).length := by
    have h1_mem : 1 ∈ Nat.digits B z := List.count_pos_iff.mp (by omega)
    have h1_filt : 1 ∈ (Nat.digits B z).filter (fun d => d ≤ (B - 1) / 2) :=
      List.mem_filter.mpr ⟨h1_mem, by simp; omega⟩
    exact List.length_pos_of_mem h1_filt
  -- Parent small-digit vanishing via MSB sum ≥ B
  have hBm_pos : 0 < B ^ (L - 1) := pow_pos (by omega) _
  have hx_eq : x = B ^ (L - 1) * (x / B ^ (L - 1)) + x % B ^ (L - 1) :=
    (Nat.div_add_mod x (B ^ (L - 1))).symm
  have hy_eq : y = B ^ (L - 1) * (y / B ^ (L - 1)) + y % B ^ (L - 1) :=
    (Nat.div_add_mod y (B ^ (L - 1))).symm
  have hx_rem : x % B ^ (L - 1) < B ^ (L - 1) := Nat.mod_lt x hBm_pos
  have hy_rem : y % B ^ (L - 1) < B ^ (L - 1) := Nat.mod_lt y hBm_pos
  have hL_eq : (L - 1) + 1 = L := by omega
  have hmsb_sum : B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) := by
    by_contra! hlt
    have hle : x / B ^ (L - 1) + y / B ^ (L - 1) + 1 ≤ B := by omega
    have hmul : B ^ (L - 1) * (x / B ^ (L - 1) + y / B ^ (L - 1) + 1) ≤ B ^ (L - 1) * B :=
      Nat.mul_le_mul_left (B ^ (L - 1)) hle
    have hpow : B ^ (L - 1) * B = B ^ L := by
      conv_rhs => rw [← hL_eq, pow_succ]
    have hbound : x + y < B ^ L + B ^ (L - 1) := by
      have : x + y = B ^ (L - 1) * (x / B ^ (L - 1) + y / B ^ (L - 1)) +
          x % B ^ (L - 1) + y % B ^ (L - 1) := by
        rw [Nat.mul_add]; omega
      rw [Nat.mul_add, Nat.mul_one, hpow] at hmul
      omega
    omega
  have hvanish : ((Nat.digits B x).filter (fun d => d ≤ (B - 1) / 2)).length = 0 ∨ ((Nat.digits B y).filter (fun d => d ≤ (B - 1) / 2)).length = 0 := by
    by_cases hx_hi : (B - 1) / 2 < x / B ^ (L - 1)
    · left
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd
      have hle := msb_le_all_digits_of_sorted hB2 hL_pos hx_len (term_fixed B hB2 k) d hd
      simp only [decide_eq_true_eq, not_le]
      omega
    · right
      have hy_hi : (B - 1) / 2 < y / B ^ (L - 1) := by omega
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d hd
      have hle := msb_le_all_digits_of_sorted hB2 hL_pos hy_len (term_fixed B hB2 (k + 1)) d hd
      simp only [decide_eq_true_eq, not_le]
      omega
  exact ⟨hL_pos, hx_len, hy_len, hzero_cnt, hz_cnt1, hz_msb, hcool_all, hz_small, hvanish⟩

/-! ### Part 6: Pigeonhole eventual periodicity and main reduction -/

private theorem repeat_tail (B i j : ℕ) (hi : b B i = b B j)
    (hi' : b B (i + 1) = b B (j + 1)) (t : ℕ) : b B (i + t) = b B (j + t) := by
  induction t using Nat.twoStepInduction with
  | zero => simpa using hi
  | one => exact hi'
  | more t ht ht' =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, b, b, ht]
    rw [Nat.add_assoc, Nat.add_assoc, ht']

private theorem periodic_of_bounded (B M : ℕ) (hbound : ∀ k, b B k < M) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b B (k + p) = b B k := by
  let pair : Fin (M * M + 1) → Fin M × Fin M :=
    fun i => (⟨b B i.val, hbound i.val⟩, ⟨b B (i.val + 1), hbound (i.val + 1)⟩)
  have hcard : Fintype.card (Fin M × Fin M) < Fintype.card (Fin (M * M + 1)) := by
    simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hcard
  have extract (u v : Fin (M * M + 1)) (huv : u < v) (huv_eq : pair u = pair v) :
      ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b B (k + p) = b B k := by
    have h0 : b B u.val = b B v.val := congrArg (fun p => p.1.val) huv_eq
    have h1 : b B (u.val + 1) = b B (v.val + 1) := congrArg (fun p => p.2.val) huv_eq
    have huv' : u.val < v.val := huv
    refine ⟨v.val - u.val, by omega, u.val, ?_⟩
    intro k hk
    have hh := repeat_tail B u.val v.val h0 h1 (k - u.val)
    rw [show u.val + (k - u.val) = k by omega,
        show v.val + (k - u.val) = k + (v.val - u.val) by omega] at hh
    exact hh.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact extract i j hlt heq
  · exact extract j i hgt heq.symm

/-- Older-parent small-digit persistence above threshold: for every base `B ≥ 3`, there exists
a threshold `L₁` such that at any record-length transition `k` achieving length `> L₁`
(equipped with the proved zero-free sum, carry-induced `1`-injection, Fibonacci cooling
window, and Pisano congruence), the older parent `b B k` retains at least one small digit
`≤ (B - 1) / 2`. -/
def H1 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ L₁ : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  L₁ < (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length →
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let z := OMA.S_oeis_a237671.b B (k + 2)
  let L := (Nat.digits B z).length - 1
  (Nat.digits B (x + y)).count 0 = 0 →
  1 ≤ (Nat.digits B z).count 1 →
  (∀ t : ℕ, Nat.fib (t + 2) ≤ B →
    OMA.S_oeis_a237671.b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L) →
  x ≡ Nat.fib k [MOD B - 1] →
  1 ≤ ((Nat.digits B x).filter (fun d => d ≤ (B - 1) / 2)).length

/-- Newer-parent small-digit persistence above threshold: for every base `B ≥ 3`, there exists
a threshold `L₂` such that at any record-length transition `k` achieving length `> L₂`
(equipped with the proved zero-free sum, carry-induced `1`-injection, Fibonacci cooling
window, and Pisano congruence), the newer parent `b B (k + 1)` retains at least one small
digit `≤ (B - 1) / 2`. -/
def H2 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ L₂ : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  L₂ < (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length →
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let z := OMA.S_oeis_a237671.b B (k + 2)
  let L := (Nat.digits B z).length - 1
  (Nat.digits B (x + y)).count 0 = 0 →
  1 ≤ (Nat.digits B z).count 1 →
  (∀ t : ℕ, Nat.fib (t + 2) ≤ B →
    OMA.S_oeis_a237671.b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L) →
  y ≡ Nat.fib (k + 1) [MOD B - 1] →
  1 ≤ ((Nat.digits B y).filter (fun d => d ≤ (B - 1) / 2)).length

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237671.main := by
  intro h1 h2 B hB
  by_cases hB2 : B = 2
  · subst hB2
    have a : b 2 1 = b 2 2 := by decide
    have a' : b 2 (1 + 1) = b 2 (2 + 1) := by decide
    refine ⟨1, by decide, 1, ?_⟩
    intro k hk
    have h := repeat_tail 2 1 2 a a' (k - 1)
    rwa [show 1 + (k - 1) = k by omega, show 2 + (k - 1) = k + 1 by omega, eq_comm] at h
  have h3 : 3 ≤ B := by omega
  obtain ⟨L₁, hL₁⟩ := h1 B h3
  obtain ⟨L₂, hL₂⟩ := h2 B h3
  let M := max (max L₁ L₂) 1
  have hbound : ∀ n : ℕ, b B n < B ^ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 =>
        simp only [b]
        exact pow_pos (by omega) _
      | 1 =>
        simp only [b]
        have h1lt : 1 < B ^ 1 := by simp; omega
        exact lt_of_lt_of_le h1lt (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      | k + 2 =>
        by_contra! hge
        have hlt_prev : ∀ j ≤ k + 1, b B j < B ^ M := fun j hj => ih j (by omega)
        have hlen_gt : M < (Nat.digits B (b B (k + 2))).length := by
          by_contra! hle
          have := lt_pow_of_digits_length_le B M (b B (k + 2)) hB hle
          omega
        have hrec : ∀ j ≤ k + 1,
            (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length := by
          intro j hj
          have hle := digits_length_le_of_lt_pow B M (b B j) hB (hlt_prev j hj)
          omega
        obtain ⟨_, _, _, hzero, hcnt1, _, hcool, _, hvanish⟩ :=
          record_transition_package B k h3 hrec
        have hgt1 : L₁ < (Nat.digits B (b B (k + 2))).length :=
          lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlen_gt
        have hgt2 : L₂ < (Nat.digits B (b B (k + 2))).length :=
          lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlen_gt
        have hsmx := hL₁ k hrec hgt1 hzero hcnt1 hcool (b_mod_sub_one B hB k)
        have hsmy := hL₂ k hrec hgt2 hzero hcnt1 hcool (b_mod_sub_one B hB (k + 1))
        rcases hvanish with hx0 | hy0 <;> omega
  exact periodic_of_bounded B (B ^ M) hbound

end OMA.R_oeis_a237671_R5
