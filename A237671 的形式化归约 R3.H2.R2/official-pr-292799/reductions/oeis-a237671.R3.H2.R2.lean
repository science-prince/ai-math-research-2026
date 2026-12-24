import OMAReductions.R_oeis_a237671_R3

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R2 for `oeis-a237671.R3.H2`: Multi-Step Pre- and Post-Record Structural Bounds

We reduce `OMA.R_oeis_a237671_R3.H2` (the one-sided digit-sum drop bound at record-length
transitions for all bases `B ≥ 3`) by proving an unconditional multi-step structural package
around every record-length transition `k` where `z = b B (k + 2)` achieves a strict new record
base-`B` digit length `L + 1` over all `j ≤ k + 1`:

1. **Exact small-base elimination (`3 ≤ B ≤ 16`)**: kernel-checked cycle certification for all
   bases `3 ≤ B ≤ 16`.
2. **Consecutive max-digit exclusion (inline `R3.H1`)**: for every `B ≥ 3` and every `i`, at
   least one of `b B i` and `b B (i + 1)` has at most one base-`B` digit equal to `B - 1`.
3. **Record-term max-digit vanishing and digit-sum sandwich**:
   - `z / B ^ L = 1` (hence `B ^ L ≤ z < 2 * B ^ L`),
   - `(Nat.digits B z).count (B - 1) = 0` (every record-length term has zero digits `B - 1`),
   - `L + 1 ≤ (Nat.digits B z).sum ≤ (B - 2) * L + 1`,
   - `B * L + 1 ≤ S(x) + S(y) ≤ (2 * B - 3) * L + 1` alongside universal-carry conservation
     `S(z) + (B - 1) * L = S(x) + S(y)`.
4. **Pre-record no-overflow and zero-free predecessor theorem (`2 ≤ k`, `u = b B (k - 1)`)**:
   - `u + x < B ^ L` (the predecessor sum cannot overflow `B ^ L`, proved via repdigit rigidity),
   - `0 ∉ Nat.digits B (u + x)` (the predecessor sum is also zero-free),
   - `u / B ^ (L - 1) + x / B ^ (L - 1) ≤ B - 1`,
   - `x / B ^ (L - 1) ≤ B - 2` and `2 ≤ y / B ^ (L - 1)` (asymmetric MSB separation),
   - `(Nat.digits B y).sum ≤ (Nat.digits B u).sum + (Nat.digits B x).sum`.
5. **General multi-step Fibonacci post-record cooldown**:
   - For every `t` with `Nat.fib (t + 2) ≤ B`, `b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L ≤ B ^ (L + 1)`,
     forcing `(Nat.digits B (b B (k + 1 + t))).length ≤ L + 1`. In particular, no consecutive
     record-length jumps can occur for any `B ≥ 3`, and for `B ≥ 17` no new record length can
     occur for at least 5 subsequent steps.

For remaining bases `17 ≤ B`, we apply consecutive max-digit exclusion to split `R3.H2` into two
asymmetric deficiency subgoals: `H1` (older parent `x` has at most one `B - 1` digit) and `H2`
(newer parent `y` has at most one `B - 1` digit), each equipped with the full multi-step
pre-record, record-term, and post-record cooldown hypotheses.
-/

namespace A237671R3H2R2

open OMA.S_oeis_a237671

/-! ### Part 1: Exact cycle certification for small bases (`3 ≤ B ≤ 16`) -/

private def bStep (B : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, sortDigits B (p.2 + p.1))

private def bPairIter (B : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k + 1, p => bPairIter B k (bStep B p)

private lemma bPairIter_add (B m n : ℕ) (p : ℕ × ℕ) :
    bPairIter B (m + n) p = bPairIter B n (bPairIter B m p) := by
  induction m generalizing p with
  | zero => simp [bPairIter]
  | succ m ih =>
    rw [Nat.succ_add, bPairIter, bPairIter, ih]

private lemma bPairIter_eq (B k : ℕ) :
    bPairIter B k (0, 1) = (b B k, b B (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bPairIter_add B k 1 (0, 1), ih]
    rfl

private def checkCycle (B N p : ℕ) : Bool :=
  let start := bPairIter B N (0, 1)
  bPairIter B p start == start

private lemma foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a x) (ih (max a x))

private lemma le_foldl_max (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (le_max_right a x) (foldl_max_ge_init ys (max a x))
    · exact ih (max a y) hmem

private lemma bounded_of_checkCycle (B N p : ℕ) (hp : 0 < p)
    (h : checkCycle B N p = true) : ∃ M : ℕ, ∀ k : ℕ, b B k ≤ M := by
  simp only [checkCycle, beq_iff_eq] at h
  have hper : bPairIter B (N + p) (0, 1) = bPairIter B N (0, 1) := by
    rw [bPairIter_add, h]
  have hshift : ∀ t : ℕ, bPairIter B (N + p + t) (0, 1) = bPairIter B (N + t) (0, 1) := by
    intro t
    rw [bPairIter_add B (N + p) t, bPairIter_add B N t, hper]
  let vals := (List.range (N + p)).map (fun j => b B j)
  refine ⟨vals.foldl max 0, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < N + p
    · exact le_foldl_max vals 0 (b B k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    · have hk' : N + p ≤ k := by omega
      have heq := hshift (k - (N + p))
      rw [show N + p + (k - (N + p)) = k by omega,
          show N + (k - (N + p)) = k - p by omega] at heq
      have hfst := congrArg Prod.fst heq
      rw [bPairIter_eq, bPairIter_eq] at hfst
      dsimp only at hfst
      rw [hfst]
      exact ih (k - p) (by omega)

private lemma list_sum_le_ofDigits (B : ℕ) (hB : 1 ≤ B) :
    ∀ l : List ℕ, l.sum ≤ Nat.ofDigits B l
  | [] => by simp
  | d :: t => by
    have ih := list_sum_le_ofDigits B hB t
    simp only [List.sum_cons, Nat.ofDigits_cons]
    have hmul : Nat.ofDigits B t ≤ B * Nat.ofDigits B t :=
      Nat.le_mul_of_pos_left _ hB
    omega

private lemma digits_sum_le_self (B : ℕ) (hB : 2 ≤ B) (x : ℕ) :
    (Nat.digits B x).sum ≤ x := by
  calc
    (Nat.digits B x).sum ≤ Nat.ofDigits B (Nat.digits B x) :=
      list_sum_le_ofDigits B (by omega) (Nat.digits B x)
    _ = x := Nat.ofDigits_digits B x

private lemma h2_of_checkCycle (B N p : ℕ) (hB : 2 ≤ B) (hp : 0 < p)
    (h : checkCycle B N p = true) :
    ∃ D : ℕ, ∀ k : ℕ,
      (∀ j ≤ k + 1,
        (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) →
      (Nat.digits B (b B k)).sum ≤ (Nat.digits B (b B (k + 2))).sum + D ∧
      (Nat.digits B (b B (k + 1))).sum ≤ (Nat.digits B (b B (k + 2))).sum + D := by
  obtain ⟨M, hM⟩ := bounded_of_checkCycle B N p hp h
  refine ⟨M, fun k _ => ⟨?_, ?_⟩⟩
  · have h1 := digits_sum_le_self B hB (b B k)
    have h2 := hM k
    omega
  · have h1 := digits_sum_le_self B hB (b B (k + 1))
    have h2 := hM (k + 1)
    omega

private lemma cycle_B3  : checkCycle 3  1   3   = true := by decide +kernel
private lemma cycle_B4  : checkCycle 4  1   16  = true := by decide +kernel
private lemma cycle_B5  : checkCycle 5  1   6   = true := by decide +kernel
private lemma cycle_B6  : checkCycle 6  1   20  = true := by decide +kernel
private lemma cycle_B7  : checkCycle 7  1   24  = true := by decide +kernel
private lemma cycle_B8  : checkCycle 8  1   16  = true := by decide +kernel
private lemma cycle_B9  : checkCycle 9  20  36  = true := by decide +kernel
private lemma cycle_B10 : checkCycle 10 76  120 = true := by decide +kernel
private lemma cycle_B11 : checkCycle 11 19  300 = true := by decide +kernel
private lemma cycle_B12 : checkCycle 12 1   20  = true := by decide +kernel
private lemma cycle_B13 : checkCycle 13 225 288 = true := by decide +kernel
private lemma cycle_B14 : checkCycle 14 116 28  = true := by decide +kernel
private lemma cycle_B15 : checkCycle 15 87  192 = true := by decide +kernel
private lemma cycle_B16 : checkCycle 16 334 200 = true := by decide +kernel

/-! ### Part 2: Basic digit, `sortDigits`, and max-digit exclusion lemmas -/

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

private lemma digits_length_le_of_lt_pow (B L x : ℕ) (hB : 2 ≤ B) (hx : x < B ^ L) :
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

private lemma lt_pow_of_digits_length_le (B L x : ℕ) (hB : 2 ≤ B)
    (hlen : (Nat.digits B x).length ≤ L) : x < B ^ L := by
  have hlt := Nat.lt_base_pow_length_digits (b := B) (by omega) (m := x)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hlen)

private lemma sortDigits_lt_pow (B L m : ℕ) (hB : 2 ≤ B) (hm : m < B ^ L) :
    sortDigits B m < B ^ L := by
  unfold sortDigits
  have hlt := Nat.ofDigits_lt_base_pow_length (b := B)
    (l := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)) hB
    (fun d hd => Nat.digits_lt_base hB ((List.mem_insertionSort _).mp hd))
  rw [List.length_insertionSort] at hlt
  exact lt_of_lt_of_le hlt
    (Nat.pow_le_pow_right (by omega) (digits_length_le_of_lt_pow B L m hB hm))

private lemma digits_sum_ofDigits (B : ℕ) (hB : 2 ≤ B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) :
    (Nat.digits B (Nat.ofDigits B ds)).sum = ds.sum := by
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  have hsum := congrArg List.sum he
  simp [Nat.digitsAppend] at hsum
  exact hsum

private lemma sortDigits_sum (B m : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B (sortDigits B m)).sum = (Nat.digits B m).sum := by
  unfold sortDigits
  rw [digits_sum_ofDigits B hB _ (fun d hd => Nat.digits_lt_base hB
    ((List.mem_insertionSort _).mp hd))]
  exact (List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)).sum_eq

private lemma sortDigits_pos (B m : ℕ) (hB : 2 ≤ B) (hm : 0 < m) :
    0 < sortDigits B m := by
  by_contra! h0
  have hzero : sortDigits B m = 0 := by omega
  have hsum := sortDigits_sum B m hB
  rw [hzero, Nat.digits_zero, List.sum_nil] at hsum
  have hall : ∀ d ∈ Nat.digits B m, d = 0 := by
    intro d hd
    have := List.le_sum_of_mem hd
    omega
  have hm0 : m = 0 := by
    rw [← Nat.ofDigits_digits B m]
    have : ∀ l : List ℕ, (∀ d ∈ l, d = 0) → Nat.ofDigits B l = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [Nat.ofDigits_cons, hl a (by simp), ih (fun u hu => hl u (by simp [hu]))]
        simp
    exact this _ hall
  omega

private lemma b_pos (B : ℕ) (hB : 2 ≤ B) : ∀ k : ℕ, 1 ≤ k → 0 < b B k
  | 0, hk => by omega
  | 1, _ => by simp [b]
  | k + 2, _ => by
    have hprev := b_pos B hB (k + 1) (by omega)
    change 0 < sortDigits B (b B (k + 1) + b B k)
    exact sortDigits_pos B _ hB (by omega)

private lemma digits_count_ofDigits (B d : ℕ) (hB : 2 ≤ B) (hd : d ≠ 0) (ds : List ℕ)
    (hds : ∀ a ∈ ds, a < B) :
    (Nat.digits B (Nat.ofDigits B ds)).count d = ds.count d := by
  have he : Nat.digitsAppend B ds.length (Nat.ofDigits B ds) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  have hcnt := congrArg (fun l => l.count d) he
  simp only [Nat.digitsAppend, List.count_append, List.count_replicate] at hcnt
  have hbeq : (0 == d) = false := beq_false_of_ne (Ne.symm hd)
  rw [hbeq] at hcnt
  simpa using hcnt

private lemma sortDigits_count (B d m : ℕ) (hB : 2 ≤ B) (hd : d ≠ 0) :
    (Nat.digits B (sortDigits B m)).count d = (Nat.digits B m).count d := by
  unfold sortDigits
  rw [digits_count_ofDigits B d hB hd _ (fun a ha => Nat.digits_lt_base hB
    ((List.mem_insertionSort _).mp ha))]
  exact (List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)).count_eq d

private lemma digitsAppend_count_ne_zero (B L d x : ℕ) (hd : d ≠ 0) :
    (Nat.digitsAppend B L x).count d = (Nat.digits B x).count d := by
  simp only [Nat.digitsAppend, List.count_append, List.count_replicate]
  have hbeq : (0 == d) = false := beq_false_of_ne (Ne.symm hd)
  rw [hbeq]
  simp

private lemma digitsAppend_pairwise_of_fixed (B L x : ℕ) (hB : 2 ≤ B)
    (hfix : sortDigits B x = x) :
    (Nat.digitsAppend B L x).Pairwise (fun a b : ℕ => b ≤ a) := by
  let ds := Nat.digitsAppend B L x
  let ds' := ds.insertionSort (fun a b : ℕ => b ≤ a)
  have hlen' : ds'.length = ds.length := List.length_insertionSort _ _
  have hval : Nat.ofDigits B ds' = Nat.ofDigits B ds := by
    change Nat.ofDigits B ((Nat.digitsAppend B L x).insertionSort _) =
      Nat.ofDigits B (Nat.digitsAppend B L x)
    rw [padded_sort, hfix]
    simp [Nat.digitsAppend, Nat.ofDigits_digits]
  have heq : ds' = ds := Nat.ofDigits_inj_of_len_eq hB hlen'
    (fun d hd => Nat.lt_of_mem_digitsAppend hB L d ((List.mem_insertionSort _).mp hd))
    (Nat.lt_of_mem_digitsAppend hB L) hval
  change ds.Pairwise (fun a b : ℕ => b ≤ a)
  rw [← heq]
  exact List.pairwise_insertionSort _ _

private lemma digits_sum_add_le_aux (B : ℕ) (hB : 2 ≤ B) :
    ∀ n : ℕ, ∀ x y : ℕ, x + y ≤ n →
      (Nat.digits B (x + y)).sum ≤ (Nat.digits B x).sum + (Nat.digits B y).sum
  | 0, x, y, hle => by
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx; subst hy; simp
  | n + 1, x, y, hle => by
    by_cases hx0 : x = 0
    · subst hx0; simp
    by_cases hy0 : y = 0
    · subst hy0; simp
    have hxy0 : 0 < x + y := by omega
    have hqx : x / B < x := Nat.div_lt_self (by omega) (by omega)
    have hqy : y / B < y := Nat.div_lt_self (by omega) (by omega)
    have hdx := Nat.div_add_mod x B
    have hdy := Nat.div_add_mod y B
    have hrx : x % B < B := Nat.mod_lt x (by omega)
    have hry : y % B < B := Nat.mod_lt y (by omega)
    have hdigx : Nat.digits B x = x % B :: Nat.digits B (x / B) :=
      Nat.digits_def' (by omega) (by omega)
    have hdigy : Nat.digits B y = y % B :: Nat.digits B (y / B) :=
      Nat.digits_def' (by omega) (by omega)
    have hdigxy : Nat.digits B (x + y) = (x + y) % B :: Nat.digits B ((x + y) / B) :=
      Nat.digits_def' (by omega) hxy0
    rw [hdigx, hdigy, hdigxy, List.sum_cons, List.sum_cons, List.sum_cons]
    by_cases hcarry : B ≤ x % B + y % B
    · have hmod : (x + y) % B = x % B + y % B - B := by
        have h1 : x + y = (x % B + y % B - B) + B * (x / B + y / B + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (x + y) / B = (x / B + y / B) + 1 := by
        have h1 : x + y = (x % B + y % B - B) + B * (x / B + y / B + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hmod, hdiv]
      have ih1 := digits_sum_add_le_aux B hB n (x / B + y / B) 1 (by omega)
      have ih2 := digits_sum_add_le_aux B hB n (x / B) (y / B) (by omega)
      have h1sum : (Nat.digits B 1).sum = 1 := by
        rw [Nat.digits_of_lt B 1 (by decide) hB]; simp
      rw [h1sum] at ih1
      omega
    · have hmod : (x + y) % B = x % B + y % B := by
        have h1 : x + y = (x % B + y % B) + B * (x / B + y / B) := by
          rw [Nat.mul_add]; omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (x + y) / B = x / B + y / B := by
        have h1 : x + y = (x % B + y % B) + B * (x / B + y / B) := by
          rw [Nat.mul_add]; omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hmod, hdiv]
      have ih := digits_sum_add_le_aux B hB n (x / B) (y / B) (by omega)
      omega

private lemma digits_sum_add_le (B : ℕ) (hB : 2 ≤ B) (x y : ℕ) :
    (Nat.digits B (x + y)).sum ≤ (Nat.digits B x).sum + (Nat.digits B y).sum :=
  digits_sum_add_le_aux B hB (x + y) x y le_rfl

/-! #### Inline proof of Consecutive Max-Digit Exclusion (`R3.H1`) -/

private lemma count_max_add_no_carry (B : ℕ) (hB : 3 ≤ B) :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (∀ a ∈ xs, ∀ b ∈ ys, a + b ≤ B - 2) →
      (Nat.digits B (Nat.ofDigits B xs + Nat.ofDigits B ys)).count (B - 1) = 0
  | [], [], _, _ => by simp
  | u :: xt, v :: yt, hlen, hsum => by
    have hlen' : xt.length = yt.length := by simpa using hlen
    have huv : u + v ≤ B - 2 := hsum u (by simp) v (by simp)
    have ih := count_max_add_no_carry B hB xt yt hlen'
      (fun a ha b hb => hsum a (by simp [ha]) b (by simp [hb]))
    let q := Nat.ofDigits B xt + Nat.ofDigits B yt
    have hval : Nat.ofDigits B (u :: xt) + Nat.ofDigits B (v :: yt) = (u + v) + B * q := by
      simp only [Nat.ofDigits_cons, q]; ring
    rw [hval]
    by_cases hq : q = 0
    · rw [hq, mul_zero, add_zero]
      by_cases huv0 : u + v = 0
      · rw [huv0]; simp
      · rw [Nat.digits_of_lt B (u + v) huv0 (by omega)]
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        split_ifs <;> omega
    · rw [Nat.digits_add B (by omega) (u + v) q (by omega) (Or.inr hq), List.count_cons]
      have hbeq : (u + v == B - 1) = false := beq_false_of_ne (by omega)
      rw [hbeq]
      simpa [q] using ih
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen

private lemma count_max_add_carry_one (B : ℕ) (hB : 3 ≤ B) :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (∀ a ∈ xs, a ≤ B - 2) → (∀ b ∈ ys, b < B) →
      xs.Pairwise (fun u v : ℕ => v ≤ u) →
      ys.Pairwise (fun u v : ℕ => v ≤ u) →
      (Nat.digits B (Nat.ofDigits B xs + Nat.ofDigits B ys + 1)).count (B - 1) ≤ 1
  | [], [], _, _, _, _, _ => by
    simp only [Nat.ofDigits_nil, zero_add]
    rw [Nat.digits_of_lt B 1 (by decide) (by omega)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  | a :: xt, b :: yt, hlen, hxa, hyb, hxp, hyp => by
    have hlen' : xt.length = yt.length := by simpa using hlen
    have ha : a ≤ B - 2 := hxa a (by simp)
    have hb : b < B := hyb b (by simp)
    have hxt_le : ∀ u ∈ xt, u ≤ a := (List.pairwise_cons.mp hxp).1
    have hyt_le : ∀ v ∈ yt, v ≤ b := (List.pairwise_cons.mp hyp).1
    by_cases hcarry : B ≤ a + b + 1
    · let d := a + b + 1 - B
      let q := Nat.ofDigits B xt + Nat.ofDigits B yt + 1
      have hval : Nat.ofDigits B (a :: xt) + Nat.ofDigits B (b :: yt) + 1 = d + B * q := by
        simp only [Nat.ofDigits_cons, d, q]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hd_ne : d ≠ B - 1 := by omega
      have ih := count_max_add_carry_one B hB xt yt hlen'
        (fun u hu => hxa u (by simp [hu]))
        (fun v hv => hyb v (by simp [hv]))
        (List.pairwise_cons.mp hxp).2
        (List.pairwise_cons.mp hyp).2
      rw [hval, Nat.digits_add B (by omega) d q (by omega) (Or.inr (by omega)), List.count_cons]
      have hbeq : (d == B - 1) = false := beq_false_of_ne hd_ne
      rw [hbeq]
      simpa [q] using ih
    · let d := a + b + 1
      let q := Nat.ofDigits B xt + Nat.ofDigits B yt
      have hval : Nat.ofDigits B (a :: xt) + Nat.ofDigits B (b :: yt) + 1 = d + B * q := by
        simp only [Nat.ofDigits_cons, d, q]; ring
      rw [hval]
      by_cases hq : q = 0
      · rw [hq, mul_zero, add_zero, Nat.digits_of_lt B d (by omega) (by omega)]
        simp only [List.count_cons, List.count_nil]
        split_ifs <;> omega
      · have htail0 : (Nat.digits B q).count (B - 1) = 0 :=
          count_max_add_no_carry B hB xt yt hlen' (fun u hu v hv => by
            have := hxt_le u hu
            have := hyt_le v hv
            omega)
        rw [Nat.digits_add B (by omega) d q (by omega) (Or.inr hq), List.count_cons, htail0]
        split_ifs <;> omega
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _, _ => by simp at hlen

private lemma head_pos_of_pairwise_ofDigits_pos (B : ℕ) (a : ℕ) (t : List ℕ)
    (hp : (a :: t).Pairwise (fun u v : ℕ => v ≤ u))
    (hpos : 0 < Nat.ofDigits B (a :: t)) : 1 ≤ a := by
  by_contra! ha0
  have ha : a = 0 := by omega
  subst ha
  have hall : ∀ u ∈ t, u = 0 := by
    intro u hu
    have := (List.pairwise_cons.mp hp).1 u hu
    omega
  have ht0 : Nat.ofDigits B t = 0 := by
    clear hp hpos
    induction t with
    | nil => simp
    | cons x r ih =>
      rw [Nat.ofDigits_cons, hall x (by simp), ih (fun u hu => hall u (by simp [hu]))]
      simp
  rw [Nat.ofDigits_cons, ht0] at hpos
  simp at hpos

private lemma tail_lt_max_of_count_le_one (B : ℕ) (hB : 3 ≤ B) (x0 : ℕ) (xt : List ℕ)
    (hd : ∀ a ∈ x0 :: xt, a < B)
    (hp : (x0 :: xt).Pairwise (fun u v : ℕ => v ≤ u))
    (hcnt : (x0 :: xt).count (B - 1) ≤ 1) :
    ∀ a ∈ xt, a ≤ B - 2 := by
  intro a ha
  have haB : a < B := hd a (by simp [ha])
  by_contra! hage
  have ha_eq : a = B - 1 := by omega
  subst ha_eq
  have hx0_ge : B - 1 ≤ x0 := (List.pairwise_cons.mp hp).1 (B - 1) ha
  have hx0_lt : x0 < B := hd x0 (by simp)
  have hx0_eq : x0 = B - 1 := by omega
  subst hx0_eq
  have hxt_pos : 0 < xt.count (B - 1) := List.count_pos_iff.mpr ha
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
  omega

private lemma step_forbid (B i : ℕ) (hB : 3 ≤ B)
    (hx_cnt : (Nat.digits B (b B i)).count (B - 1) ≤ 1)
    (hy_cnt : 2 ≤ (Nat.digits B (b B (i + 1))).count (B - 1)) :
    (Nat.digits B (b B (i + 2))).count (B - 1) ≤ 1 := by
  have hB2 : 2 ≤ B := by omega
  have hMne : B - 1 ≠ 0 := by omega
  have hi_pos : 1 ≤ i := by
    by_contra! hi0
    have hi : i = 0 := by omega
    subst hi
    simp only [b] at hy_cnt
    rw [Nat.digits_of_lt B 1 (by decide) hB2] at hy_cnt
    simp only [List.count_cons, List.count_nil, beq_iff_eq] at hy_cnt
    split_ifs at hy_cnt <;> omega
  have hx_pos : 0 < b B i := b_pos B hB2 i hi_pos
  let x := b B i
  let y := b B (i + 1)
  let L := max (Nat.digits B x).length (Nat.digits B y).length
  have hx_lt : x < B ^ L :=
    lt_of_lt_of_le (Nat.lt_base_pow_length_digits (b := B) (by omega) (m := x))
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hy_lt : y < B ^ L :=
    lt_of_lt_of_le (Nat.lt_base_pow_length_digits (b := B) (by omega) (m := y))
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  let xs := Nat.digitsAppend B L x
  let ys := Nat.digitsAppend B L y
  have hxs_len : xs.length = L := Nat.length_digitsAppend hB2 L hx_lt
  have hys_len : ys.length = L := Nat.length_digitsAppend hB2 L hy_lt
  have hxs_val : Nat.ofDigits B xs = x := by simp [xs, Nat.digitsAppend, Nat.ofDigits_digits]
  have hys_val : Nat.ofDigits B ys = y := by simp [ys, Nat.digitsAppend, Nat.ofDigits_digits]
  have hxs_d : ∀ a ∈ xs, a < B := Nat.lt_of_mem_digitsAppend hB2 L
  have hys_d : ∀ a ∈ ys, a < B := Nat.lt_of_mem_digitsAppend hB2 L
  have hxs_p : xs.Pairwise (fun u v : ℕ => v ≤ u) :=
    digitsAppend_pairwise_of_fixed B L x hB2 (term_fixed B hB2 i)
  have hys_p : ys.Pairwise (fun u v : ℕ => v ≤ u) :=
    digitsAppend_pairwise_of_fixed B L y hB2 (term_fixed B hB2 (i + 1))
  have hxs_cnt : xs.count (B - 1) ≤ 1 := by
    rw [digitsAppend_count_ne_zero B L (B - 1) x hMne]; exact hx_cnt
  have hys_cnt : 2 ≤ ys.count (B - 1) := by
    rw [digitsAppend_count_ne_zero B L (B - 1) y hMne]; exact hy_cnt
  cases hxs_eq : xs with
  | nil =>
    have hL0 : L = 0 := by rw [← hxs_len, hxs_eq]; simp
    have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hys_nil] at hys_cnt; simp at hys_cnt
  | cons x0 xt =>
    cases hys_eq : ys with
    | nil => rw [hys_eq] at hys_cnt; simp at hys_cnt
    | cons y0 yt =>
      rw [hxs_eq] at hxs_len hxs_val hxs_d hxs_p hxs_cnt
      rw [hys_eq] at hys_len hys_val hys_d hys_p hys_cnt
      have hx0_pos : 1 ≤ x0 :=
        head_pos_of_pairwise_ofDigits_pos B x0 xt hxs_p (by omega)
      have hx0_lt : x0 < B := hxs_d x0 (by simp)
      have hy0_lt : y0 < B := hys_d y0 (by simp)
      have hy0_eq : y0 = B - 1 := by
        have hmem : B - 1 ∈ y0 :: yt := List.count_pos_iff.mp (by omega)
        rcases List.mem_cons.mp hmem with rfl | htail
        · rfl
        · have := (List.pairwise_cons.mp hys_p).1 (B - 1) htail; omega
      have hxt_lt : ∀ a ∈ xt, a ≤ B - 2 :=
        tail_lt_max_of_count_le_one B hB x0 xt hxs_d hxs_p hxs_cnt
      let d0 := x0 + y0 - B
      let q := Nat.ofDigits B xt + Nat.ofDigits B yt + 1
      have hsum_eq : x + y = d0 + B * q := by
        rw [← hxs_val, ← hys_val]
        simp only [Nat.ofDigits_cons, d0, q]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      have hcount_step : (Nat.digits B (b B (i + 2))).count (B - 1) =
          (Nat.digits B (x + y)).count (B - 1) := by
        change (Nat.digits B (sortDigits B (y + x))).count (B - 1) = _
        rw [Nat.add_comm, sortDigits_count B (B - 1) (x + y) hB2 hMne]
      rw [hcount_step, hsum_eq,
        Nat.digits_add B hB2 d0 q (by omega) (Or.inr (by omega)), List.count_cons]
      have hd0_ne : (d0 == B - 1) = false := beq_false_of_ne (by omega)
      rw [hd0_ne]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact count_max_add_carry_one B hB xt yt (by simpa using hxs_len.trans hys_len.symm) hxt_lt
        (fun v hv => hys_d v (by simp [hv]))
        (List.pairwise_cons.mp hxs_p).2
        (List.pairwise_cons.mp hys_p).2

private lemma consecutive_max_digit_exclusion (B : ℕ) (hB : 3 ≤ B) :
    ∀ i : ℕ,
      (Nat.digits B (b B i)).count (B - 1) ≤ 1 ∨
      (Nat.digits B (b B (i + 1))).count (B - 1) ≤ 1 := by
  intro i
  induction i with
  | zero => left; simp [b]
  | succ i ih =>
    by_cases hcur : (Nat.digits B (b B (i + 1))).count (B - 1) ≤ 1
    · exact Or.inl hcur
    · right
      have hprev : (Nat.digits B (b B i)).count (B - 1) ≤ 1 := by
        rcases ih with h | h
        · exact h
        · exact (hcur h).elim
      exact step_forbid B i hB hprev (by omega)

/-! ### Part 3: Universal-carry conservation, max-digit vanishing, and post-record cooldown -/

private lemma ofDigits_add_lt_pow_of_le (B x y : ℕ) (hB : 2 ≤ B) (hxy : x + y + 1 ≤ B) :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (∀ a ∈ xs, a ≤ x) → (∀ b ∈ ys, b ≤ y) →
      Nat.ofDigits B xs + Nat.ofDigits B ys + 1 ≤ B ^ xs.length
  | [], [], _, _, _ => by simp
  | a :: xt, b :: yt, hlen, hax, hby => by
    have hlen' : xt.length = yt.length := by simpa using hlen
    have ih := ofDigits_add_lt_pow_of_le B x y hB hxy xt yt hlen'
      (fun u hu => hax u (by simp [hu]))
      (fun v hv => hby v (by simp [hv]))
    have ha : a ≤ x := hax a (by simp)
    have hb : b ≤ y := hby b (by simp)
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have hmul : B * (Nat.ofDigits B xt + Nat.ofDigits B yt + 1) ≤ B * B ^ xt.length :=
      Nat.mul_le_mul_left B ih
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
    omega

private lemma add_carry_sum_aux (B : ℕ) (hB : 2 ≤ B) :
    ∀ (L : ℕ) (xs ys : List ℕ) (c : ℕ),
      xs.length = L → ys.length = L →
      (∀ a ∈ xs, a < B) → (∀ b ∈ ys, b < B) →
      xs.Pairwise (fun u v : ℕ => v ≤ u) →
      ys.Pairwise (fun u v : ℕ => v ≤ u) →
      c ≤ 1 →
      B ^ L ≤ Nat.ofDigits B xs + Nat.ofDigits B ys + c →
      (Nat.digits B (Nat.ofDigits B xs + Nat.ofDigits B ys + c)).sum + (B - 1) * L =
        xs.sum + ys.sum + c
  | 0, [], [], c, _, _, _, _, _, _, hc, hge => by
    simp only [pow_zero, Nat.ofDigits_nil, zero_add] at hge
    have hc1 : c = 1 := by omega
    subst hc1
    simp [Nat.digits_of_lt B 1 (by decide) hB]
  | n + 1, x :: xt, y :: yt, c, hxl, hyl, hxd, hyd, hxp, hyp, hc, hge => by
    have hxt : xt.length = n := by simpa using hxl
    have hyt : yt.length = n := by simpa using hyl
    have hxB : x < B := hxd x (by simp)
    have hyB : y < B := hyd y (by simp)
    have hxt_le : ∀ a ∈ xt, a ≤ x := (List.pairwise_cons.mp hxp).1
    have hyt_le : ∀ b ∈ yt, b ≤ y := (List.pairwise_cons.mp hyp).1
    have hcarry : B ≤ x + y + c := by
      by_contra! hlt
      have hxy : x + y + 1 ≤ B := by omega
      have htail := ofDigits_add_lt_pow_of_le B x y hB hxy xt yt (by omega) hxt_le hyt_le
      rw [hxt] at htail
      have hmul : B * (Nat.ofDigits B xt + Nat.ofDigits B yt + 1) ≤ B * B ^ n :=
        Nat.mul_le_mul_left B htail
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
      simp only [Nat.ofDigits_cons, pow_succ'] at hge
      omega
    let d := x + y + c - B
    let q := Nat.ofDigits B xt + Nat.ofDigits B yt + 1
    have hdB : d < B := by omega
    have hdecomp : Nat.ofDigits B (x :: xt) + Nat.ofDigits B (y :: yt) + c = d + B * q := by
      simp only [Nat.ofDigits_cons, d, q]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have hq_ge : B ^ n ≤ q := by
      by_contra! hqlt
      have hmul : B * q ≤ B * (B ^ n - 1) := Nat.mul_le_mul_left B (by omega)
      have hpow_pos : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      have hpow_mul : B * (B ^ n - 1) + B = B ^ (n + 1) := by
        rw [pow_succ', ← Nat.mul_succ, show (B ^ n - 1).succ = B ^ n by omega]
      rw [hdecomp] at hge
      omega
    have hq_pos : q ≠ 0 := by
      have : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      omega
    have hdig : Nat.digits B (d + B * q) = d :: Nat.digits B q :=
      Nat.digits_add B hB d q hdB (Or.inr hq_pos)
    have ih := add_carry_sum_aux B hB n xt yt 1 hxt hyt
      (fun a ha => hxd a (by simp [ha]))
      (fun b hb => hyd b (by simp [hb]))
      (List.pairwise_cons.mp hxp).2
      (List.pairwise_cons.mp hyp).2
      (le_refl 1) hq_ge
    rw [hdecomp, hdig, List.sum_cons]
    simp only [List.sum_cons]
    have hmul_step : (B - 1) * (n + 1) = (B - 1) * n + (B - 1) := by ring
    have hd_add : d + B = x + y + c := by omega
    change (Nat.digits B q).sum + (B - 1) * n = xt.sum + yt.sum + 1 at ih
    omega
  | 0, _ :: _, _, _, hxl, _, _, _, _, _, _, _ => by simp at hxl
  | 0, [], _ :: _, _, _, hyl, _, _, _, _, _, _ => by simp at hyl
  | _ + 1, [], _, _, hxl, _, _, _, _, _, _, _ => by simp at hxl
  | _ + 1, _ :: _, [], _, _, hyl, _, _, _, _, _, _ => by simp at hyl

private lemma add_carry_count_max_zero (B : ℕ) (hB : 3 ≤ B) :
    ∀ (L : ℕ) (xs ys : List ℕ) (c : ℕ),
      xs.length = L → ys.length = L →
      (∀ a ∈ xs, a < B) → (∀ b ∈ ys, b < B) →
      (c = 1 → ∀ a ∈ xs, a ≤ B - 2) →
      (c = 0 → ∀ a ∈ xs.tail, a ≤ B - 2) →
      xs.Pairwise (fun u v : ℕ => v ≤ u) →
      ys.Pairwise (fun u v : ℕ => v ≤ u) →
      c ≤ 1 →
      B ^ L ≤ Nat.ofDigits B xs + Nat.ofDigits B ys + c →
      (Nat.digits B (Nat.ofDigits B xs + Nat.ofDigits B ys + c)).count (B - 1) = 0
  | 0, [], [], c, _, _, _, _, _, _, _, _, hc, hge => by
    simp only [pow_zero, Nat.ofDigits_nil, zero_add] at hge
    have hc1 : c = 1 := by omega
    subst hc1
    simp only [Nat.ofDigits_nil, zero_add]
    rw [Nat.digits_of_lt B 1 (by decide) (by omega)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  | n + 1, x :: xt, y :: yt, c, hxl, hyl, hxd, hyd, hxc1, hxc0, hxp, hyp, hc, hge => by
    have hxt : xt.length = n := by simpa using hxl
    have hyt : yt.length = n := by simpa using hyl
    have hxB : x < B := hxd x (by simp)
    have hyB : y < B := hyd y (by simp)
    have hxt_le : ∀ a ∈ xt, a ≤ x := (List.pairwise_cons.mp hxp).1
    have hyt_le : ∀ b ∈ yt, b ≤ y := (List.pairwise_cons.mp hyp).1
    have hcarry : B ≤ x + y + c := by
      by_contra! hlt
      have hxy : x + y + 1 ≤ B := by omega
      have htail := ofDigits_add_lt_pow_of_le B x y (by omega) hxy xt yt (by omega) hxt_le hyt_le
      rw [hxt] at htail
      have hmul : B * (Nat.ofDigits B xt + Nat.ofDigits B yt + 1) ≤ B * B ^ n :=
        Nat.mul_le_mul_left B htail
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
      simp only [Nat.ofDigits_cons, pow_succ'] at hge
      omega
    let d := x + y + c - B
    let q := Nat.ofDigits B xt + Nat.ofDigits B yt + 1
    have hdB : d < B := by omega
    have hdecomp : Nat.ofDigits B (x :: xt) + Nat.ofDigits B (y :: yt) + c = d + B * q := by
      simp only [Nat.ofDigits_cons, d, q]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have hq_ge : B ^ n ≤ q := by
      by_contra! hqlt
      have hmul : B * q ≤ B * (B ^ n - 1) := Nat.mul_le_mul_left B (by omega)
      have hpow_pos : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      have hpow_mul : B * (B ^ n - 1) + B = B ^ (n + 1) := by
        rw [pow_succ', ← Nat.mul_succ, show (B ^ n - 1).succ = B ^ n by omega]
      rw [hdecomp] at hge
      omega
    have hq_pos : q ≠ 0 := by
      have : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      omega
    have hd_ne : d ≠ B - 1 := by
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · omega
      · have hx2 : x ≤ B - 2 := hxc1 rfl x (by simp)
        omega
    have hxt_lt : ∀ a ∈ xt, a ≤ B - 2 := by
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact hxc0 rfl
      · intro a ha; exact hxc1 rfl a (by simp [ha])
    have ih := add_carry_count_max_zero B hB n xt yt 1 hxt hyt
      (fun a ha => hxd a (by simp [ha]))
      (fun b hb => hyd b (by simp [hb]))
      (fun _ => hxt_lt)
      (fun h => by omega)
      (List.pairwise_cons.mp hxp).2
      (List.pairwise_cons.mp hyp).2
      (le_refl 1) hq_ge
    rw [hdecomp, Nat.digits_add B (by omega) d q hdB (Or.inr hq_pos), List.count_cons]
    have hbeq : (d == B - 1) = false := beq_false_of_ne hd_ne
    rw [hbeq]
    simpa [q] using ih
  | 0, _ :: _, _, _, hxl, _, _, _, _, _, _, _, _, _ => by simp at hxl
  | 0, [], _ :: _, _, _, hyl, _, _, _, _, _, _, _, _ => by simp at hyl
  | _ + 1, [], _, _, hxl, _, _, _, _, _, _, _, _, _ => by simp at hxl
  | _ + 1, _ :: _, [], _, _, hyl, _, _, _, _, _, _, _, _ => by simp at hyl

private lemma sortDigits_length_lt_of_zero_mem (B m : ℕ) (hB : 2 ≤ B)
    (h0 : 0 ∈ Nat.digits B m) :
    (Nat.digits B (sortDigits B m)).length < (Nat.digits B m).length := by
  let ds := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)
  have hperm : ds.Perm (Nat.digits B m) := List.perm_insertionSort _ _
  have hlen : ds.length = (Nat.digits B m).length := hperm.length_eq
  have h0ds : 0 ∈ ds := hperm.mem_iff.mpr h0
  have hne : ds ≠ [] := List.ne_nil_of_mem h0ds
  have hp : ds.Pairwise (fun a b : ℕ => b ≤ a) := List.pairwise_insertionSort _ _
  have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
  have hlast0 : ds.getLast hne = 0 := by
    rw [← hsplit] at h0ds hp
    rcases List.mem_append.mp h0ds with hpre | hlast
    · have hrel := (List.pairwise_append.mp hp).2.2 0 hpre (ds.getLast hne) (by simp)
      omega
    · have : 0 = ds.getLast hne := by simpa using hlast
      exact this.symm
  have hds_eq : ds = ds.dropLast ++ [0] := by rw [← hlast0, hsplit]
  have hval : sortDigits B m = Nat.ofDigits B ds.dropLast := by
    change Nat.ofDigits B ds = Nat.ofDigits B ds.dropLast
    rw [hds_eq, Nat.ofDigits_append, Nat.ofDigits_singleton]; simp
  have hdrop_d : ∀ d ∈ ds.dropLast, d < B := by
    intro d hd
    have hmem : d ∈ ds := by rw [hds_eq]; exact List.mem_append_left _ hd
    exact Nat.digits_lt_base hB (hperm.mem_iff.mp hmem)
  have hlt : sortDigits B m < B ^ ds.dropLast.length := by
    rw [hval]; exact Nat.ofDigits_lt_base_pow_length hB hdrop_d
  have hlen_le := digits_length_le_of_lt_pow B ds.dropLast.length (sortDigits B m) hB hlt
  have hlen_pos : 0 < ds.length := List.length_pos_of_ne_nil hne
  have hdrop_len : ds.dropLast.length = ds.length - 1 := List.length_dropLast
  omega

private lemma zero_mem_digits_of_lt_pow_add_prev (B : ℕ) (hB : 2 ≤ B) :
    ∀ L m : ℕ, 1 ≤ L → B ^ L ≤ m → m < B ^ L + B ^ (L - 1) → 0 ∈ Nat.digits B m
  | 0, _, hL, _, _ => by omega
  | 1, m, _, hlo, hhi => by
    simp only [pow_one, Nat.sub_self, pow_zero] at hlo hhi
    have hm : m = B := by omega
    subst hm
    rw [Nat.digits_def' (by omega) (by omega), Nat.mod_self]; simp
  | k + 2, m, _, hlo, hhi => by
    have hpos : 0 < m := by
      have : 1 ≤ B ^ (k + 2) := Nat.one_le_pow (k + 2) B (by omega)
      omega
    rw [Nat.digits_def' (by omega) hpos]
    apply List.mem_cons_of_mem
    have hlo' : B ^ (k + 1) ≤ m / B := by
      rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]; exact hlo
    have hhi' : m / B < B ^ (k + 1) + B ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul, ← pow_succ, ← pow_succ]; exact hhi
    exact zero_mem_digits_of_lt_pow_add_prev B hB (k + 1) (m / B) (by omega) hlo'
      (by simpa using hhi')

private lemma list_len_le_sum_of_pos :
    ∀ l : List ℕ, (∀ d ∈ l, 1 ≤ d) → l.length ≤ l.sum
  | [], _ => by simp
  | d :: t, h => by
    have hd : 1 ≤ d := h d (by simp)
    have ih := list_len_le_sum_of_pos t (fun u hu => h u (by simp [hu]))
    simp only [List.length_cons, List.sum_cons]; omega

private lemma list_sum_le_of_all_le (M : ℕ) :
    ∀ l : List ℕ, (∀ d ∈ l, d ≤ M) → l.sum ≤ M * l.length
  | [], _ => by simp
  | d :: t, h => by
    have hd : d ≤ M := h d (by simp)
    have ih := list_sum_le_of_all_le M t (fun u hu => h u (by simp [hu]))
    simp only [List.sum_cons, List.length_cons]
    have : M * (t.length + 1) = M * t.length + M := by ring
    omega

private lemma div_pow_mem_digits (B : ℕ) (hB : 2 ≤ B) :
    ∀ L m : ℕ, B ^ L ≤ m → m < B ^ (L + 1) → m / B ^ L ∈ Nat.digits B m
  | 0, m, hlo, hhi => by
    simp only [pow_zero, Nat.div_one, zero_add, pow_one] at hlo hhi ⊢
    rw [Nat.digits_of_lt B m (by omega) hhi]; simp
  | L + 1, m, hlo, hhi => by
    have hpos : 0 < m := by
      have : 1 ≤ B ^ (L + 1) := Nat.one_le_pow (L + 1) B (by omega)
      omega
    rw [Nat.digits_def' (by omega) hpos]
    apply List.mem_cons_of_mem
    have hlo' : B ^ L ≤ m / B := by
      rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]; exact hlo
    have hhi' : m / B < B ^ (L + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hhi
    have hdiv : m / B ^ (L + 1) = (m / B) / B ^ L := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv]
    exact div_pow_mem_digits B hB L (m / B) hlo' hhi'

private lemma sortDigits_lt_mul_pow (B L c m : ℕ) (hB : 2 ≤ B) (hc1 : 1 ≤ c) (hcB : c ≤ B)
    (hm : m < c * B ^ L) :
    sortDigits B m < c * B ^ L := by
  by_cases hsmall : m < B ^ L
  · have hlt := sortDigits_lt_pow B L m hB hsmall
    have hmul : 1 * B ^ L ≤ c * B ^ L := Nat.mul_le_mul_right (B ^ L) hc1
    omega
  · have hm_ge : B ^ L ≤ m := by omega
    have hm_lt : m < B ^ (L + 1) := by
      rw [pow_succ']
      exact lt_of_lt_of_le hm (Nat.mul_le_mul_right (B ^ L) hcB)
    have hdL_mem : m / B ^ L ∈ Nat.digits B m := div_pow_mem_digits B hB L m hm_ge hm_lt
    have hdL_lt : m / B ^ L < c := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) L)]
      exact hm
    let ds := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)
    have hperm : ds.Perm (Nat.digits B m) := List.perm_insertionSort _ _
    have hlen_le : (Nat.digits B m).length ≤ L + 1 :=
      digits_length_le_of_lt_pow B (L + 1) m hB hm_lt
    have hlen_ge : L + 1 ≤ (Nat.digits B m).length := by
      by_contra! hlt
      have := lt_pow_of_digits_length_le B L m hB (by omega)
      omega
    have hds_len : ds.length = L + 1 := by rw [hperm.length_eq]; omega
    have hne : ds ≠ [] := by intro h; simp [h] at hds_len
    have hp : ds.Pairwise (fun a b : ℕ => b ≤ a) := List.pairwise_insertionSort _ _
    have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
    have hdL_ds : m / B ^ L ∈ ds := hperm.mem_iff.mpr hdL_mem
    have hlast_le : ds.getLast hne ≤ m / B ^ L := by
      rw [← hsplit] at hdL_ds hp
      rcases List.mem_append.mp hdL_ds with hpre | hlast
      · exact (List.pairwise_append.mp hp).2.2 (m / B ^ L) hpre (ds.getLast hne) (by simp)
      · have : m / B ^ L = ds.getLast hne := by simpa using hlast
        omega
    have hdrop_len : ds.dropLast.length = L := by rw [List.length_dropLast]; omega
    have hdrop_d : ∀ d ∈ ds.dropLast, d < B := by
      intro d hd
      have hmem : d ∈ ds := by rw [← hsplit]; exact List.mem_append_left _ hd
      exact Nat.digits_lt_base hB (hperm.mem_iff.mp hmem)
    have hdrop_lt : Nat.ofDigits B ds.dropLast < B ^ L := by
      have := Nat.ofDigits_lt_base_pow_length hB hdrop_d
      rwa [hdrop_len] at this
    have hval : sortDigits B m = Nat.ofDigits B ds.dropLast + B ^ L * ds.getLast hne := by
      change Nat.ofDigits B ds = _
      conv_lhs => rw [← hsplit]
      rw [Nat.ofDigits_append, hdrop_len, Nat.ofDigits_singleton]
    have hmul_le : (ds.getLast hne + 1) * B ^ L ≤ c * B ^ L :=
      Nat.mul_le_mul_right (B ^ L) (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (ds.getLast hne)] at hmul_le
    omega

private lemma msb_le_of_mem_digits {B r x d : ℕ} (hB : 2 ≤ B)
    (hx : x < B ^ (r + 1)) (hfix : sortDigits B x = x) (hd : d ∈ Nat.digits B x) :
    x / B ^ r ≤ d := by
  let ds := (Nat.digitsAppend B (r + 1) x).insertionSort (fun a b : ℕ => b ≤ a)
  have hlen : ds.length = r + 1 := by simp [ds, Nat.length_digitsAppend hB _ hx]
  have hval : Nat.ofDigits B ds = x := (padded_sort B (r + 1) x).trans hfix
  have hdd : ∀ a ∈ ds, a < B := fun a hh =>
    Nat.lt_of_mem_digitsAppend hB (r + 1) a ((List.mem_insertionSort _).mp hh)
  have hp : ds.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
  have hpre_len : ds.dropLast.length = r := by rw [List.length_dropLast]; omega
  have hpre_lt : Nat.ofDigits B ds.dropLast < B ^ r := by
    have hpre_d : ∀ a ∈ ds.dropLast, a < B := fun a h =>
      hdd a (by rw [← hsplit]; exact List.mem_append_left _ h)
    have hb := Nat.ofDigits_lt_base_pow_length hB hpre_d
    rwa [hpre_len] at hb
  have hdiv : x / B ^ r = ds.getLast hne := by
    have hx' : x = Nat.ofDigits B ds.dropLast + B ^ r * ds.getLast hne := by
      rw [← hval]
      conv_lhs => rw [← hsplit]
      rw [Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
    rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) r),
        Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
  rw [hdiv]
  have hd_ds : d ∈ ds := (List.mem_insertionSort _).mpr (by
    simp only [Nat.digitsAppend]; exact List.mem_append_left _ hd)
  rw [← hsplit] at hd_ds hp
  rcases List.mem_append.mp hd_ds with hpre | hlast
  · exact (List.pairwise_append.mp hp).2.2 d hpre (ds.getLast hne) (by simp)
  · have : d = ds.getLast hne := by simpa using hlast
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
    have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
    have hpre_len : ds.dropLast.length = m := by rw [List.length_dropLast]; omega
    have hpre_lt : Nat.ofDigits B ds.dropLast < B ^ m := by
      have hpre_d : ∀ d ∈ ds.dropLast, d < B := fun d h =>
        hd d (by rw [← hsplit]; exact List.mem_append_left _ h)
      have hb := Nat.ofDigits_lt_base_pow_length hB hpre_d
      rwa [hpre_len] at hb
    have hdiv : x / B ^ m = ds.getLast hne := by
      have hx' : x = Nat.ofDigits B ds.dropLast + B ^ m * ds.getLast hne := by
        rw [← hval]
        conv_lhs => rw [← hsplit]
        rw [Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
      rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) m),
          Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
    rw [hdiv, hmod]
    have hmem : ds.getLast hne ∈ d0 :: tl := by rw [← hds]; exact List.getLast_mem hne
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact le_rfl
    · rw [hds] at hp
      exact (List.pairwise_cons.mp hp).1 (ds.getLast hne) htl

/-! ### Part 4: Repdigit rigidity and Pre-Record No-Overflow Theorem -/

private lemma ofDigits_replicate_max (B : ℕ) (hB : 2 ≤ B) :
    ∀ L : ℕ, Nat.ofDigits B (List.replicate L (B - 1)) + 1 = B ^ L
  | 0 => by simp
  | L + 1 => by
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ']
    have ih := ofDigits_replicate_max B hB L
    have h1 : B * (Nat.ofDigits B (List.replicate L (B - 1)) + 1) = B * B ^ L := by rw [ih]
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

private lemma eq_pow_sub_one_of_msb_max {B r x : ℕ} (hB : 2 ≤ B)
    (hx : x < B ^ (r + 1)) (hfix : sortDigits B x = x) (hmsb : x / B ^ r = B - 1) :
    x + 1 = B ^ (r + 1) := by
  let ds := (Nat.digitsAppend B (r + 1) x).insertionSort (fun a b : ℕ => b ≤ a)
  have hlen : ds.length = r + 1 := by simp [ds, Nat.length_digitsAppend hB _ hx]
  have hval : Nat.ofDigits B ds = x := (padded_sort B (r + 1) x).trans hfix
  have hdd : ∀ a ∈ ds, a < B := fun a hh =>
    Nat.lt_of_mem_digitsAppend hB (r + 1) a ((List.mem_insertionSort _).mp hh)
  have hp : ds.Pairwise (fun a b => b ≤ a) := List.pairwise_insertionSort _ _
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
  have hpre_len : ds.dropLast.length = r := by rw [List.length_dropLast]; omega
  have hpre_lt : Nat.ofDigits B ds.dropLast < B ^ r := by
    have hpre_d : ∀ a ∈ ds.dropLast, a < B := fun a h =>
      hdd a (by rw [← hsplit]; exact List.mem_append_left _ h)
    have hb := Nat.ofDigits_lt_base_pow_length hB hpre_d
    rwa [hpre_len] at hb
  have hlast : ds.getLast hne = B - 1 := by
    have hx' : x = Nat.ofDigits B ds.dropLast + B ^ r * ds.getLast hne := by
      rw [← hval]
      conv_lhs => rw [← hsplit]
      rw [Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
    have hdiv : x / B ^ r = ds.getLast hne := by
      rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) r),
          Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
    omega
  have hall : ∀ a ∈ ds, a = B - 1 := by
    intro a ha
    have haB : a < B := hdd a ha
    rw [← hsplit] at ha hp
    rcases List.mem_append.mp ha with hpre | hlast'
    · have hge := (List.pairwise_append.mp hp).2.2 a hpre (ds.getLast hne) (by simp)
      omega
    · have : a = ds.getLast hne := by simpa using hlast'
      omega
  have hrep : ds = List.replicate (r + 1) (B - 1) := by
    rw [List.eq_replicate_iff]
    exact ⟨hlen, hall⟩
  rw [← hval, hrep]
  exact ofDigits_replicate_max B hB (r + 1)

private lemma eq_pow_sub_one_of_digits_sum_max (B L m : ℕ) (hB : 2 ≤ B)
    (hm : m < B ^ L) (hsum : (Nat.digits B m).sum = (B - 1) * L) :
    m + 1 = B ^ L := by
  let ds := Nat.digitsAppend B L m
  have hlen : ds.length = L := Nat.length_digitsAppend hB L hm
  have hval : Nat.ofDigits B ds = m := by simp [ds, Nat.digitsAppend, Nat.ofDigits_digits]
  have hd : ∀ a ∈ ds, a ≤ B - 1 := fun a ha => by
    have := Nat.lt_of_mem_digitsAppend hB L a ha; omega
  have hds_sum : ds.sum = (B - 1) * ds.length := by
    rw [hlen]; simpa [ds, Nat.digitsAppend] using hsum
  have hall : ∀ l : List ℕ, (∀ a ∈ l, a ≤ B - 1) → l.sum = (B - 1) * l.length →
      ∀ a ∈ l, a = B - 1 := by
    intro l
    induction l with
    | nil => intro _ _ a ha; simp at ha
    | cons u t ih =>
      intro hle hs a ha
      have hu : u ≤ B - 1 := hle u (by simp)
      have hts := list_sum_le_of_all_le (B - 1) t (fun v hv => hle v (by simp [hv]))
      simp only [List.sum_cons, List.length_cons] at hs
      have hmul : (B - 1) * (t.length + 1) = (B - 1) * t.length + (B - 1) := by ring
      have hu_eq : u = B - 1 := by omega
      have ht_eq : t.sum = (B - 1) * t.length := by omega
      rcases List.mem_cons.mp ha with rfl | hat
      · exact hu_eq
      · exact ih (fun v hv => hle v (by simp [hv])) ht_eq a hat
  have hrep : ds = List.replicate L (B - 1) := by
    rw [List.eq_replicate_iff]
    exact ⟨hlen, hall ds hd hds_sum⟩
  rw [← hval, hrep]
  exact ofDigits_replicate_max B hB L

private lemma repdigit_of_sum_eq_pow_sub_one (B : ℕ) (hB : 2 ≤ B) :
    ∀ (L : ℕ) (ts us : List ℕ),
      ts.length = L → us.length = L →
      (∀ a ∈ ts, a < B) → (∀ b ∈ us, b < B) →
      ts.Pairwise (fun u v : ℕ => v ≤ u) →
      us.Pairwise (fun u v : ℕ => v ≤ u) →
      Nat.ofDigits B ts + Nat.ofDigits B us + 1 = B ^ L →
      ∃ c : ℕ, c < B ∧ us = List.replicate L c ∧ ts = List.replicate L (B - 1 - c)
  | 0, [], [], _, _, _, _, _, _, _ => ⟨0, by omega, rfl, rfl⟩
  | n + 1, t0 :: tt, u0 :: ut, htl, hul, htd, hud, htp, hup, hsum => by
    have htt : tt.length = n := by simpa using htl
    have hut : ut.length = n := by simpa using hul
    have ht0 : t0 < B := htd t0 (by simp)
    have hu0 : u0 < B := hud u0 (by simp)
    simp only [Nat.ofDigits_cons, pow_succ'] at hsum
    have hmod_eq : (t0 + u0 + 1) % B = 0 := by
      have h1 : (t0 + u0 + 1) + B * (Nat.ofDigits B tt + Nat.ofDigits B ut) = B * B ^ n := by
        rw [Nat.mul_add]; omega
      have h2 := congrArg (· % B) h1
      rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at h2
      exact h2
    have htu : t0 + u0 + 1 = B := by
      have hdiv := Nat.dvd_of_mod_eq_zero hmod_eq
      obtain ⟨q, hq⟩ := hdiv
      have hq1 : q = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : q = 0 := by omega
          subst this; omega
        · have : 2 * B ≤ B * q := by nlinarith
          omega
      subst hq1; omega
    have htail_sum : Nat.ofDigits B tt + Nat.ofDigits B ut + 1 = B ^ n := by
      have h1 : B * (Nat.ofDigits B tt + Nat.ofDigits B ut + 1) = B * B ^ n := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    obtain ⟨c, hcB, hut_eq, htt_eq⟩ := repdigit_of_sum_eq_pow_sub_one B hB n tt ut htt hut
      (fun a ha => htd a (by simp [ha]))
      (fun b hb => hud b (by simp [hb]))
      (List.pairwise_cons.mp htp).2
      (List.pairwise_cons.mp hup).2
      htail_sum
    cases n with
    | zero =>
      have hnil_t : tt = [] := List.eq_nil_of_length_eq_zero htt
      have hnil_u : ut = [] := List.eq_nil_of_length_eq_zero hut
      subst hnil_t; subst hnil_u
      refine ⟨u0, hu0, rfl, ?_⟩
      simp [show B - 1 - u0 = t0 by omega]
    | succ m =>
      have hc_mem_u : c ∈ ut := by rw [hut_eq]; simp
      have hbc_mem_t : B - 1 - c ∈ tt := by rw [htt_eq]; simp
      have hu0_ge : c ≤ u0 := (List.pairwise_cons.mp hup).1 c hc_mem_u
      have ht0_ge : B - 1 - c ≤ t0 := (List.pairwise_cons.mp htp).1 (B - 1 - c) hbc_mem_t
      have hu0_eq : u0 = c := by omega
      have ht0_eq : t0 = B - 1 - c := by omega
      subst hu0_eq; subst ht0_eq
      exact ⟨u0, hu0, by rw [hut_eq]; rfl, by rw [htt_eq]; rfl⟩
  | 0, _ :: _, _, htl, _, _, _, _, _, _ => by simp at htl
  | 0, [], _ :: _, _, hul, _, _, _, _, _ => by simp at hul
  | _ + 1, [], _, htl, _, _, _, _, _, _ => by simp at htl
  | _ + 1, _ :: _, [], _, hul, _, _, _, _, _ => by simp at hul

private lemma pre_record_no_overflow (B k : ℕ) (hB : 3 ≤ B) (hk : 2 ≤ k)
    (hrec : ∀ j ≤ k + 1,
      (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length)
    (hL_pos : 1 ≤ (Nat.digits B (b B (k + 2))).length - 1)
    (hx_len : (Nat.digits B (b B k)).length = (Nat.digits B (b B (k + 2))).length - 1)
    (hy_len : (Nat.digits B (b B (k + 1))).length = (Nat.digits B (b B (k + 2))).length - 1)
    (hmsb : B ≤ b B k / B ^ (((Nat.digits B (b B (k + 2))).length - 1) - 1) +
        b B (k + 1) / B ^ (((Nat.digits B (b B (k + 2))).length - 1) - 1))
    (hlsb : B + 1 ≤ b B k % B + b B (k + 1) % B) :
    b B (k - 1) + b B k < B ^ ((Nat.digits B (b B (k + 2))).length - 1) := by
  have hB2 : 2 ≤ B := by omega
  let L := (Nat.digits B (b B (k + 2))).length - 1
  let u := b B (k - 1)
  let x := b B k
  let y := b B (k + 1)
  change u + x < B ^ L
  change (Nat.digits B x).length = L at hx_len
  change (Nat.digits B y).length = L at hy_len
  change B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) at hmsb
  change B + 1 ≤ x % B + y % B at hlsb
  have hu_lt : u < B ^ L := by
    have hlt : (Nat.digits B u).length < (Nat.digits B (b B (k + 2))).length :=
      hrec (k - 1) (by omega)
    exact lt_pow_of_digits_length_le B L u hB2 (by omega)
  have hx_lt : x < B ^ L := lt_pow_of_digits_length_le B L x hB2 (by omega)
  have hy_lt : y < B ^ L := lt_pow_of_digits_length_le B L y hB2 (by omega)
  have hy_eq : y = sortDigits B (u + x) := by
    have h1 : k + 1 = (k - 1) + 2 := by omega
    have h2 : k = (k - 1) + 1 := by omega
    change b B (k + 1) = sortDigits B (b B (k - 1) + b B k)
    rw [h1, b, ← h2, Nat.add_comm]
  by_contra! hge
  have hux_lt : u + x < B ^ (L + 1) := by
    have h2B : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right (B ^ L) (by omega)
    rw [← pow_succ'] at h2B
    omega
  have hux_div : (u + x) / B ^ L = 1 := by
    have hpos : 0 < B ^ L := pow_pos (by omega) L
    have h1 : 1 ≤ (u + x) / B ^ L := by
      rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hge
    have h2 : (u + x) / B ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    omega
  have h1_ux : 1 ∈ Nat.digits B (u + x) := by
    rw [← hux_div]
    exact div_pow_mem_digits B hB2 L (u + x) hge hux_lt
  have h1_y : 1 ∈ Nat.digits B y := by
    have hcnt : 0 < (Nat.digits B y).count 1 := by
      rw [hy_eq, sortDigits_count B 1 (u + x) hB2 (by decide)]
      exact List.count_pos_iff.mpr h1_ux
    exact List.count_pos_iff.mp hcnt
  have hL_eq : (L - 1) + 1 = L := by omega
  have hy_msb : y / B ^ (L - 1) ≤ 1 :=
    msb_le_of_mem_digits hB2 (by rwa [hL_eq]) (term_fixed B hB2 (k + 1)) h1_y
  have hx_msb_lt : x / B ^ (L - 1) < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (L - 1))]
    have hpow : B * B ^ (L - 1) = B ^ L := by
      conv_rhs => rw [← hL_eq, pow_succ']
    omega
  have hx_msb : x / B ^ (L - 1) = B - 1 := by omega
  have hx_max : x + 1 = B ^ L := by
    have := eq_pow_sub_one_of_msb_max hB2 (by rwa [hL_eq]) (term_fixed B hB2 k) hx_msb
    rwa [hL_eq] at this
  by_cases hL1 : L = 1
  · have hy_le1 : y ≤ 1 := by simpa [hL1] using hy_msb
    have hy_mod : y % B ≤ 1 := Nat.le_trans (Nat.mod_le y B) hy_le1
    have hx_mod : x % B < B := Nat.mod_lt x (by omega)
    omega
  · have hL2 : 2 ≤ L := by omega
    let t := b B (k - 2)
    have ht_lt : t < B ^ L := by
      have hlt : (Nat.digits B t).length < (Nat.digits B (b B (k + 2))).length :=
        hrec (k - 2) (by omega)
      exact lt_pow_of_digits_length_le B L t hB2 (by omega)
    have hx_rec : x = sortDigits B (t + u) := by
      have h1 : k = (k - 2) + 2 := by omega
      have h2 : k - 1 = (k - 2) + 1 := by omega
      change b B k = sortDigits B (b B (k - 2) + b B (k - 1))
      conv_lhs => rw [h1]
      rw [b, ← h2, Nat.add_comm]
    have htu_lt : t + u < B ^ L := by
      by_contra! htu_ge
      have htu_lt1 : t + u < B ^ (L + 1) := by
        have h2B : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right (B ^ L) (by omega)
        rw [← pow_succ'] at h2B
        omega
      have htu_div : (t + u) / B ^ L = 1 := by
        have hpos : 0 < B ^ L := pow_pos (by omega) L
        have h1 : 1 ≤ (t + u) / B ^ L := by
          rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact htu_ge
        have h2 : (t + u) / B ^ L < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos]; omega
        omega
      have h1_tu : 1 ∈ Nat.digits B (t + u) := by
        rw [← htu_div]
        exact div_pow_mem_digits B hB2 L (t + u) htu_ge htu_lt1
      have h1_x : 1 ∈ Nat.digits B x := by
        have hcnt : 0 < (Nat.digits B x).count 1 := by
          rw [hx_rec, sortDigits_count B 1 (t + u) hB2 (by decide)]
          exact List.count_pos_iff.mpr h1_tu
        exact List.count_pos_iff.mp hcnt
      have hx_msb_le1 : x / B ^ (L - 1) ≤ 1 :=
        msb_le_of_mem_digits hB2 (by rwa [hL_eq]) (term_fixed B hB2 k) h1_x
      omega
    have hx_sum : (Nat.digits B x).sum = (B - 1) * L := by
      have hx_of : x = Nat.ofDigits B (List.replicate L (B - 1)) := by
        have := ofDigits_replicate_max B hB2 L; omega
      rw [hx_of, digits_sum_ofDigits B hB2 _ (fun d hd => by
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd; omega)]
      simp [Nat.mul_comm]
    have htu_sum : (Nat.digits B (t + u)).sum = (B - 1) * L := by
      have := sortDigits_sum B (t + u) hB2
      rw [← hx_rec] at this
      omega
    have htu_max : t + u + 1 = B ^ L :=
      eq_pow_sub_one_of_digits_sum_max B L (t + u) hB2 htu_lt htu_sum
    let ts := Nat.digitsAppend B L t
    let us := Nat.digitsAppend B L u
    have hts_val : Nat.ofDigits B ts = t := by simp [ts, Nat.digitsAppend, Nat.ofDigits_digits]
    have hus_val : Nat.ofDigits B us = u := by simp [us, Nat.digitsAppend, Nat.ofDigits_digits]
    obtain ⟨c, hcB, hus_eq, _⟩ := repdigit_of_sum_eq_pow_sub_one B hB2 L ts us
      (Nat.length_digitsAppend hB2 L ht_lt)
      (Nat.length_digitsAppend hB2 L hu_lt)
      (Nat.lt_of_mem_digitsAppend hB2 L)
      (Nat.lt_of_mem_digitsAppend hB2 L)
      (digitsAppend_pairwise_of_fixed B L t hB2 (term_fixed B hB2 (k - 2)))
      (digitsAppend_pairwise_of_fixed B L u hB2 (term_fixed B hB2 (k - 1)))
      (by rwa [hts_val, hus_val])
    have hu_pos : 1 ≤ u := by omega
    have hc_pos : 1 ≤ c := by
      by_contra! hc0
      have hc_eq : c = 0 := by omega
      subst hc_eq
      have hu0 : u = 0 := by
        rw [← hus_val, hus_eq]
        clear hus_val hus_eq hu_pos
        induction L with
        | zero => simp
        | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]; simp
      omega
    have hu_eq_rep : u = c + B * Nat.ofDigits B (List.replicate (L - 1) c) := by
      rw [← hus_val, hus_eq]
      conv_lhs => rw [← hL_eq]
      rw [List.replicate_succ, Nat.ofDigits_cons]
    let ds_ux := (c - 1) :: List.replicate (L - 1) c ++ [1]
    have hds_ux_val : Nat.ofDigits B ds_ux = u + x := by
      have hlen_pre : ((c - 1) :: List.replicate (L - 1) c).length = L := by simp; omega
      simp only [ds_ux, Nat.ofDigits_append, hlen_pre, Nat.ofDigits_cons, Nat.ofDigits_nil,
        mul_zero, add_zero, mul_one]
      omega
    have hds_ux_d : ∀ d ∈ ds_ux, d < B := by
      intro d hd
      simp only [ds_ux, List.mem_append, List.mem_cons, List.mem_replicate,
        List.not_mem_nil, or_false] at hd
      rcases hd with (rfl | ⟨_, rfl⟩) | rfl <;> omega
    by_cases hc2 : 2 ≤ c
    · have hds_ux_pos : ∀ d ∈ ds_ux, 1 ≤ d := by
        intro d hd
        simp only [ds_ux, List.mem_append, List.mem_cons, List.mem_replicate,
          List.not_mem_nil, or_false] at hd
        rcases hd with (rfl | ⟨_, rfl⟩) | rfl <;> omega
      have hux_dig : Nat.digits B (u + x) = ds_ux := by
        have hlen_ds : ds_ux.length = L + 1 := by simp [ds_ux]; omega
        have he := (Nat.setInvOn_digitsAppend_ofDigits hB2 ds_ux.length).1 ⟨rfl, hds_ux_d⟩
        rw [hds_ux_val] at he
        have hux_len_ge : L + 1 ≤ (Nat.digits B (u + x)).length := by
          by_contra! hlt
          have := lt_pow_of_digits_length_le B L (u + x) hB2 (by omega)
          omega
        have hux_len_le : (Nat.digits B (u + x)).length ≤ L + 1 :=
          digits_length_le_of_lt_pow B (L + 1) (u + x) hB2 hux_lt
        have hsub : ds_ux.length - (Nat.digits B (u + x)).length = 0 := by omega
        simpa [Nat.digitsAppend, hsub] using he
      have hy_ge_pow : B ^ L ≤ y := by
        rw [hy_eq]
        unfold sortDigits
        rw [hux_dig]
        let sds := ds_ux.insertionSort (fun a b : ℕ => b ≤ a)
        have hperm : sds.Perm ds_ux := List.perm_insertionSort _ _
        have hslen : sds.length = L + 1 := by rw [hperm.length_eq]; simp [ds_ux]; omega
        have hne : sds ≠ [] := by intro h; simp [h] at hslen
        have hsplit : sds.dropLast ++ [sds.getLast hne] = sds := List.dropLast_append_getLast hne
        have hdrop_len : sds.dropLast.length = L := by rw [List.length_dropLast]; omega
        have hlast_pos : 1 ≤ sds.getLast hne :=
          hds_ux_pos _ (hperm.mem_iff.mp (List.getLast_mem hne))
        change B ^ L ≤ Nat.ofDigits B sds
        rw [← hsplit, Nat.ofDigits_append, hdrop_len, Nat.ofDigits_singleton]
        have : B ^ L * 1 ≤ B ^ L * sds.getLast hne := Nat.mul_le_mul_left _ hlast_pos
        omega
      omega
    · have hc1 : c = 1 := by omega
      subst hc1
      have hux_dig : Nat.digits B (u + x) = 0 :: List.replicate L 1 := by
        have hds_eq : ds_ux = 0 :: List.replicate L 1 := by
          simp only [ds_ux, Nat.sub_self, List.cons_append]
          congr 1
          have : List.replicate (L - 1) 1 ++ [1] = List.replicate ((L - 1) + 1) 1 := by
            rw [List.replicate_succ']
          rw [this, hL_eq]
        have hlen_ds : ds_ux.length = L + 1 := by simp [ds_ux]; omega
        have he := (Nat.setInvOn_digitsAppend_ofDigits hB2 ds_ux.length).1 ⟨rfl, hds_ux_d⟩
        rw [hds_ux_val] at he
        have hux_len_ge : L + 1 ≤ (Nat.digits B (u + x)).length := by
          by_contra! hlt
          have := lt_pow_of_digits_length_le B L (u + x) hB2 (by omega)
          omega
        have hux_len_le : (Nat.digits B (u + x)).length ≤ L + 1 :=
          digits_length_le_of_lt_pow B (L + 1) (u + x) hB2 hux_lt
        have hsub : ds_ux.length - (Nat.digits B (u + x)).length = 0 := by omega
        rw [← hds_eq]
        simpa [Nat.digitsAppend, hsub] using he
      have hy_val : y = Nat.ofDigits B (List.replicate L 1) := by
        rw [hy_eq]
        unfold sortDigits
        rw [hux_dig]
        have hsort : (0 :: List.replicate L 1).insertionSort (fun a b : ℕ => b ≤ a) =
            List.replicate L 1 ++ [0] := by
          apply List.Perm.eq_of_pairwise' (r := (fun a b : ℕ => b ≤ a))
          · exact List.pairwise_insertionSort _ _
          · apply List.pairwise_append.mpr
            refine ⟨List.pairwise_replicate.mpr (by simp), by simp, ?_⟩
            intro a ha b hb
            obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha
            simp only [List.mem_singleton] at hb
            omega
          · exact (List.perm_insertionSort _ _).trans
              (List.perm_append_singleton 0 (List.replicate L 1)).symm
        rw [hsort, Nat.ofDigits_append, Nat.ofDigits_singleton]; simp
      have hy_mod : y % B = 1 := by
        rw [hy_val, ← hL_eq, List.replicate_succ, Nat.ofDigits_cons,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hx_mod : x % B < B := Nat.mod_lt x (by omega)
      change B + 1 ≤ x % B + y % B at hlsb
      omega

/-! ### Part 5: Complete Multi-Step Pre- and Post-Record Structural Theorem -/

private lemma multi_step_record_structure (B k : ℕ) (hB : 3 ≤ B)
    (hrec : ∀ j ≤ k + 1,
      (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) :
    let u := b B (k - 1)
    let x := b B k
    let y := b B (k + 1)
    let z := b B (k + 2)
    let L := (Nat.digits B z).length - 1
    2 ≤ k ∧
    1 ≤ L ∧
    (Nat.digits B x).length = L ∧
    (Nat.digits B y).length = L ∧
    u + x < B ^ L ∧
    0 ∉ Nat.digits B (u + x) ∧
    0 ∉ Nat.digits B (x + y) ∧
    u / B ^ (L - 1) + x / B ^ (L - 1) ≤ B - 1 ∧
    x / B ^ (L - 1) ≤ B - 2 ∧
    2 ≤ y / B ^ (L - 1) ∧
    B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) ∧
    B + 1 ≤ x % B + y % B ∧
    z / B ^ L = 1 ∧
    (Nat.digits B z).count (B - 1) = 0 ∧
    (Nat.digits B z).sum + (B - 1) * L = (Nat.digits B x).sum + (Nat.digits B y).sum ∧
    B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum ∧
    (Nat.digits B x).sum + (Nat.digits B y).sum ≤ (2 * B - 3) * L + 1 ∧
    (Nat.digits B y).sum ≤ (Nat.digits B u).sum + (Nat.digits B x).sum ∧
    (∀ t : ℕ, Nat.fib (t + 2) ≤ B → b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L) := by
  have hB2 : 2 ≤ B := by omega
  intro u x y z L
  have h1_len : (Nat.digits B (b B 1)).length = 1 := by
    simp [b, Nat.digits_of_lt B 1 (by decide) hB2]
  have hrec1 : 1 < (Nat.digits B z).length := by
    simpa [h1_len] using hrec 1 (by omega)
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have hz2 : b B 2 = 1 := by
        simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB2, List.insertionSort]
      change 1 < (Nat.digits B (b B 2)).length at hrec1
      rw [hz2, Nat.digits_of_lt B 1 (by decide) hB2] at hrec1
      simp at hrec1
    · have hz3 : b B 3 = 2 := by
        have hb2 : b B 2 = 1 := by
          simp [b, sortDigits, Nat.digits_of_lt B 1 (by decide) hB2, List.insertionSort]
        change sortDigits B (b B 2 + b B 1) = 2
        rw [hb2]; simp [b, sortDigits, Nat.digits_of_lt B 2 (by decide) hB, List.insertionSort]
      change 1 < (Nat.digits B (b B 3)).length at hrec1
      rw [hz3, Nat.digits_of_lt B 2 (by decide) hB] at hrec1
      simp at hrec1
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
  have hsum_lt : x + y < B ^ (L + 1) := by
    have h2B : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right (B ^ L) (by omega)
    rw [← pow_succ'] at h2B
    omega
  have hsum_len_le : (Nat.digits B (x + y)).length ≤ L + 1 :=
    digits_length_le_of_lt_pow B (L + 1) (x + y) hB2 hsum_lt
  have hno0_xy : 0 ∉ Nat.digits B (x + y) := by
    intro h0
    have hlt := sortDigits_length_lt_of_zero_mem B (x + y) hB2 h0
    have hz_eq : z = sortDigits B (x + y) := by
      change sortDigits B (y + x) = sortDigits B (x + y); rw [Nat.add_comm]
    rw [← hz_eq] at hlt
    omega
  have hsum_strong : B ^ L + B ^ (L - 1) ≤ x + y := by
    by_contra! hlt
    exact hno0_xy (zero_mem_digits_of_lt_pow_add_prev B hB2 L (x + y) hL_pos hsum_ge hlt)
  have hx_ge : B ^ (L - 1) ≤ x := by omega
  have hy_ge : B ^ (L - 1) ≤ y := by omega
  have hx_len : (Nat.digits B x).length = L := by
    by_contra hne
    have hlt' : (Nat.digits B x).length ≤ L - 1 := by omega
    have := lt_pow_of_digits_length_le B (L - 1) x hB2 hlt'
    omega
  have hy_len : (Nat.digits B y).length = L := by
    by_contra hne
    have hlt' : (Nat.digits B y).length ≤ L - 1 := by omega
    have := lt_pow_of_digits_length_le B (L - 1) y hB2 hlt'
    omega
  -- Universal-carry digit-sum conservation
  let xs := Nat.digitsAppend B L x
  let ys := Nat.digitsAppend B L y
  have hxs_val : Nat.ofDigits B xs = x := by simp [xs, Nat.digitsAppend, Nat.ofDigits_digits]
  have hys_val : Nat.ofDigits B ys = y := by simp [ys, Nat.digitsAppend, Nat.ofDigits_digits]
  have hxs_sum : xs.sum = (Nat.digits B x).sum := by simp [xs, Nat.digitsAppend]
  have hys_sum : ys.sum = (Nat.digits B y).sum := by simp [ys, Nat.digitsAppend]
  have hxs_len : xs.length = L := Nat.length_digitsAppend hB2 L hx_lt
  have hys_len : ys.length = L := Nat.length_digitsAppend hB2 L hy_lt
  have hxs_d : ∀ a ∈ xs, a < B := Nat.lt_of_mem_digitsAppend hB2 L
  have hys_d : ∀ b ∈ ys, b < B := Nat.lt_of_mem_digitsAppend hB2 L
  have hxs_p : xs.Pairwise (fun a b : ℕ => b ≤ a) :=
    digitsAppend_pairwise_of_fixed B L x hB2 (term_fixed B hB2 k)
  have hys_p : ys.Pairwise (fun a b : ℕ => b ≤ a) :=
    digitsAppend_pairwise_of_fixed B L y hB2 (term_fixed B hB2 (k + 1))
  have hcarry := add_carry_sum_aux B hB2 L xs ys 0 hxs_len hys_len hxs_d hys_d hxs_p hys_p
    (by omega) (by simpa [hxs_val, hys_val] using hsum_ge)
  simp only [hxs_val, hys_val, hxs_sum, hys_sum, add_zero] at hcarry
  have hz_sum_eq : (Nat.digits B z).sum = (Nat.digits B (x + y)).sum := by
    change (Nat.digits B (sortDigits B (y + x))).sum = _
    rw [Nat.add_comm, sortDigits_sum B _ hB2]
  have hcons : (Nat.digits B z).sum + (B - 1) * L =
      (Nat.digits B x).sum + (Nat.digits B y).sum := by
    rwa [← hz_sum_eq] at hcarry
  -- Lower bound on S(x) + S(y)
  have hsum_len_ge : L + 1 ≤ (Nat.digits B (x + y)).length := by
    by_contra! hlt
    have := lt_pow_of_digits_length_le B L (x + y) hB2 (by omega)
    omega
  have hsum_pos_d : ∀ d ∈ Nat.digits B (x + y), 1 ≤ d := by
    intro d hd
    by_contra! h0
    have hd0 : d = 0 := by omega
    subst hd0
    exact hno0_xy hd
  have hz_sum_lb : L + 1 ≤ (Nat.digits B z).sum := by
    rw [hz_sum_eq]
    exact le_trans hsum_len_ge (list_len_le_sum_of_pos _ hsum_pos_d)
  have hxy_sum_lb : B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum := by
    have hmul : (B - 1) * L + L = B * L := by
      have : (B - 1) + 1 = B := by omega
      calc
        (B - 1) * L + L = (B - 1) * L + 1 * L := by rw [Nat.one_mul]
        _ = ((B - 1) + 1) * L := (Nat.add_mul (B - 1) 1 L).symm
        _ = B * L := by rw [this]
    omega
  -- Endpoint column-sum bounds
  have hL_eq : (L - 1) + 1 = L := by omega
  have hx_mono : x / B ^ (L - 1) ≤ x % B :=
    msb_le_lsb_of_sorted hB2 (by rwa [hL_eq]) (term_fixed B hB2 k)
  have hy_mono : y / B ^ (L - 1) ≤ y % B :=
    msb_le_lsb_of_sorted hB2 (by rwa [hL_eq]) (term_fixed B hB2 (k + 1))
  have hBm_pos : 0 < B ^ (L - 1) := pow_pos (by omega) _
  have hx_eq : x = B ^ (L - 1) * (x / B ^ (L - 1)) + x % B ^ (L - 1) :=
    (Nat.div_add_mod x (B ^ (L - 1))).symm
  have hy_eq : y = B ^ (L - 1) * (y / B ^ (L - 1)) + y % B ^ (L - 1) :=
    (Nat.div_add_mod y (B ^ (L - 1))).symm
  have hx_rem : x % B ^ (L - 1) < B ^ (L - 1) := Nat.mod_lt x hBm_pos
  have hy_rem : y % B ^ (L - 1) < B ^ (L - 1) := Nat.mod_lt y hBm_pos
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
  have hndiv : ¬ B ∣ x + y := by
    intro hdvd
    have hpos : x + y ≠ 0 := by
      have : 1 ≤ B ^ L := Nat.one_le_pow L B (by omega)
      omega
    have hmod0 : (x + y) % B = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hdig : Nat.digits B (x + y) = (x + y) % B :: Nat.digits B ((x + y) / B) :=
      Nat.digits_def' (by omega) (by omega)
    rw [hmod0] at hdig
    exact hno0_xy (by rw [hdig]; simp)
  have hlsb_sum : B + 1 ≤ x % B + y % B := by
    have hge : B ≤ x % B + y % B := by omega
    have hne : x % B + y % B ≠ B := by
      intro heq
      apply hndiv
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq, Nat.mod_self]
    omega
  -- Pre-record no-overflow & zero-free predecessor
  have hux_lt : u + x < B ^ L :=
    pre_record_no_overflow B k hB hk2 hrec hL_pos hx_len hy_len hmsb_sum hlsb_sum
  have hy_eq_ux : y = sortDigits B (u + x) := by
    have h1 : k + 1 = (k - 1) + 2 := by omega
    have h2 : k = (k - 1) + 1 := by omega
    change b B (k + 1) = sortDigits B (b B (k - 1) + b B k)
    rw [h1, b, ← h2, Nat.add_comm]
  have hno0_ux : 0 ∉ Nat.digits B (u + x) := by
    intro h0
    have hlt := sortDigits_length_lt_of_zero_mem B (u + x) hB2 h0
    have hux_len_le : (Nat.digits B (u + x)).length ≤ L :=
      digits_length_le_of_lt_pow B L (u + x) hB2 hux_lt
    rw [← hy_eq_ux] at hlt
    omega
  have hux_msb : u / B ^ (L - 1) + x / B ^ (L - 1) ≤ B - 1 := by
    have hu_le : B ^ (L - 1) * (u / B ^ (L - 1)) ≤ u := Nat.mul_div_le u (B ^ (L - 1))
    have hx_le : B ^ (L - 1) * (x / B ^ (L - 1)) ≤ x := Nat.mul_div_le x (B ^ (L - 1))
    have hpow : B ^ (L - 1) * B = B ^ L := by
      conv_rhs => rw [← hL_eq, pow_succ]
    by_contra! hgt
    have hmul : B ^ (L - 1) * B ≤ B ^ (L - 1) * (u / B ^ (L - 1) + x / B ^ (L - 1)) :=
      Nat.mul_le_mul_left (B ^ (L - 1)) (by omega)
    rw [Nat.mul_add, hpow] at hmul
    omega
  have hx_msb_le : x / B ^ (L - 1) ≤ B - 2 := by
    have hu_pos : 0 < u := b_pos B hB2 (k - 1) (by omega)
    have hx_msb_lt : x / B ^ (L - 1) < B := by
      rw [Nat.div_lt_iff_lt_mul hBm_pos]
      have hpow : B * B ^ (L - 1) = B ^ L := by
        conv_rhs => rw [← hL_eq, pow_succ']
      omega
    by_contra! hgt
    have hx_msb_eq : x / B ^ (L - 1) = B - 1 := by omega
    have hx_max := eq_pow_sub_one_of_msb_max hB2 (by rwa [hL_eq]) (term_fixed B hB2 k) hx_msb_eq
    rw [hL_eq] at hx_max
    omega
  have hy_msb_ge : 2 ≤ y / B ^ (L - 1) := by omega
  have hy_sum_le : (Nat.digits B y).sum ≤ (Nat.digits B u).sum + (Nat.digits B x).sum := by
    rw [hy_eq_ux, sortDigits_sum B (u + x) hB2]
    exact digits_sum_add_le B hB2 u x
  -- Record-term MSB = 1 and max-digit vanishing
  have hz_lt2 : z < 2 * B ^ L := by
    change sortDigits B (y + x) < 2 * B ^ L
    exact sortDigits_lt_mul_pow B L 2 (y + x) hB2 (by omega) (by omega) (by omega)
  have hz_ge : B ^ L ≤ z := by
    by_contra! hlt
    have := digits_length_le_of_lt_pow B L z hB2 hlt
    omega
  have hz_msb : z / B ^ L = 1 := by
    have hpos : 0 < B ^ L := pow_pos (by omega) L
    have h1 : 1 ≤ z / B ^ L := by
      rw [Nat.le_div_iff_mul_le hpos, Nat.one_mul]; exact hz_ge
    have h2 : z / B ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; omega
    omega
  have hz_max0 : (Nat.digits B z).count (B - 1) = 0 := by
    have hMne : B - 1 ≠ 0 := by omega
    have hcnt_eq : (Nat.digits B z).count (B - 1) = (Nat.digits B (x + y)).count (B - 1) := by
      change (Nat.digits B (sortDigits B (y + x))).count (B - 1) = _
      rw [Nat.add_comm, sortDigits_count B (B - 1) (x + y) hB2 hMne]
    rw [hcnt_eq]
    rcases consecutive_max_digit_exclusion B hB k with hx1 | hy1
    · have hxs_cnt : xs.count (B - 1) ≤ 1 := by
        rw [digitsAppend_count_ne_zero B L (B - 1) x hMne]; exact hx1
      have hxs_tail : ∀ a ∈ xs.tail, a ≤ B - 2 := by
        cases hxeq : xs with
        | nil => intro a ha; simp at ha
        | cons x0 xt =>
          rw [hxeq] at hxs_d hxs_p hxs_cnt
          exact tail_lt_max_of_count_le_one B hB x0 xt hxs_d hxs_p hxs_cnt
      have h0 := add_carry_count_max_zero B hB L xs ys 0 hxs_len hys_len hxs_d hys_d
        (fun h => by omega) (fun _ => hxs_tail) hxs_p hys_p (by omega)
        (by simpa [hxs_val, hys_val] using hsum_ge)
      simpa [hxs_val, hys_val] using h0
    · have hys_cnt : ys.count (B - 1) ≤ 1 := by
        rw [digitsAppend_count_ne_zero B L (B - 1) y hMne]; exact hy1
      have hys_tail : ∀ a ∈ ys.tail, a ≤ B - 2 := by
        cases hyeq : ys with
        | nil => intro a ha; simp at ha
        | cons y0 yt =>
          rw [hyeq] at hys_d hys_p hys_cnt
          exact tail_lt_max_of_count_le_one B hB y0 yt hys_d hys_p hys_cnt
      have h0 := add_carry_count_max_zero B hB L ys xs 0 hys_len hxs_len hys_d hxs_d
        (fun h => by omega) (fun _ => hys_tail) hys_p hxs_p (by omega)
        (by simpa [hxs_val, hys_val, Nat.add_comm] using hsum_ge)
      simpa [hxs_val, hys_val, Nat.add_comm] using h0
  -- Upper bound on S(z) and S(x) + S(y)
  have hz_sum_ub : (Nat.digits B z).sum ≤ (B - 2) * L + 1 := by
    let dz := Nat.digits B z
    have hne : dz ≠ [] := by intro h; simp [dz, h] at hz_len
    have hsplit : dz.dropLast ++ [dz.getLast hne] = dz := List.dropLast_append_getLast hne
    have hdrop_len : dz.dropLast.length = L := by rw [List.length_dropLast]
    have hdrop_d : ∀ d ∈ dz.dropLast, d < B := by
      intro d hd
      have hmem : d ∈ Nat.digits B z := by
        change d ∈ dz
        rw [← hsplit]
        exact List.mem_append_left _ hd
      exact Nat.digits_lt_base hB2 hmem
    have hdrop_lt : Nat.ofDigits B dz.dropLast < B ^ L := by
      have := Nat.ofDigits_lt_base_pow_length hB2 hdrop_d
      rwa [hdrop_len] at this
    have hlast_eq : dz.getLast hne = 1 := by
      have hz' : z = Nat.ofDigits B dz.dropLast + B ^ L * dz.getLast hne := by
        have hof := Nat.ofDigits_digits B z
        change Nat.ofDigits B dz = z at hof
        rw [← hof]
        conv_lhs => rw [← hsplit]
        rw [Nat.ofDigits_append, hdrop_len, Nat.ofDigits_singleton]
      have hdiv : z / B ^ L = dz.getLast hne := by
        rw [hz', Nat.add_mul_div_left _ _ (pow_pos (by omega) L),
            Nat.div_eq_of_lt hdrop_lt, Nat.zero_add]
      omega
    have hdrop_le : ∀ d ∈ dz.dropLast, d ≤ B - 2 := by
      intro d hd
      have hmem : d ∈ Nat.digits B z := by
        change d ∈ dz
        rw [← hsplit]
        exact List.mem_append_left _ hd
      have hdB : d < B := Nat.digits_lt_base hB2 hmem
      have hne_max : d ≠ B - 1 := by
        intro heq; subst heq
        have hpos : 0 < (Nat.digits B z).count (B - 1) := List.count_pos_iff.mpr hmem
        omega
      omega
    have hdrop_sum : dz.dropLast.sum ≤ (B - 2) * L := by
      have := list_sum_le_of_all_le (B - 2) dz.dropLast hdrop_le
      rwa [hdrop_len] at this
    have hdz_sum : dz.sum = dz.dropLast.sum + 1 := by
      conv_lhs => rw [← hsplit]
      rw [List.sum_append, List.sum_singleton, hlast_eq]
    change dz.sum ≤ (B - 2) * L + 1
    omega
  have hxy_sum_ub : (Nat.digits B x).sum + (Nat.digits B y).sum ≤ (2 * B - 3) * L + 1 := by
    have hmul : (B - 2) * L + (B - 1) * L = (2 * B - 3) * L := by
      rw [← Nat.add_mul]
      congr 1; omega
    omega
  -- General Fibonacci post-record cooldown
  have hfib_cool : ∀ t : ℕ, Nat.fib (t + 2) ≤ B → b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L := by
    intro t
    induction t using Nat.twoStepInduction with
    | zero =>
      intro _
      simpa [Nat.fib] using hy_lt
    | one =>
      intro _
      simpa [Nat.fib] using hz_lt2
    | more t ih0 ih1 =>
      intro hfib
      have hfib_eq : Nat.fib (t + 2 + 2) = Nat.fib (t + 2) + Nat.fib (t + 1 + 2) := by
        rw [show t + 1 + 2 = t + 2 + 1 by omega]
        exact Nat.fib_add_two
      have hfib0_le : Nat.fib (t + 2) ≤ B := by omega
      have hfib1_le : Nat.fib (t + 1 + 2) ≤ B := by omega
      have h0 := ih0 hfib0_le
      have h1 := ih1 hfib1_le
      have hfib_pos : 1 ≤ Nat.fib (t + 2 + 2) := by
        have : 0 < Nat.fib (t + 2) := Nat.fib_pos.mpr (by omega)
        omega
      have hsum_fib : b B (k + 1 + (t + 1)) + b B (k + 1 + t) < Nat.fib (t + 2 + 2) * B ^ L := by
        rw [hfib_eq, Nat.add_mul]
        omega
      have hstep : b B (k + 1 + (t + 2)) = sortDigits B (b B (k + 1 + (t + 1)) + b B (k + 1 + t)) := by
        have hidx1 : k + 1 + (t + 2) = (k + 1 + t) + 2 := by omega
        have hidx2 : k + 1 + (t + 1) = (k + 1 + t) + 1 := by omega
        rw [hidx1, b, hidx2]
      rw [hstep]
      exact sortDigits_lt_mul_pow B L (Nat.fib (t + 2 + 2)) _ hB2 hfib_pos hfib hsum_fib
  exact ⟨hk2, hL_pos, hx_len, hy_len, hux_lt, hno0_ux, hno0_xy, hux_msb, hx_msb_le, hy_msb_ge,
    hmsb_sum, hlsb_sum, hz_msb, hz_max0, hcons, hxy_sum_lb, hxy_sum_ub, hy_sum_le, hfib_cool⟩

end A237671R3H2R2

namespace OMA.R_oeis_a237671_R3_H2_R2

open OMA.S_oeis_a237671 A237671R3H2R2

/-- Older-parent max-digit-sparse case (`B ≥ 17`): bounded parent digit-sum deficiency at every
record-length transition `k` where `x = b B k` has at most one digit equal to `B - 1`, equipped
with the full proved multi-step pre-record, record-term, and Fibonacci post-record cooldown
structural hypotheses. -/
def H1 : Prop := ∀ B : ℕ, 17 ≤ B → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  let u := OMA.S_oeis_a237671.b B (k - 1)
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let z := OMA.S_oeis_a237671.b B (k + 2)
  let L := (Nat.digits B z).length - 1
  2 ≤ k →
  1 ≤ L →
  (Nat.digits B x).length = L →
  (Nat.digits B y).length = L →
  (Nat.digits B x).count (B - 1) ≤ 1 →
  u + x < B ^ L →
  0 ∉ Nat.digits B (u + x) →
  0 ∉ Nat.digits B (x + y) →
  u / B ^ (L - 1) + x / B ^ (L - 1) ≤ B - 1 →
  x / B ^ (L - 1) ≤ B - 2 →
  2 ≤ y / B ^ (L - 1) →
  B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
  B + 1 ≤ x % B + y % B →
  z / B ^ L = 1 →
  (Nat.digits B z).count (B - 1) = 0 →
  B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
  (Nat.digits B x).sum + (Nat.digits B y).sum ≤ (2 * B - 3) * L + 1 →
  (Nat.digits B y).sum ≤ (Nat.digits B u).sum + (Nat.digits B x).sum →
  (∀ t : ℕ, Nat.fib (t + 2) ≤ B → OMA.S_oeis_a237671.b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L) →
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

/-- Newer-parent max-digit-sparse case (`B ≥ 17`): bounded parent digit-sum deficiency at every
record-length transition `k` where `y = b B (k + 1)` has at most one digit equal to `B - 1`,
equipped with the full proved multi-step pre-record, record-term, and Fibonacci post-record
cooldown structural hypotheses. -/
def H2 : Prop := ∀ B : ℕ, 17 ≤ B → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  let u := OMA.S_oeis_a237671.b B (k - 1)
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let z := OMA.S_oeis_a237671.b B (k + 2)
  let L := (Nat.digits B z).length - 1
  2 ≤ k →
  1 ≤ L →
  (Nat.digits B x).length = L →
  (Nat.digits B y).length = L →
  (Nat.digits B y).count (B - 1) ≤ 1 →
  u + x < B ^ L →
  0 ∉ Nat.digits B (u + x) →
  0 ∉ Nat.digits B (x + y) →
  u / B ^ (L - 1) + x / B ^ (L - 1) ≤ B - 1 →
  x / B ^ (L - 1) ≤ B - 2 →
  2 ≤ y / B ^ (L - 1) →
  B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
  B + 1 ≤ x % B + y % B →
  z / B ^ L = 1 →
  (Nat.digits B z).count (B - 1) = 0 →
  B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
  (Nat.digits B x).sum + (Nat.digits B y).sum ≤ (2 * B - 3) * L + 1 →
  (Nat.digits B y).sum ≤ (Nat.digits B u).sum + (Nat.digits B x).sum →
  (∀ t : ℕ, Nat.fib (t + 2) ≤ B → OMA.S_oeis_a237671.b B (k + 1 + t) < Nat.fib (t + 2) * B ^ L) →
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

theorem main : H1 → H2 → OMA.R_oeis_a237671_R3.H2 := by
  intro h1 h2 B hB
  by_cases hsmall : B ≤ 16
  · interval_cases B
    · exact h2_of_checkCycle 3  1   3   (by omega) (by decide) cycle_B3
    · exact h2_of_checkCycle 4  1   16  (by omega) (by decide) cycle_B4
    · exact h2_of_checkCycle 5  1   6   (by omega) (by decide) cycle_B5
    · exact h2_of_checkCycle 6  1   20  (by omega) (by decide) cycle_B6
    · exact h2_of_checkCycle 7  1   24  (by omega) (by decide) cycle_B7
    · exact h2_of_checkCycle 8  1   16  (by omega) (by decide) cycle_B8
    · exact h2_of_checkCycle 9  20  36  (by omega) (by decide) cycle_B9
    · exact h2_of_checkCycle 10 76  120 (by omega) (by decide) cycle_B10
    · exact h2_of_checkCycle 11 19  300 (by omega) (by decide) cycle_B11
    · exact h2_of_checkCycle 12 1   20  (by omega) (by decide) cycle_B12
    · exact h2_of_checkCycle 13 225 288 (by omega) (by decide) cycle_B13
    · exact h2_of_checkCycle 14 116 28  (by omega) (by decide) cycle_B14
    · exact h2_of_checkCycle 15 87  192 (by omega) (by decide) cycle_B15
    · exact h2_of_checkCycle 16 334 200 (by omega) (by decide) cycle_B16
  · have h17 : 17 ≤ B := by omega
    obtain ⟨D1, hD1⟩ := h1 B h17
    obtain ⟨D2, hD2⟩ := h2 B h17
    refine ⟨max D1 D2, fun k hrec => ?_⟩
    obtain ⟨hk2, hL, hxl, hyl, hux_lt, hno0_ux, hno0_xy, hux_msb, hx_msb_le, hy_msb_ge,
      hmsb, hlsb, hz_msb, hz_max0, hcons, hsum_lb, hsum_ub, hy_sum_le, hfib⟩ :=
      multi_step_record_structure B k hB hrec
    rcases consecutive_max_digit_exclusion B hB k with hx1 | hy1
    · obtain ⟨hdefx, hdefy⟩ := hD1 k hrec hk2 hL hxl hyl hx1 hux_lt hno0_ux hno0_xy
        hux_msb hx_msb_le hy_msb_ge hmsb hlsb hz_msb hz_max0 hsum_lb hsum_ub hy_sum_le hfib
      exact ⟨by omega, by omega⟩
    · obtain ⟨hdefx, hdefy⟩ := hD2 k hrec hk2 hL hxl hyl hy1 hux_lt hno0_ux hno0_xy
        hux_msb hx_msb_le hy_msb_ge hmsb hlsb hz_msb hz_max0 hsum_lb hsum_ub hy_sum_le hfib
      exact ⟨by omega, by omega⟩

end OMA.R_oeis_a237671_R3_H2_R2
