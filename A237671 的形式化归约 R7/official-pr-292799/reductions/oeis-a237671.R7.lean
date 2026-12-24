import OMAStatements.S_oeis_a237671

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R7 for OEIS A237671: Exact Fibonacci-Threshold Dichotomy, Post-Threshold Symbolic Law, and Universal Leading-Digit Record Ceiling

We prove unconditionally for all bases `B ≥ 2` and `B ≥ 3` three structural laws governing
the sort-and-add Fibonacci sequence `b B`:

1. **Exact Pre-Threshold Fibonacci Law** (`b_eq_fib_of_lt`): for every base `B ≥ 2` and every
   `k` with `Nat.fib k < B`, we have `b B k = Nat.fib k`.
2. **Exact Fibonacci-Threshold Dichotomy & 4-Step Post-Threshold Symbolic Law**: for every
   base `B ≥ 3`, letting `m ≥ 4` be the unique threshold index with `Nat.fib (m - 1) < B ≤ Nat.fib m`:
   - If `B = Nat.fib m` (the infinite family of Fibonacci bases), then `b B m = 1` (exact collapse
     as the trailing zero vanishes upon sorting), and for `m ≥ 6`:
     `b B (m + 1) = Nat.fib (m - 1) + 1`,
     `b B (m + 2) = Nat.fib (m - 1) + 2`,
     `b B (m + 3) = B + Nat.fib (m - 3) + 3`.
   - If `B < Nat.fib m` (all non-Fibonacci bases), then `b B m = Nat.fib m` still holds
     (exact 2-digit sorted form `(1, Nat.fib m - B)`).
3. **Universal Record-Length Leading-Digit & Spacing Law** (`record_leading_digit_one`):
   for every `B ≥ 3`, `L ≥ 1`, and index `k` where `b B k < B ^ L`, `b B (k + 1) < B ^ L`,
   and `B ^ L ≤ b B (k + 2)`:
   - the new record term has leading digit `1` (`b B (k + 2) < 2 * B ^ L`) and exact digit length `L + 1`;
   - record lengths never occur at consecutive indices (`b B (k + 3) < B ^ (L + 1)`);
   - the parent sum is indivisible by `B` (`¬ B ∣ (b B k + b B (k + 1))`), satisfies the
     strengthened overflow bound `B ^ L + B ^ (L - 1) ≤ b B k + b B (k + 1)`, and forces both
     parents to have exact digit length `L` (`B ^ (L - 1) ≤ b B k` and `B ^ (L - 1) ≤ b B (k + 1)`).

Combining these universal laws with exact kernel cycle certification for all small bases `2 ≤ B ≤ 8`
(covering `F_4 = 3`, `F_5 = 5`, `F_6 = 8`, and non-Fibonacci bases `4, 6, 7`), we reduce
`OMA.S_oeis_a237671.main` to two post-threshold record-ceiling hypotheses:
- `H1`: for every Fibonacci base `B = Nat.fib m` (`m ≥ 7`), some digit-length ceiling `L ≥ 2`
  prevents record-length overflow for all `k ≥ m + 3`.
- `H2`: for every non-Fibonacci base `B ≥ 9` with threshold `Nat.fib (m - 1) < B < Nat.fib m`,
  some digit-length ceiling `L ≥ 2` prevents record-length overflow for all `k ≥ m`.
-/

namespace OMA.R_oeis_a237671_R7

open OMA.S_oeis_a237671

/-! ### Part 1: Basic `sortDigits` and `Nat.digits` lemmas -/

private theorem sortDigits_of_lt (B m : ℕ) (hm : m < B) :
    sortDigits B m = m := by
  by_cases h0 : m = 0
  · subst h0; simp [sortDigits]
  · unfold sortDigits
    rw [Nat.digits_of_lt B m h0 hm]
    simp [List.insertionSort]

private theorem sortDigits_base (B : ℕ) (hB : 2 ≤ B) :
    sortDigits B B = 1 := by
  unfold sortDigits
  have hd : Nat.digits B B = [0, 1] := by
    have h1 : B = 0 + B * 1 := by omega
    conv_lhs => arg 2; rw [h1]
    rw [Nat.digits_add B hB 0 1 (by omega) (Or.inr (by omega)),
      Nat.digits_of_lt B 1 (by omega) hB]
  rw [hd]
  simp [List.insertionSort, List.orderedInsert, Nat.ofDigits_cons]

private theorem sortDigits_base_add (B r : ℕ) (hB : 2 ≤ B) (hr1 : 1 ≤ r) (hrB : r < B) :
    sortDigits B (B + r) = B + r := by
  unfold sortDigits
  have hd : Nat.digits B (B + r) = [r, 1] := by
    have h1 : B + r = r + B * 1 := by omega
    rw [h1, Nat.digits_add B hB r 1 hrB (Or.inr (by omega)),
      Nat.digits_of_lt B 1 (by omega) hB]
  rw [hd]
  simp [List.insertionSort, hr1, Nat.ofDigits_cons]
  omega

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

private theorem sortDigits_lt_pow (B L m : ℕ) (hB : 2 ≤ B) (hm : m < B ^ L) :
    sortDigits B m < B ^ L := by
  unfold sortDigits
  have hlt := Nat.ofDigits_lt_base_pow_length (b := B)
    (l := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)) hB
    (fun d hd => Nat.digits_lt_base hB ((List.mem_insertionSort _).mp hd))
  rw [List.length_insertionSort] at hlt
  exact lt_of_lt_of_le hlt
    (Nat.pow_le_pow_right (by omega) (digits_length_le_of_lt_pow B L m hB hm))

/-! ### Part 2: Exact Pre-Threshold Fibonacci Law & Fibonacci-Threshold Dichotomy -/

/-- Exact pre-threshold Fibonacci law: for any base `B ≥ 2`, `b B k = Nat.fib k`
for every index `k` with `Nat.fib k < B`. -/
theorem b_eq_fib_of_lt (B : ℕ) :
    ∀ k : ℕ, Nat.fib k < B → b B k = Nat.fib k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro _; rfl
  | one => intro _; rfl
  | more k ih0 ih1 =>
    intro hlt
    have hfib : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hk0 : Nat.fib k < B := by omega
    have hk1 : Nat.fib (k + 1) < B := by omega
    rw [b, ih0 hk0, ih1 hk1, Nat.add_comm, ← hfib]
    exact sortDigits_of_lt B (Nat.fib (k + 2)) hlt

private theorem fib_ge_self_sub_one : ∀ n : ℕ, n ≤ Nat.fib (n + 1)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h1 := fib_ge_self_sub_one (n + 1)
    have h2 : 1 ≤ Nat.fib (n + 1) := by
      have : Nat.fib 1 ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega)
      simpa using this
    rw [Nat.fib_add_two]
    omega

/-- Every base `B ≥ 3` has a unique Fibonacci threshold `m ≥ 4` with
`Nat.fib (m - 1) < B ≤ Nat.fib m`. -/
theorem exists_fib_threshold (B : ℕ) (hB : 3 ≤ B) :
    ∃ m : ℕ, 4 ≤ m ∧ Nat.fib (m - 1) < B ∧ B ≤ Nat.fib m := by
  have hex : ∃ m : ℕ, B ≤ Nat.fib m := ⟨B + 1, fib_ge_self_sub_one B⟩
  let m := Nat.find hex
  have hm_ge : B ≤ Nat.fib m := Nat.find_spec hex
  have hm4 : 4 ≤ m := by
    by_contra! hlt
    have hle : Nat.fib m ≤ Nat.fib 3 := Nat.fib_mono (by omega)
    have h3 : Nat.fib 3 = 2 := by decide
    omega
  have hm_prev : Nat.fib (m - 1) < B := by
    have hnot : ¬ B ≤ Nat.fib (m - 1) := Nat.find_min hex (by omega)
    omega
  exact ⟨m, hm4, hm_prev, hm_ge⟩

private theorem fib_strict_mono_from_two (m : ℕ) (hm : 3 ≤ m) :
    Nat.fib (m - 1) < Nat.fib m := by
  have h1 : m = (m - 2) + 2 := by omega
  have h2 : (m - 2) + 1 = m - 1 := by omega
  have hpos : 1 ≤ Nat.fib (m - 2) := by
    have hle : Nat.fib 1 ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
    have hfib1 : Nat.fib 1 = 1 := by decide
    omega
  have hdecomp : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
    conv_lhs => rw [h1, Nat.fib_add_two, h2]
  omega

/-- Exact threshold collapse for Fibonacci bases: `b (Nat.fib m) m = 1` for all `m ≥ 4`. -/
theorem fib_base_collapse (m : ℕ) (hm : 4 ≤ m) :
    b (Nat.fib m) m = 1 := by
  have hB : 2 ≤ Nat.fib m := by
    have : Nat.fib 4 ≤ Nat.fib m := Nat.fib_mono hm
    have h4 : Nat.fib 4 = 3 := by decide
    omega
  have hm1 : Nat.fib (m - 1) < Nat.fib m := fib_strict_mono_from_two m (by omega)
  have hm2 : Nat.fib (m - 2) < Nat.fib m :=
    lt_of_le_of_lt (Nat.fib_mono (by omega)) hm1
  have hb1 : b (Nat.fib m) (m - 1) = Nat.fib (m - 1) := b_eq_fib_of_lt _ _ hm1
  have hb2 : b (Nat.fib m) (m - 2) = Nat.fib (m - 2) := b_eq_fib_of_lt _ _ hm2
  have hm_eq : m = (m - 2) + 2 := by omega
  have hm1_eq : (m - 2) + 1 = m - 1 := by omega
  have hsum : Nat.fib (m - 1) + Nat.fib (m - 2) = Nat.fib m := by
    conv_rhs => rw [hm_eq, Nat.fib_add_two]
    rw [hm1_eq, Nat.add_comm]
  conv_lhs => arg 2; rw [hm_eq]
  rw [b, hm1_eq, hb1, hb2, hsum]
  exact sortDigits_base (Nat.fib m) hB

/-- First post-threshold symbolic law for Fibonacci bases:
`b (Nat.fib m) (m + 1) = Nat.fib (m - 1) + 1` for all `m ≥ 5`. -/
theorem fib_base_post_one (m : ℕ) (hm : 5 ≤ m) :
    b (Nat.fib m) (m + 1) = Nat.fib (m - 1) + 1 := by
  have hm1 : Nat.fib (m - 1) < Nat.fib m := fib_strict_mono_from_two m (by omega)
  have hb1 : b (Nat.fib m) (m - 1) = Nat.fib (m - 1) := b_eq_fib_of_lt _ _ hm1
  have hbm : b (Nat.fib m) m = 1 := fib_base_collapse m (by omega)
  have hm_eq : m + 1 = (m - 1) + 2 := by omega
  have hm_mid : (m - 1) + 1 = m := by omega
  have hlt : 1 + Nat.fib (m - 1) < Nat.fib m := by
    have hdecomp : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega, Nat.fib_add_two,
        show (m - 2) + 1 = m - 1 by omega]
    have hge2 : 2 ≤ Nat.fib (m - 2) := by
      have : Nat.fib 3 ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
      have h3 : Nat.fib 3 = 2 := by decide
      omega
    omega
  conv_lhs => arg 2; rw [hm_eq]
  rw [b, hm_mid, hbm, hb1, sortDigits_of_lt _ _ hlt]
  omega

/-- Second post-threshold symbolic law for Fibonacci bases:
`b (Nat.fib m) (m + 2) = Nat.fib (m - 1) + 2` for all `m ≥ 6`. -/
theorem fib_base_post_two (m : ℕ) (hm : 6 ≤ m) :
    b (Nat.fib m) (m + 2) = Nat.fib (m - 1) + 2 := by
  have hbm : b (Nat.fib m) m = 1 := fib_base_collapse m (by omega)
  have hbm1 : b (Nat.fib m) (m + 1) = Nat.fib (m - 1) + 1 := fib_base_post_one m (by omega)
  have hlt : (Nat.fib (m - 1) + 1) + 1 < Nat.fib m := by
    have hdecomp : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega, Nat.fib_add_two,
        show (m - 2) + 1 = m - 1 by omega]
    have hge3 : 3 ≤ Nat.fib (m - 2) := by
      have : Nat.fib 4 ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
      have h4 : Nat.fib 4 = 3 := by decide
      omega
    omega
  rw [b, hbm1, hbm, sortDigits_of_lt _ _ hlt]

/-- Third post-threshold symbolic law for Fibonacci bases:
`b (Nat.fib m) (m + 3) = Nat.fib m + Nat.fib (m - 3) + 3` for all `m ≥ 6`. -/
theorem fib_base_post_three (m : ℕ) (hm : 6 ≤ m) :
    b (Nat.fib m) (m + 3) = Nat.fib m + Nat.fib (m - 3) + 3 := by
  have hB : 2 ≤ Nat.fib m := by
    have : Nat.fib 6 ≤ Nat.fib m := Nat.fib_mono hm
    have h6 : Nat.fib 6 = 8 := by decide
    omega
  have hbm1 : b (Nat.fib m) (m + 1) = Nat.fib (m - 1) + 1 := fib_base_post_one m (by omega)
  have hbm2 : b (Nat.fib m) (m + 2) = Nat.fib (m - 1) + 2 := fib_base_post_two m hm
  have hdecomp1 : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, Nat.fib_add_two,
      show (m - 2) + 1 = m - 1 by omega]
  have hdecomp2 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 3) + 2 by omega, Nat.fib_add_two,
      show (m - 3) + 1 = m - 2 by omega]
  have hsum : (Nat.fib (m - 1) + 2) + (Nat.fib (m - 1) + 1) =
      Nat.fib m + (Nat.fib (m - 3) + 3) := by omega
  have hrB : Nat.fib (m - 3) + 3 < Nat.fib m := by
    have hge5 : 5 ≤ Nat.fib (m - 1) := by
      have : Nat.fib 5 ≤ Nat.fib (m - 1) := Nat.fib_mono (by omega)
      have h5 : Nat.fib 5 = 5 := by decide
      omega
    have hle : Nat.fib (m - 3) ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
    omega
  rw [show m + 3 = (m + 1) + 2 by omega, b, hbm2, hbm1, hsum,
    sortDigits_base_add (Nat.fib m) (Nat.fib (m - 3) + 3) hB (by omega) hrB]
  omega

/-- Exact threshold persistence for non-Fibonacci bases: if `Nat.fib (m - 1) < B < Nat.fib m`
with `m ≥ 4`, then `b B m = Nat.fib m`. -/
theorem non_fib_threshold_eq_fib (B m : ℕ) (hm : 4 ≤ m)
    (hlo : Nat.fib (m - 1) < B) (hhi : B < Nat.fib m) :
    b B m = Nat.fib m := by
  have hB : 2 ≤ B := by
    have : Nat.fib 3 ≤ Nat.fib (m - 1) := Nat.fib_mono (by omega)
    have h3 : Nat.fib 3 = 2 := by decide
    omega
  have hm2 : Nat.fib (m - 2) < B := lt_of_le_of_lt (Nat.fib_mono (by omega)) hlo
  have hb1 : b B (m - 1) = Nat.fib (m - 1) := b_eq_fib_of_lt B (m - 1) hlo
  have hb2 : b B (m - 2) = Nat.fib (m - 2) := b_eq_fib_of_lt B (m - 2) hm2
  have hm_eq : m = (m - 2) + 2 := by omega
  have hm1_eq : (m - 2) + 1 = m - 1 := by omega
  have hsum : Nat.fib (m - 1) + Nat.fib (m - 2) = Nat.fib m := by
    conv_rhs => rw [hm_eq, Nat.fib_add_two]
    rw [hm1_eq, Nat.add_comm]
  have hlt2B : Nat.fib m < 2 * B := by omega
  have hr_eq : Nat.fib m = B + (Nat.fib m - B) := by omega
  conv_lhs => arg 2; rw [hm_eq]
  rw [b, hm1_eq, hb1, hb2, hsum, hr_eq,
    sortDigits_base_add B (Nat.fib m - B) hB (by omega) (by omega)]

/-! ### Part 3: Universal Record-Length Leading-Digit & Spacing Law -/

private theorem ofDigits_append_singleton (B : ℕ) (ds : List ℕ) (a : ℕ) :
    Nat.ofDigits B (ds ++ [a]) = Nat.ofDigits B ds + B ^ ds.length * a := by
  induction ds with
  | nil => simp [Nat.ofDigits_cons]
  | cons d t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, pow_succ', ih]
    ring

private theorem sorted_last_eq_of_mem_le (ds : List ℕ) (a : ℕ)
    (hpair : ds.Pairwise (fun u v : ℕ => v ≤ u))
    (hmem : a ∈ ds) (hle : ∀ d ∈ ds, a ≤ d) :
    ∃ init : List ℕ, ds = init ++ [a] := by
  cases hne : ds with
  | nil => subst hne; simp at hmem
  | cons _ _ =>
    rw [← hne]
    have hne' : ds ≠ [] := by rw [hne]; simp
    refine ⟨ds.dropLast, ?_⟩
    have hsplit := (List.dropLast_append_getLast hne').symm
    have hlast_le : ds.getLast hne' ≤ a := by
      have hp := hpair
      rw [hsplit] at hp
      have hall := (List.pairwise_append.mp hp).2.2
      rw [hsplit] at hmem
      rcases List.mem_append.mp hmem with hinit | hlast
      · exact hall a hinit (ds.getLast hne') (by simp)
      · simp at hlast; omega
    have hle_last : a ≤ ds.getLast hne' := hle _ (List.getLast_mem hne')
    have heq : ds.getLast hne' = a := by omega
    rw [← heq]
    exact hsplit

private theorem zero_not_mem_digits_of_record (B L m : ℕ) (hB : 2 ≤ B)
    (hm : m < B ^ (L + 1)) (hrec : B ^ L ≤ sortDigits B m) :
    0 ∉ Nat.digits B m := by
  intro h0
  let ds := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)
  have hlen : ds.length ≤ L + 1 := by
    rw [List.length_insertionSort]
    exact digits_length_le_of_lt_pow B (L + 1) m hB hm
  have hmem0 : 0 ∈ ds := (List.mem_insertionSort _).mpr h0
  obtain ⟨init, hinit⟩ := sorted_last_eq_of_mem_le ds 0
    (List.pairwise_insertionSort _ _) hmem0 (fun _ _ => Nat.zero_le _)
  have hinit_len : init.length ≤ L := by
    have := congrArg List.length hinit
    simp at this
    omega
  have hinit_lt : ∀ d ∈ init, d < B := fun d hd => by
    have hmem : d ∈ ds := by rw [hinit]; exact List.mem_append_left _ hd
    exact Nat.digits_lt_base hB ((List.mem_insertionSort _).mp hmem)
  have hval : sortDigits B m = Nat.ofDigits B init := by
    change Nat.ofDigits B ds = Nat.ofDigits B init
    rw [hinit, ofDigits_append_singleton]
    simp
  have hlt : Nat.ofDigits B init < B ^ L :=
    lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length hB hinit_lt)
      (Nat.pow_le_pow_right (by omega) hinit_len)
  omega

private theorem div_pow_mod_mem_digits (B m i : ℕ) (hB : 2 ≤ B)
    (hi : B ^ i ≤ m) :
    (m / B ^ i) % B ∈ Nat.digits B m := by
  induction i generalizing m with
  | zero =>
    have hm0 : m ≠ 0 := by simp at hi; omega
    rw [pow_zero, Nat.div_one, Nat.digits_def' (by omega) (by omega)]
    simp
  | succ i ih =>
    have hm0 : 0 < m := lt_of_lt_of_le (pow_pos (by omega) _) hi
    have hdiv_ge : B ^ i ≤ m / B := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      simpa [pow_succ] using hi
    rw [Nat.digits_def' (by omega) hm0]
    have hmem := ih (m / B) hdiv_ge
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hmem
    exact List.mem_cons_of_mem _ hmem

/-- Universal Record-Length Leading-Digit & Spacing Law: for every base `B ≥ 3`,
length `L ≥ 1`, and index `k` where `b B k < B ^ L`, `b B (k + 1) < B ^ L`, and
`B ^ L ≤ b B (k + 2)`:
1. `b B (k + 2) < 2 * B ^ L` (leading digit is `1`),
2. `(Nat.digits B (b B (k + 2))).length = L + 1`,
3. `b B (k + 3) < B ^ (L + 1)` (record lengths never occur consecutively),
4. `¬ B ∣ (b B k + b B (k + 1))`,
5. `B ^ L + B ^ (L - 1) ≤ b B k + b B (k + 1)`,
6. `B ^ (L - 1) ≤ b B k` and `B ^ (L - 1) ≤ b B (k + 1)`. -/
theorem record_leading_digit_one (B L k : ℕ) (hB : 3 ≤ B) (hL : 1 ≤ L)
    (hx : b B k < B ^ L) (hy : b B (k + 1) < B ^ L) (hz : B ^ L ≤ b B (k + 2)) :
    b B (k + 2) < 2 * B ^ L ∧
    (Nat.digits B (b B (k + 2))).length = L + 1 ∧
    b B (k + 3) < B ^ (L + 1) ∧
    ¬ B ∣ (b B k + b B (k + 1)) ∧
    B ^ L + B ^ (L - 1) ≤ b B k + b B (k + 1) ∧
    B ^ (L - 1) ≤ b B k ∧
    B ^ (L - 1) ≤ b B (k + 1) := by
  have hB2 : 2 ≤ B := by omega
  let s := b B k + b B (k + 1)
  have hs_eq : b B (k + 2) = sortDigits B s := by
    change sortDigits B (b B (k + 1) + b B k) = sortDigits B (b B k + b B (k + 1))
    rw [Nat.add_comm]
  have hs_lt_2 : s < 2 * B ^ L := by omega
  have hs_lt_pow : s < B ^ (L + 1) := by
    have : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right _ hB2
    rw [pow_succ']
    omega
  have hs_ge : B ^ L ≤ s := by
    by_contra! hlt
    have := sortDigits_lt_pow B L s hB2 hlt
    omega
  have h0_not : 0 ∉ Nat.digits B s :=
    zero_not_mem_digits_of_record B L s hB2 hs_lt_pow (by rwa [← hs_eq])
  have hndiv : ¬ B ∣ s := by
    intro hdvd
    have hs0 : 0 < s := lt_of_lt_of_le (pow_pos (by omega) _) hs_ge
    have hmod0 : s % B = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hmem : s % B ∈ Nat.digits B s := by
      rw [Nat.digits_def' (by omega) hs0]
      simp
    rw [hmod0] at hmem
    exact h0_not hmem
  -- Leading digit of s is 1, so 1 ∈ Nat.digits B s and all digits of s are ≥ 1
  have h1_mem : 1 ∈ Nat.digits B s := by
    have hmem := div_pow_mod_mem_digits B s L hB2 hs_ge
    have hdiv : s / B ^ L = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using hs_ge
      · simpa [two_mul] using hs_lt_2
    rw [hdiv, Nat.mod_eq_of_lt (by omega)] at hmem
    exact hmem
  -- Sorted digit list of s ends with 1, giving sortDigits B s < 2 * B ^ L
  let ds := (Nat.digits B s).insertionSort (fun a b : ℕ => b ≤ a)
  have hds_len : ds.length ≤ L + 1 := by
    rw [List.length_insertionSort]
    exact digits_length_le_of_lt_pow B (L + 1) s hB2 hs_lt_pow
  have hds_ge1 : ∀ d ∈ ds, 1 ≤ d := fun d hd => by
    have hmem : d ∈ Nat.digits B s := (List.mem_insertionSort _).mp hd
    by_contra! hlt
    have hd0 : d = 0 := by omega
    subst hd0
    exact h0_not hmem
  obtain ⟨init, hinit⟩ := sorted_last_eq_of_mem_le ds 1
    (List.pairwise_insertionSort _ _) ((List.mem_insertionSort _).mpr h1_mem) hds_ge1
  have hinit_len : init.length ≤ L := by
    have := congrArg List.length hinit
    simp at this
    omega
  have hinit_lt : ∀ d ∈ init, d < B := fun d hd => by
    have hmem : d ∈ ds := by rw [hinit]; exact List.mem_append_left _ hd
    exact Nat.digits_lt_base hB2 ((List.mem_insertionSort _).mp hmem)
  have hz_lt_2 : b B (k + 2) < 2 * B ^ L := by
    rw [hs_eq]
    change Nat.ofDigits B ds < 2 * B ^ L
    rw [hinit, ofDigits_append_singleton, mul_one]
    have h1 : Nat.ofDigits B init < B ^ init.length :=
      Nat.ofDigits_lt_base_pow_length hB2 hinit_lt
    have h2 : B ^ init.length ≤ B ^ L := Nat.pow_le_pow_right (by omega) hinit_len
    omega
  -- Exact digit length L + 1
  have hz_lt_pow : b B (k + 2) < B ^ (L + 1) := by
    have : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right _ hB2
    rw [pow_succ']
    omega
  have hz_len : (Nat.digits B (b B (k + 2))).length = L + 1 := by
    have hle := digits_length_le_of_lt_pow B (L + 1) (b B (k + 2)) hB2 hz_lt_pow
    have hge : L + 1 ≤ (Nat.digits B (b B (k + 2))).length := by
      by_contra! hlt
      have hlt_pow : b B (k + 2) < B ^ L :=
        lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    omega
  -- No consecutive record lengths: b B (k + 3) < B ^ (L + 1)
  have hz_next : b B (k + 3) < B ^ (L + 1) := by
    have hsum_next : b B (k + 2) + b B (k + 1) < B ^ (L + 1) := by
      have : 3 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right _ hB
      rw [pow_succ']
      omega
    exact sortDigits_lt_pow B (L + 1) _ hB2 hsum_next
  -- Strengthened overflow bound: B ^ L + B ^ (L - 1) ≤ s
  have hpow_split : B * B ^ (L - 1) = B ^ L := by
    rw [← pow_succ', show L - 1 + 1 = L by omega]
  have hs_ge_Lm1 : B ^ (L - 1) ≤ s := by
    have : B ^ (L - 1) ≤ B ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq_mem : (s / B ^ (L - 1)) % B ∈ Nat.digits B s :=
    div_pow_mod_mem_digits B s (L - 1) hB2 hs_ge_Lm1
  have hq_ne0 : (s / B ^ (L - 1)) % B ≠ 0 := fun h => h0_not (h ▸ hq_mem)
  have hq_ge : B ≤ s / B ^ (L - 1) := by
    rw [Nat.le_div_iff_mul_le (pow_pos (by omega) _), hpow_split]
    exact hs_ge
  have hq_ne_B : s / B ^ (L - 1) ≠ B := by
    intro heq
    rw [heq, Nat.mod_self] at hq_ne0
    exact hq_ne0 rfl
  have hq_ge_B1 : B + 1 ≤ s / B ^ (L - 1) := by omega
  have hs_strong : B ^ L + B ^ (L - 1) ≤ s := by
    have hmul : (B + 1) * B ^ (L - 1) ≤ (s / B ^ (L - 1)) * B ^ (L - 1) :=
      Nat.mul_le_mul_right _ hq_ge_B1
    have hdiv_le : (s / B ^ (L - 1)) * B ^ (L - 1) ≤ s := Nat.div_mul_le_self s _
    have hexpand : (B + 1) * B ^ (L - 1) = B ^ L + B ^ (L - 1) := by
      rw [Nat.add_mul, Nat.one_mul, hpow_split]
    omega
  exact ⟨hz_lt_2, hz_len, hz_next, hndiv, hs_strong, by omega, by omega⟩

/-! ### Part 4: Exact Kernel Cycle Certification for Small Bases (`2 ≤ B ≤ 8`) -/

private def bStep (B : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, sortDigits B (p.2 + p.1))

private def bPairIter (B : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k + 1, p => bPairIter B k (bStep B p)

private theorem bPairIter_step (B : ℕ) (k : ℕ) (p : ℕ × ℕ) :
    bPairIter B (k + 1) p = bStep B (bPairIter B k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (bStep B p)

private theorem bPairIter_add (B : ℕ) (m n : ℕ) (p : ℕ × ℕ) :
    bPairIter B (m + n) p = bPairIter B n (bPairIter B m p) := by
  induction m generalizing p with
  | zero => simp [bPairIter]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (bStep B p)

private theorem bPairIter_eq (B : ℕ) (k : ℕ) :
    bPairIter B k (0, 1) = (b B k, b B (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bPairIter_step, ih]
    rfl

private theorem repeat_tail (B i j : ℕ) (hi : b B i = b B j)
    (hi' : b B (i + 1) = b B (j + 1)) (t : ℕ) : b B (i + t) = b B (j + t) := by
  induction t using Nat.twoStepInduction with
  | zero => simpa using hi
  | one => exact hi'
  | more t ht ht' =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, b, b, ht]
    rw [Nat.add_assoc, Nat.add_assoc, ht']

private theorem periodic_of_cycle (B N p : ℕ) (hp : 0 < p)
    (hcyc : bPairIter B p (bPairIter B N (0, 1)) = bPairIter B N (0, 1)) :
    ∃ q : ℕ, 0 < q ∧ ∃ M : ℕ, ∀ k : ℕ, M ≤ k → b B (k + q) = b B k := by
  rw [← bPairIter_add, bPairIter_eq, bPairIter_eq] at hcyc
  have h0 : b B N = b B (N + p) := (congrArg Prod.fst hcyc).symm
  have h1 : b B (N + 1) = b B (N + p + 1) := (congrArg Prod.snd hcyc).symm
  refine ⟨p, hp, N, ?_⟩
  intro k hk
  have hh := repeat_tail B N (N + p) h0 h1 (k - N)
  rw [show N + (k - N) = k by omega, show N + p + (k - N) = k + p by omega] at hh
  exact hh.symm

private theorem periodic_base_2 :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b 2 (k + p) = b 2 k :=
  periodic_of_cycle 2 1 1 (by decide) rfl

private theorem periodic_base_3 :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b 3 (k + p) = b 3 k :=
  periodic_of_cycle 3 1 3 (by decide) rfl

private theorem periodic_base_4 :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b 4 (k + p) = b 4 k :=
  periodic_of_cycle 4 1 16 (by decide) rfl

private theorem periodic_base_5 :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b 5 (k + p) = b 5 k :=
  periodic_of_cycle 5 1 6 (by decide) rfl

private theorem periodic_base_6 :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b 6 (k + p) = b 6 k := by
  apply periodic_of_cycle 6 1 20 (by decide)
  have h0 : bPairIter 6 1 (0, 1) = (1, 1) := rfl
  have h1 : bPairIter 6 10 (1, 1) = (9, 4) := rfl
  have h2 : bPairIter 6 10 (9, 4) = (1, 1) := rfl
  rw [h0, show (20 : ℕ) = 10 + 10 by decide, bPairIter_add, h1, h2]

private theorem periodic_base_7 :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b 7 (k + p) = b 7 k := by
  apply periodic_of_cycle 7 1 24 (by decide)
  have h0 : bPairIter 7 1 (0, 1) = (1, 1) := rfl
  have h1 : bPairIter 7 12 (1, 1) = (11, 5) := rfl
  have h2 : bPairIter 7 12 (11, 5) = (1, 1) := rfl
  rw [h0, show (24 : ℕ) = 12 + 12 by decide, bPairIter_add, h1, h2]

private theorem periodic_base_8 :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b 8 (k + p) = b 8 k :=
  periodic_of_cycle 8 1 16 (by decide) rfl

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

/-! ### Part 5: Reduction Hypotheses and Main Theorem -/

/-- Post-threshold record-length ceiling for the infinite family of Fibonacci bases
`B = Nat.fib m` (`m ≥ 7`): there exists `L ≥ 2` such that no post-threshold index `k ≥ m + 3`
produces a length-`(L + 1)` leading-digit-`1` overflow from two length-`L` parents. -/
def H1 : Prop := ∀ m : ℕ, 7 ≤ m → ∃ L : ℕ, 2 ≤ L ∧ ∀ k : ℕ, m + 3 ≤ k →
  ¬ (Nat.fib m ^ (L - 1) ≤ OMA.S_oeis_a237671.b (Nat.fib m) k ∧
     OMA.S_oeis_a237671.b (Nat.fib m) k < Nat.fib m ^ L ∧
     Nat.fib m ^ (L - 1) ≤ OMA.S_oeis_a237671.b (Nat.fib m) (k + 1) ∧
     OMA.S_oeis_a237671.b (Nat.fib m) (k + 1) < Nat.fib m ^ L ∧
     ¬ Nat.fib m ∣ (OMA.S_oeis_a237671.b (Nat.fib m) k + OMA.S_oeis_a237671.b (Nat.fib m) (k + 1)) ∧
     Nat.fib m ^ L + Nat.fib m ^ (L - 1) ≤
       OMA.S_oeis_a237671.b (Nat.fib m) k + OMA.S_oeis_a237671.b (Nat.fib m) (k + 1) ∧
     Nat.fib m ^ L ≤ OMA.S_oeis_a237671.b (Nat.fib m) (k + 2) ∧
     OMA.S_oeis_a237671.b (Nat.fib m) (k + 2) < 2 * Nat.fib m ^ L)

/-- Post-threshold record-length ceiling for non-Fibonacci bases `B ≥ 9` with threshold
`Nat.fib (m - 1) < B < Nat.fib m`: there exists `L ≥ 2` such that no post-threshold index `k ≥ m`
produces a length-`(L + 1)` leading-digit-`1` overflow from two length-`L` parents. -/
def H2 : Prop := ∀ B m : ℕ, 9 ≤ B → 5 ≤ m → Nat.fib (m - 1) < B → B < Nat.fib m →
  ∃ L : ℕ, 2 ≤ L ∧ ∀ k : ℕ, m ≤ k →
  ¬ (B ^ (L - 1) ≤ OMA.S_oeis_a237671.b B k ∧
     OMA.S_oeis_a237671.b B k < B ^ L ∧
     B ^ (L - 1) ≤ OMA.S_oeis_a237671.b B (k + 1) ∧
     OMA.S_oeis_a237671.b B (k + 1) < B ^ L ∧
     ¬ B ∣ (OMA.S_oeis_a237671.b B k + OMA.S_oeis_a237671.b B (k + 1)) ∧
     B ^ L + B ^ (L - 1) ≤ OMA.S_oeis_a237671.b B k + OMA.S_oeis_a237671.b B (k + 1) ∧
     B ^ L ≤ OMA.S_oeis_a237671.b B (k + 2) ∧
     OMA.S_oeis_a237671.b B (k + 2) < 2 * B ^ L)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237671.main := by
  intro h1 h2 B hB
  by_cases hle8 : B ≤ 8
  · interval_cases B
    · exact periodic_base_2
    · exact periodic_base_3
    · exact periodic_base_4
    · exact periodic_base_5
    · exact periodic_base_6
    · exact periodic_base_7
    · exact periodic_base_8
  have hB9 : 9 ≤ B := by omega
  obtain ⟨m, hm4, hlo, hhi⟩ := exists_fib_threshold B (by omega)
  have hm7 : 7 ≤ m := by
    by_contra! hlt
    have hle : Nat.fib m ≤ Nat.fib 6 := Nat.fib_mono (by omega)
    have h6 : Nat.fib 6 = 8 := by decide
    omega
  rcases eq_or_lt_of_le hhi with rfl | hstrict
  · -- Fibonacci base family: B = Nat.fib m with m ≥ 7
    obtain ⟨L, hL2, hno⟩ := h1 m hm7
    have hbound : ∀ n : ℕ, b (Nat.fib m) n < Nat.fib m ^ L := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        match n with
        | 0 => simp only [b]; exact pow_pos (by omega) _
        | 1 =>
          simp only [b]
          have : 1 < Nat.fib m ^ 1 := by simp; omega
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
        | k + 2 =>
          by_contra! hge
          have hx : b (Nat.fib m) k < Nat.fib m ^ L := ih k (by omega)
          have hy : b (Nat.fib m) (k + 1) < Nat.fib m ^ L := ih (k + 1) (by omega)
          obtain ⟨hz2, _, _, hndiv, hs_strong, hxk, hyk⟩ :=
            record_leading_digit_one (Nat.fib m) L k (by omega) (by omega) hx hy hge
          -- Pre-threshold and post-threshold symbolic laws force k ≥ m + 3
          have hk_ge : m + 3 ≤ k := by
            have hB_le : Nat.fib m ≤ b (Nat.fib m) k := by
              have : Nat.fib m ^ 1 ≤ Nat.fib m ^ (L - 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              simp only [pow_one] at this
              omega
            by_contra! hk_lt
            have hlt_B : b (Nat.fib m) k < Nat.fib m := by
              by_cases hltm : k < m
              · have hfk : Nat.fib k < Nat.fib m :=
                  lt_of_le_of_lt (Nat.fib_mono (by omega)) hlo
                rw [b_eq_fib_of_lt (Nat.fib m) k hfk]
                exact hfk
              · by_cases hkm : k = m
                · rw [hkm, fib_base_collapse m (by omega)]
                  omega
                · by_cases hkm1 : k = m + 1
                  · rw [hkm1, fib_base_post_one m (by omega)]
                    have hdecomp : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
                      conv_lhs => rw [show m = (m - 2) + 2 by omega, Nat.fib_add_two,
                        show (m - 2) + 1 = m - 1 by omega]
                    have hge2 : 2 ≤ Nat.fib (m - 2) := by
                      have : Nat.fib 3 ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
                      have h3 : Nat.fib 3 = 2 := by decide
                      omega
                    omega
                  · have hkm2 : k = m + 2 := by omega
                    rw [hkm2, fib_base_post_two m (by omega)]
                    have hdecomp : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
                      conv_lhs => rw [show m = (m - 2) + 2 by omega, Nat.fib_add_two,
                        show (m - 2) + 1 = m - 1 by omega]
                    have hge3 : 3 ≤ Nat.fib (m - 2) := by
                      have : Nat.fib 4 ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
                      have h4 : Nat.fib 4 = 3 := by decide
                      omega
                    omega
            omega
          exact hno k hk_ge ⟨hxk, hx, hyk, hy, hndiv, hs_strong, hge, hz2⟩
    exact periodic_of_bounded (Nat.fib m) (Nat.fib m ^ L) hbound
  · -- Non-Fibonacci base family: Nat.fib (m - 1) < B < Nat.fib m with B ≥ 9
    obtain ⟨L, hL2, hno⟩ := h2 B m hB9 (by omega) hlo hstrict
    have hbound : ∀ n : ℕ, b B n < B ^ L := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        match n with
        | 0 => simp only [b]; exact pow_pos (by omega) _
        | 1 =>
          simp only [b]
          have : 1 < B ^ 1 := by simp; omega
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
        | k + 2 =>
          by_contra! hge
          have hx : b B k < B ^ L := ih k (by omega)
          have hy : b B (k + 1) < B ^ L := ih (k + 1) (by omega)
          obtain ⟨hz2, _, _, hndiv, hs_strong, hxk, hyk⟩ :=
            record_leading_digit_one B L k (by omega) (by omega) hx hy hge
          -- Pre-threshold Fibonacci law forces k ≥ m
          have hk_ge : m ≤ k := by
            have hB_le : B ≤ b B k := by
              have : B ^ 1 ≤ B ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
              simp only [pow_one] at this
              omega
            by_contra! hk_lt
            have hfk : Nat.fib k < B := lt_of_le_of_lt (Nat.fib_mono (by omega)) hlo
            rw [b_eq_fib_of_lt B k hfk] at hB_le
            omega
          exact hno k hk_ge ⟨hxk, hx, hyk, hy, hndiv, hs_strong, hge, hz2⟩
    exact periodic_of_bounded B (B ^ L) hbound

end OMA.R_oeis_a237671_R7
