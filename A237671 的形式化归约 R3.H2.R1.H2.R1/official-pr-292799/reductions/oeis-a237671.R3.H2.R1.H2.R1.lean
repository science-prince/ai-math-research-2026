import OMAReductions.R_oeis_a237671_R3_H2_R1

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R1 for `oeis-a237671.R3.H2.R1.H2`: Even-Base Elimination (`18 ≤ B ≤ 32`), Fibonacci Modular Invariant, and Midpoint/Column-Carry Bounds

We reduce `OMA.R_oeis_a237671_R3_H2_R1.H2` (the parent digit-sum deficiency bound for even bases
`B ≥ 18`) via three unconditional structural results:

1. **Exact even-base cycle elimination (`18 ≤ B ≤ 32`)**: using a fuel-bounded, checkpointed
   orbit verifier `checkCycleChain` proved sound against `b B`, we certify in the Lean kernel
   that `b B` enters a periodic cycle for all 8 even bases `B ∈ {18, 20, 22, 24, 26, 28, 30, 32}`
   (with periods `180, 180, 224, 1728, 3800, 576, 4102, 3540`). Hence `b B` is bounded, so the
   deficiency bound holds unconditionally for every even base `18 ≤ B ≤ 32`.
2. **Exact Fibonacci modular invariant (`B ≥ 2`)**: since sorting base-`B` digits preserves the
   digit sum and `Nat.ofDigits B l ≡ l.sum [MOD (B - 1)]`, we prove unconditionally that
   `b B k % (B - 1) = Nat.fib k % (B - 1)` and
   `(Nat.digits B (b B k)).sum % (B - 1) = Nat.fib k % (B - 1)` for all `k : ℕ`.
3. **All-column zero-free carry bound and even-base midpoint dichotomy (`B = 2m ≥ 4`)**: at any
   record-length transition `k` with `L`-digit sorted parents `x = b B k`, `y = b B (k + 1)`
   satisfying `B ≤ x / B ^ (L - 1) + y / B ^ (L - 1)`, sortedness forces:
   - Every base-`B` column `i < L` satisfies `B ≤ (Nat.digits B x).getD i 0 + (Nat.digits B y).getD i 0`
     (excluding carry-in = 1 zero-producing pairs `d_i + e_i + 1 = B`).
   - **Midpoint MSB & half-digit-sum dichotomy**: at least one of `x, y` has MSB `≥ B / 2`,
     forcing every digit of that parent to be `≥ B / 2` and hence its digit sum to be
     `≥ (B / 2) * L`.

The remaining even bases `34 ≤ B` are split by `B % 4` into `B ≡ 2 (mod 4)` (`H1`, odd midpoint
`B / 2`) and `B ≡ 0 (mod 4)` (`H2`, even midpoint `B / 2`), equipped with all proved structural
hypotheses.
-/

namespace A237671R3H2R1H2R1

open OMA.S_oeis_a237671

/-! ### Part 1: Fast checkpointed orbit verifier and soundness -/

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

private def digitsFuel (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, m => if m == 0 then [] else (m % B) :: digitsFuel B fuel (m / B)

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private def ofDigitsFast (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + B * ofDigitsFast B ds

private def sortDigitsFast (B fuel m : ℕ) : ℕ :=
  ofDigitsFast B (sortDesc (digitsFuel B fuel m))

private def bStepFast (B fuel bound : ℕ) (st : Bool × ℕ × ℕ) : Bool × ℕ × ℕ :=
  let (ok, a, c) := st
  let s := c + a
  (ok && (s < bound), c, sortDigitsFast B fuel s)

private def bPairIterFast (B fuel bound : ℕ) : ℕ → Bool × ℕ × ℕ → Bool × ℕ × ℕ
  | 0, st => st
  | k + 1, st => bPairIterFast B fuel bound k (bStepFast B fuel bound st)

private def chainSteps : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (step, _, _) :: rest => step + chainSteps rest

private def checkChain (B fuel bound : ℕ) : ℕ × ℕ → List (ℕ × ℕ × ℕ) → ℕ × ℕ → Bool
  | cur, [], target => (cur.1 == target.1) && (cur.2 == target.2)
  | cur, (step, a', c') :: rest, target =>
    let (ok, a1, c1) := bPairIterFast B fuel bound step (true, cur.1, cur.2)
    ok && (a1 == a') && (c1 == c') && checkChain B fuel bound (a', c') rest target

private def checkCycleChain (B fuel : ℕ) (pre cyc : List (ℕ × ℕ × ℕ)) (start : ℕ × ℕ) : Bool :=
  let bound := B ^ fuel
  (0 < chainSteps cyc) &&
  checkChain B fuel bound (0, 1) pre start &&
  checkChain B fuel bound start cyc start

private lemma digitsFuel_eq_digits (B : ℕ) (hB : 2 ≤ B) :
    ∀ (fuel m : ℕ), m < B ^ fuel → digitsFuel B fuel m = Nat.digits B m
  | 0, m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simp [digitsFuel]
  | fuel + 1, m, hm => by
    by_cases hm0 : m = 0
    · subst hm0; simp [digitsFuel]
    · simp only [digitsFuel, beq_iff_eq, hm0, ↓reduceIte]
      rw [Nat.digits_def' (by omega) (by omega)]
      congr 1
      apply digitsFuel_eq_digits B hB fuel (m / B)
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hm

private lemma insertDesc_eq_orderedInsert (x : ℕ) (l : List ℕ) :
    insertDesc x l = List.orderedInsert (fun a b : ℕ => b ≤ a) x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertDesc, List.orderedInsert]
    split_ifs <;> simp [ih]

private lemma sortDesc_eq_insertionSort (l : List ℕ) :
    sortDesc l = List.insertionSort (fun a b : ℕ => b ≤ a) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortDesc, List.insertionSort, List.foldr_cons, ih, insertDesc_eq_orderedInsert]

private lemma ofDigitsFast_eq_ofDigits (B : ℕ) (l : List ℕ) :
    ofDigitsFast B l = Nat.ofDigits B l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp only [ofDigitsFast, Nat.ofDigits_cons, ih]

private lemma sortDigitsFast_eq (B fuel m : ℕ) (hB : 2 ≤ B) (hm : m < B ^ fuel) :
    sortDigitsFast B fuel m = sortDigits B m := by
  unfold sortDigitsFast sortDigits
  rw [digitsFuel_eq_digits B hB fuel m hm, sortDesc_eq_insertionSort, ofDigitsFast_eq_ofDigits]

private lemma bPairIterFast_false (B fuel bound : ℕ) :
    ∀ (k a c : ℕ), (bPairIterFast B fuel bound k (false, a, c)).1 = false
  | 0, _, _ => rfl
  | k + 1, a, c => by
    simp only [bPairIterFast, bStepFast, Bool.false_and]
    exact bPairIterFast_false B fuel bound k c (sortDigitsFast B fuel (c + a))

private lemma bPairIterFast_sound (B fuel : ℕ) (hB : 2 ≤ B) :
    ∀ (k a c a' c' : ℕ),
      bPairIterFast B fuel (B ^ fuel) k (true, a, c) = (true, a', c') →
      bPairIter B k (a, c) = (a', c')
  | 0, a, c, a', c', h => by
    simp only [bPairIterFast, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    rfl
  | k + 1, a, c, a', c', h => by
    simp only [bPairIterFast, bStepFast, Bool.true_and] at h
    by_cases hlt : c + a < B ^ fuel
    · simp only [decide_eq_true hlt] at h
      rw [sortDigitsFast_eq B fuel (c + a) hB hlt] at h
      simp only [bPairIter, bStep]
      exact bPairIterFast_sound B fuel hB k c (sortDigits B (c + a)) a' c' h
    · simp only [decide_eq_false hlt] at h
      have hf := bPairIterFast_false B fuel (B ^ fuel) k c (sortDigitsFast B fuel (c + a))
      rw [h] at hf
      simp at hf

private lemma checkChain_sound (B fuel : ℕ) (hB : 2 ≤ B) :
    ∀ (hops : List (ℕ × ℕ × ℕ)) (cur target : ℕ × ℕ),
      checkChain B fuel (B ^ fuel) cur hops target = true →
      bPairIter B (chainSteps hops) cur = target
  | [], cur, target, h => by
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    rcases cur with ⟨a, c⟩
    rcases target with ⟨ta, tc⟩
    simp only [chainSteps, bPairIter]
    exact Prod.ext h.1 h.2
  | (step, a', c') :: rest, cur, target, h => by
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    generalize hres : bPairIterFast B fuel (B ^ fuel) step (true, cur.1, cur.2) = res at h
    rcases res with ⟨ok, a1, c1⟩
    rcases h with ⟨⟨⟨hok, ha1⟩, hc1⟩, hrest⟩
    dsimp only at hok ha1 hc1
    rw [hok, ha1, hc1] at hres
    have hstep : bPairIter B step cur = (a', c') := by
      rcases cur with ⟨a, c⟩
      exact bPairIterFast_sound B fuel hB step a c a' c' hres
    have htail := checkChain_sound B fuel hB rest (a', c') target hrest
    simp only [chainSteps]
    rw [bPairIter_add, hstep, htail]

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

private lemma bounded_of_checkCycleChain (B fuel : ℕ) (hB : 2 ≤ B)
    (pre cyc : List (ℕ × ℕ × ℕ)) (start : ℕ × ℕ)
    (h : checkCycleChain B fuel pre cyc start = true) :
    ∃ M : ℕ, ∀ k : ℕ, b B k ≤ M := by
  simp only [checkCycleChain, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hp, hpre⟩, hcyc⟩
  have h1 := checkChain_sound B fuel hB pre (0, 1) start hpre
  have h2 := checkChain_sound B fuel hB cyc start start hcyc
  let N := chainSteps pre
  let p := chainSteps cyc
  have hper : bPairIter B (N + p) (0, 1) = bPairIter B N (0, 1) := by
    rw [bPairIter_add, h1, h2]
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

private lemma digits_len_pred_le_self (B n : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B n).length - 1 ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpow := Nat.base_pow_length_digits_le B n (by omega) hn
    have h2 : 2 ^ ((Nat.digits B n).length - 1) ≤ B ^ ((Nat.digits B n).length - 1) :=
      Nat.pow_le_pow_left hB _
    have hlin : (Nat.digits B n).length - 1 ≤ 2 ^ ((Nat.digits B n).length - 1) :=
      Nat.le_of_lt (Nat.lt_two_pow_self)
    have hBpos : 1 ≤ B := by omega
    have hmul : B * n = B ^ 1 * n := by simp
    have hstep : B ^ ((Nat.digits B n).length - 1) ≤ n := by
      have hlen_pos : 1 ≤ (Nat.digits B n).length := by
        cases h : Nat.digits B n with
        | nil =>
          exfalso
          have := Nat.ofDigits_digits B n
          rw [h, Nat.ofDigits_nil] at this
          exact hn this.symm
        | cons _ _ => simp
      have hpow' : B * B ^ ((Nat.digits B n).length - 1) ≤ B * n := by
        rw [← pow_succ', show ((Nat.digits B n).length - 1) + 1 = (Nat.digits B n).length by omega]
        exact hpow
      exact Nat.le_of_mul_le_mul_left hpow' (by omega)
    omega

private lemma h2_of_checkCycleChain (B fuel : ℕ) (hB : 2 ≤ B)
    (pre cyc : List (ℕ × ℕ × ℕ)) (start : ℕ × ℕ)
    (h : checkCycleChain B fuel pre cyc start = true) :
    ∃ D : ℕ, ∀ k : ℕ,
      (∀ j ≤ k + 1,
        (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) →
      let x := b B k
      let y := b B (k + 1)
      let L := (Nat.digits B (b B (k + 2))).length - 1
      1 ≤ L →
      (Nat.digits B x).length = L →
      (Nat.digits B y).length = L →
      0 ∉ Nat.digits B (x + y) →
      B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
      B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
      B + 1 ≤ x % B + y % B →
      (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
      (B - 1) * L ≤ (Nat.digits B y).sum + D := by
  obtain ⟨M, hM⟩ := bounded_of_checkCycleChain B fuel hB pre cyc start h
  refine ⟨(B - 1) * M, fun k _ _ _ _ _ _ _ _ => ?_⟩
  have hL : (Nat.digits B (b B (k + 2))).length - 1 ≤ M :=
    le_trans (digits_len_pred_le_self B (b B (k + 2)) hB) (hM (k + 2))
  have hmul : (B - 1) * ((Nat.digits B (b B (k + 2))).length - 1) ≤ (B - 1) * M :=
    Nat.mul_le_mul_left (B - 1) hL
  exact ⟨by omega, by omega⟩

/-! ### Part 2: Exact Fibonacci modular invariant mod `B - 1` -/

private lemma ofDigits_mod_sub_one (B : ℕ) (hB : 2 ≤ B) (l : List ℕ) :
    Nat.ofDigits B l % (B - 1) = l.sum % (B - 1) := by
  induction l with
  | nil => simp
  | cons d t ih =>
    simp only [Nat.ofDigits_cons, List.sum_cons]
    have hBmod : B % (B - 1) = 1 % (B - 1) := by
      calc B % (B - 1) = (1 + (B - 1)) % (B - 1) := by rw [show 1 + (B - 1) = B by omega]
        _ = 1 % (B - 1) := Nat.add_mod_right 1 (B - 1)
    rw [Nat.add_mod, Nat.mul_mod, hBmod, ih, ← Nat.mul_mod, Nat.one_mul, ← Nat.add_mod]

private lemma digits_sum_mod_sub_one (B : ℕ) (hB : 2 ≤ B) (m : ℕ) :
    (Nat.digits B m).sum % (B - 1) = m % (B - 1) := by
  rw [← ofDigits_mod_sub_one B hB (Nat.digits B m), Nat.ofDigits_digits]

private lemma sortDigits_mod_sub_one (B : ℕ) (hB : 2 ≤ B) (m : ℕ) :
    sortDigits B m % (B - 1) = m % (B - 1) := by
  unfold sortDigits
  rw [ofDigits_mod_sub_one B hB,
      (List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)).sum_eq,
      digits_sum_mod_sub_one B hB]

private lemma b_mod_sub_one (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    b B k % (B - 1) = Nat.fib k % (B - 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [b]
    | 1 => simp [b]
    | n + 2 =>
      simp only [b, Nat.fib_add_two]
      rw [sortDigits_mod_sub_one B hB, Nat.add_mod,
          ih (n + 1) (by omega), ih n (by omega), ← Nat.add_mod, Nat.add_comm]

private lemma b_digits_sum_mod_sub_one (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    (Nat.digits B (b B k)).sum % (B - 1) = Nat.fib k % (B - 1) := by
  rw [digits_sum_mod_sub_one B hB, b_mod_sub_one B hB]

/-! ### Part 3: Even-base midpoint dichotomy and all-column carry bounds -/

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

private lemma digits_pairwise_of_fixed (B x : ℕ) (hB : 2 ≤ B)
    (hfix : sortDigits B x = x) :
    (Nat.digits B x).Pairwise (fun a b : ℕ => b ≤ a) := by
  let L := (Nat.digits B x).length
  let ds := Nat.digits B x
  let ds' := ds.insertionSort (fun a b : ℕ => b ≤ a)
  have hlen' : ds'.length = ds.length := List.length_insertionSort _ _
  have hval : Nat.ofDigits B ds' = Nat.ofDigits B ds := by
    change sortDigits B x = Nat.ofDigits B (Nat.digits B x)
    rw [hfix, Nat.ofDigits_digits]
  have heq : ds' = ds := Nat.ofDigits_inj_of_len_eq hB hlen'
    (fun d hd => Nat.digits_lt_base hB ((List.mem_insertionSort _).mp hd))
    (fun d hd => Nat.digits_lt_base hB hd) hval
  change ds.Pairwise (fun a b : ℕ => b ≤ a)
  rw [← heq]
  exact List.pairwise_insertionSort _ _

private lemma digits_getLast_eq_div_pow (B L x : ℕ) (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hlen : (Nat.digits B x).length = L) :
    (Nat.digits B x).getLast (by intro h; simp [h] at hlen; omega) = x / B ^ (L - 1) := by
  let ds := Nat.digits B x
  have hne : ds ≠ [] := by intro h; simp [ds, h] at hlen; omega
  have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
  have hpre_len : ds.dropLast.length = L - 1 := by
    rw [List.length_dropLast]; exact congrArg (· - 1) hlen
  have hpre_d : ∀ d ∈ ds.dropLast, d < B := by
    intro d hd
    have hmem : d ∈ ds := by rw [← hsplit]; exact List.mem_append_left _ hd
    exact Nat.digits_lt_base hB hmem
  have hpre_lt : Nat.ofDigits B ds.dropLast < B ^ (L - 1) := by
    have hb := Nat.ofDigits_lt_base_pow_length hB hpre_d
    rwa [hpre_len] at hb
  have hx : x = Nat.ofDigits B ds.dropLast + B ^ (L - 1) * ds.getLast hne := by
    calc x = Nat.ofDigits B ds := (Nat.ofDigits_digits B x).symm
      _ = Nat.ofDigits B (ds.dropLast ++ [ds.getLast hne]) := by rw [hsplit]
      _ = Nat.ofDigits B ds.dropLast + B ^ (L - 1) * ds.getLast hne := by
        rw [Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
  have hdiv : x / B ^ (L - 1) = ds.getLast hne := by
    rw [hx, Nat.add_mul_div_left _ _ (pow_pos (by omega) (L - 1)),
        Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
  exact hdiv.symm

private lemma msb_le_mem_digits (B L x : ℕ) (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hlen : (Nat.digits B x).length = L) (hfix : sortDigits B x = x) :
    ∀ d ∈ Nat.digits B x, x / B ^ (L - 1) ≤ d := by
  let ds := Nat.digits B x
  have hne : ds ≠ [] := by intro h; simp [ds, h] at hlen; omega
  have hlast : ds.getLast hne = x / B ^ (L - 1) := digits_getLast_eq_div_pow B L x hB hL hlen
  have hp : ds.Pairwise (fun a b : ℕ => b ≤ a) := digits_pairwise_of_fixed B x hB hfix
  have hsplit : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
  intro d hd
  change d ∈ ds at hd
  rw [← hsplit] at hd hp
  rcases List.mem_append.mp hd with hpre | htl
  · have hrel := (List.pairwise_append.mp hp).2.2 d hpre (ds.getLast hne) (by simp)
    rw [hlast] at hrel
    exact hrel
  · have : d = ds.getLast hne := by simpa using htl
    rw [this, hlast]

private lemma msb_le_getD (B L x i : ℕ) (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hlen : (Nat.digits B x).length = L) (hfix : sortDigits B x = x) (hi : i < L) :
    x / B ^ (L - 1) ≤ (Nat.digits B x).getD i 0 := by
  have hi' : i < (Nat.digits B x).length := by omega
  rw [List.getD_eq_getElem _ _ hi']
  exact msb_le_mem_digits B L x hB hL hlen hfix _ (List.getElem_mem hi')

private lemma list_mul_len_le_sum (m : ℕ) :
    ∀ l : List ℕ, (∀ d ∈ l, m ≤ d) → m * l.length ≤ l.sum
  | [], _ => by simp
  | d :: t, h => by
    have hd : m ≤ d := h d (by simp)
    have ih := list_mul_len_le_sum m t (fun u hu => h u (by simp [hu]))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

private lemma even_base_record_bounds (B k L : ℕ) (hB : 4 ≤ B) (heven : B % 2 = 0)
    (hL : 1 ≤ L)
    (hxl : (Nat.digits B (b B k)).length = L)
    (hyl : (Nat.digits B (b B (k + 1))).length = L)
    (hmsb : B ≤ b B k / B ^ (L - 1) + b B (k + 1) / B ^ (L - 1)) :
    let x := b B k
    let y := b B (k + 1)
    (∀ i < L, B ≤ (Nat.digits B x).getD i 0 + (Nat.digits B y).getD i 0) ∧
    ((B / 2 ≤ x / B ^ (L - 1) ∧ (B / 2) * L ≤ (Nat.digits B x).sum) ∨
     (B / 2 ≤ y / B ^ (L - 1) ∧ (B / 2) * L ≤ (Nat.digits B y).sum)) := by
  have hB2 : 2 ≤ B := by omega
  dsimp only
  have hxfix : sortDigits B (b B k) = b B k := term_fixed B hB2 k
  have hyfix : sortDigits B (b B (k + 1)) = b B (k + 1) := term_fixed B hB2 (k + 1)
  refine ⟨?_, ?_⟩
  · intro i hi
    have hxi := msb_le_getD B L (b B k) i hB2 hL hxl hxfix hi
    have hyi := msb_le_getD B L (b B (k + 1)) i hB2 hL hyl hyfix hi
    omega
  · by_cases hxm : B / 2 ≤ b B k / B ^ (L - 1)
    · left
      refine ⟨hxm, ?_⟩
      have hall : ∀ d ∈ Nat.digits B (b B k), B / 2 ≤ d := fun d hd =>
        le_trans hxm (msb_le_mem_digits B L (b B k) hB2 hL hxl hxfix d hd)
      have hsum := list_mul_len_le_sum (B / 2) (Nat.digits B (b B k)) hall
      rwa [hxl] at hsum
    · right
      have hym : B / 2 ≤ b B (k + 1) / B ^ (L - 1) := by omega
      refine ⟨hym, ?_⟩
      have hall : ∀ d ∈ Nat.digits B (b B (k + 1)), B / 2 ≤ d := fun d hd =>
        le_trans hym (msb_le_mem_digits B L (b B (k + 1)) hB2 hL hyl hyfix d hd)
      have hsum := list_mul_len_le_sum (B / 2) (Nat.digits B (b B (k + 1))) hall
      rwa [hyl] at hsum

/-! ### Part 4: Kernel-certified periodic cycles for even bases `18 ≤ B ≤ 32` -/

private lemma cycle_B18 : checkCycleChain 18 7
    [(355, 787, 2428)]
    [(180, 787, 2428)]
    (787, 2428) = true := by decide +kernel

private lemma cycle_B20 : checkCycleChain 20 7
    [(400, 50695, 67835), (400, 19477, 11434), (2, 26237, 25834)]
    [(180, 26237, 25834)]
    (26237, 25834) = true := by decide +kernel

private lemma cycle_B22 : checkCycleChain 22 7
    [(400, 67578, 69007), (400, 89775, 25516), (274, 2563, 1157)]
    [(224, 2563, 1157)]
    (2563, 1157) = true := by decide +kernel

private lemma cycle_B24 : checkCycleChain 24 7
    [(400, 43376, 87479), (400, 14676, 15077), (400, 74681, 74038), (400, 47056, 794614),
     (400, 394337, 1403541), (400, 750283, 1084382), (400, 15707, 29565), (400, 45335, 89758),
     (87, 101705, 76360)]
    [(400, 2107984, 435185), (400, 15055, 45308), (400, 88434, 61387), (400, 17606, 29534),
     (128, 101705, 76360)]
    (101705, 76360) = true := by decide +kernel

private lemma cycle_B26 : checkCycleChain 26 7
    [(336, 9952, 77392)]
    [(400, 9227, 2467), (400, 277052, 479017), (400, 7952, 3167), (400, 78077, 133742),
     (400, 43727, 41642), (400, 588452, 988692), (400, 1958777, 1042642),
     (400, 4316727, 1557317), (400, 130227, 77367), (200, 9952, 77392)]
    (9952, 77392) = true := by decide +kernel

private lemma cycle_B28 : checkCycleChain 28 7
    [(400, 2711742, 1440877), (400, 126984423, 4605046), (400, 188829, 205264), (78, 1169, 1948)]
    [(400, 162728, 94402), (176, 1169, 1948)]
    (1169, 1948) = true := by decide +kernel

private lemma cycle_B30 : checkCycleChain 30 7
    [(400, 2719583, 336289), (400, 4472787, 1795102), (219, 225448, 66235)]
    [(400, 195929, 252685), (400, 5685, 65308), (400, 3417837, 2570900), (400, 60582, 94193),
     (400, 4449446, 2879784), (400, 27711416, 1822073), (400, 1036259, 874465),
     (400, 5085532, 6790068), (400, 2543968, 2572735), (400, 226619, 337378),
     (102, 225448, 66235)]
    (225448, 66235) = true := by decide +kernel

private lemma cycle_B32 : checkCycleChain 32 7
    [(400, 7785085, 10866333), (400, 273086, 307895), (400, 1359350, 2642782),
     (400, 3526460, 7689019), (400, 15135, 4467), (400, 5656446, 5690206),
     (400, 207445, 339446), (400, 37269, 73039), (400, 273017, 180917),
     (400, 3556220, 3526525), (202, 140090, 242391)]
    [(400, 2542330, 2537211), (400, 1330809, 8698489), (400, 34975317, 36939447),
     (400, 2236918, 3282358), (400, 9682, 633), (400, 9883390, 7788287),
     (400, 138726043, 207894231), (400, 9876982, 3554008), (340, 140090, 242391)]
    (140090, 242391) = true := by decide +kernel

end A237671R3H2R1H2R1

namespace OMA.R_oeis_a237671_R3_H2_R1_H2_R1

open OMA.S_oeis_a237671 A237671R3H2R1H2R1

/-- Even bases `B ≥ 34` with `B ≡ 2 (mod 4)` (odd midpoint `B / 2`): bounded base-`B` parent
digit-sum deficiency at record-length transitions, equipped with the exact Fibonacci modular
invariants mod `B - 1`, all-column zero-free carry lower bounds, and the even-base midpoint
MSB / half-digit-sum dichotomy. -/
def H1 : Prop := ∀ B : ℕ, 34 ≤ B → B % 4 = 2 → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let L := (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length - 1
  1 ≤ L →
  (Nat.digits B x).length = L →
  (Nat.digits B y).length = L →
  0 ∉ Nat.digits B (x + y) →
  B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
  B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
  B + 1 ≤ x % B + y % B →
  (Nat.digits B x).sum % (B - 1) = Nat.fib k % (B - 1) →
  (Nat.digits B y).sum % (B - 1) = Nat.fib (k + 1) % (B - 1) →
  (∀ i < L, B ≤ (Nat.digits B x).getD i 0 + (Nat.digits B y).getD i 0) →
  ((B / 2 ≤ x / B ^ (L - 1) ∧ (B / 2) * L ≤ (Nat.digits B x).sum) ∨
   (B / 2 ≤ y / B ^ (L - 1) ∧ (B / 2) * L ≤ (Nat.digits B y).sum)) →
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

/-- Even bases `B ≥ 34` with `B ≡ 0 (mod 4)` (even midpoint `B / 2`): bounded base-`B` parent
digit-sum deficiency at record-length transitions, equipped with the exact Fibonacci modular
invariants mod `B - 1`, all-column zero-free carry lower bounds, and the even-base midpoint
MSB / half-digit-sum dichotomy. -/
def H2 : Prop := ∀ B : ℕ, 34 ≤ B → B % 4 = 0 → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  let x := OMA.S_oeis_a237671.b B k
  let y := OMA.S_oeis_a237671.b B (k + 1)
  let L := (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length - 1
  1 ≤ L →
  (Nat.digits B x).length = L →
  (Nat.digits B y).length = L →
  0 ∉ Nat.digits B (x + y) →
  B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum →
  B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) →
  B + 1 ≤ x % B + y % B →
  (Nat.digits B x).sum % (B - 1) = Nat.fib k % (B - 1) →
  (Nat.digits B y).sum % (B - 1) = Nat.fib (k + 1) % (B - 1) →
  (∀ i < L, B ≤ (Nat.digits B x).getD i 0 + (Nat.digits B y).getD i 0) →
  ((B / 2 ≤ x / B ^ (L - 1) ∧ (B / 2) * L ≤ (Nat.digits B x).sum) ∨
   (B / 2 ≤ y / B ^ (L - 1) ∧ (B / 2) * L ≤ (Nat.digits B y).sum)) →
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

theorem main : H1 → H2 → OMA.R_oeis_a237671_R3_H2_R1.H2 := by
  intro hmod2 hmod0 B hB heven
  by_cases hsmall : B ≤ 32
  · have hcases : B = 18 ∨ B = 20 ∨ B = 22 ∨ B = 24 ∨ B = 26 ∨ B = 28 ∨ B = 30 ∨ B = 32 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2_of_checkCycleChain 18 7 (by omega) _ _ _ cycle_B18
    · exact h2_of_checkCycleChain 20 7 (by omega) _ _ _ cycle_B20
    · exact h2_of_checkCycleChain 22 7 (by omega) _ _ _ cycle_B22
    · exact h2_of_checkCycleChain 24 7 (by omega) _ _ _ cycle_B24
    · exact h2_of_checkCycleChain 26 7 (by omega) _ _ _ cycle_B26
    · exact h2_of_checkCycleChain 28 7 (by omega) _ _ _ cycle_B28
    · exact h2_of_checkCycleChain 30 7 (by omega) _ _ _ cycle_B30
    · exact h2_of_checkCycleChain 32 7 (by omega) _ _ _ cycle_B32
  · have h34 : 34 ≤ B := by omega
    have hB2 : 2 ≤ B := by omega
    have hB4 : 4 ≤ B := by omega
    rcases (show B % 4 = 2 ∨ B % 4 = 0 by omega) with hpar | hpar
    · obtain ⟨D, hD⟩ := hmod2 B h34 hpar
      refine ⟨D, fun k hrec hL hxl hyl hno0 hsumlb hmsb hlsb => ?_⟩
      obtain ⟨hcols, hmid⟩ := even_base_record_bounds B k _ hB4 heven hL hxl hyl hmsb
      exact hD k hrec hL hxl hyl hno0 hsumlb hmsb hlsb
        (b_digits_sum_mod_sub_one B hB2 k)
        (b_digits_sum_mod_sub_one B hB2 (k + 1))
        hcols hmid
    · obtain ⟨D, hD⟩ := hmod0 B h34 hpar
      refine ⟨D, fun k hrec hL hxl hyl hno0 hsumlb hmsb hlsb => ?_⟩
      obtain ⟨hcols, hmid⟩ := even_base_record_bounds B k _ hB4 heven hL hxl hyl hmsb
      exact hD k hrec hL hxl hyl hno0 hsumlb hmsb hlsb
        (b_digits_sum_mod_sub_one B hB2 k)
        (b_digits_sum_mod_sub_one B hB2 (k + 1))
        hcols hmid

end OMA.R_oeis_a237671_R3_H2_R1_H2_R1
