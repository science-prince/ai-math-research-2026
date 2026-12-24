import OMAReductions.R_oeis_a237671_R3

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R1 for `oeis-a237671.R3.H2`: Small-Base Elimination (`3 ≤ B ≤ 16`), Universal-Carry Conservation, and Parent Digit-Sum Deficiency

We reduce `OMA.R_oeis_a237671_R3.H2` (the one-sided digit-sum drop bound at record-length
transitions for all bases `B ≥ 3`) via two unconditional structural results:

1. **Exact small-base elimination (`3 ≤ B ≤ 16`)**: using a tail-recursive pair iterator
   `bPairIter B k (0, 1) = (b B k, b B (k + 1))`, we certify in the Lean kernel that `b B`
   enters a periodic cycle for all 14 bases `3 ≤ B ≤ 16` (ternary through hexadecimal).
   Hence `b B` is bounded, so `R3.H2` holds unconditionally for every `3 ≤ B ≤ 16`.
2. **Exact record-transition structure and deficiency reformulation (`B ≥ 3`)**: at any
   record-length transition `k` where `z = b B (k + 2)` achieves a strict new record length
   `L + 1` (with `L ≥ 1`) over all `j ≤ k + 1`, we prove unconditionally:
   - **Zero-free sum**: `0 ∉ Nat.digits B (x + y)` and `¬ B ∣ x + y` (where `x = b B k`,
     `y = b B (k + 1)`), forcing the strengthened overflow bound `B ^ L + B ^ (L - 1) ≤ x + y`.
   - **Exact length alignment**: both parents have exact base-`B` digit length `L`,
     `(Nat.digits B x).length = L` and `(Nat.digits B y).length = L`.
   - **Universal-carry digit-sum conservation**:
     `(Nat.digits B z).sum + (B - 1) * L = (Nat.digits B x).sum + (Nat.digits B y).sum`,
     which eliminates `z` from the target inequality: the one-sided drop bound
     `S(x) ≤ S(z) + D ∧ S(y) ≤ S(z) + D` is equivalent to the **parent digit-sum deficiency
     bound** `(B - 1) * L ≤ S(x) + D ∧ (B - 1) * L ≤ S(y) + D`.
   - **Digit-sum and endpoint column-sum lower bounds**:
     `B * L + 1 ≤ S(x) + S(y)`, `B ≤ x / B ^ (L - 1) + y / B ^ (L - 1)`, and
     `B + 1 ≤ x % B + y % B`.

The remaining bases `17 ≤ B` are split by base parity into odd bases (`H1`) and even bases (`H2`),
formulated directly as parent digit-sum deficiency bounds equipped with the proved structural
hypotheses.
-/

namespace A237671R3H2R1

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

/-! ### Part 2: General structural lemmas for record-length transitions (`B ≥ 3`) -/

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
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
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
  have hds_eq : ds = ds.dropLast ++ [0] := by
    rw [← hlast0, hsplit]
  have hval : sortDigits B m = Nat.ofDigits B ds.dropLast := by
    change Nat.ofDigits B ds = Nat.ofDigits B ds.dropLast
    rw [hds_eq, Nat.ofDigits_append, Nat.ofDigits_singleton]
    simp
  have hdrop_d : ∀ d ∈ ds.dropLast, d < B := by
    intro d hd
    have hmem : d ∈ ds := by rw [hds_eq]; exact List.mem_append_left _ hd
    exact Nat.digits_lt_base hB (hperm.mem_iff.mp hmem)
  have hlt : sortDigits B m < B ^ ds.dropLast.length := by
    rw [hval]
    exact Nat.ofDigits_lt_base_pow_length hB hdrop_d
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

private lemma list_len_le_sum_of_pos :
    ∀ l : List ℕ, (∀ d ∈ l, 1 ≤ d) → l.length ≤ l.sum
  | [], _ => by simp
  | d :: t, h => by
    have hd : 1 ≤ d := h d (by simp)
    have ih := list_len_le_sum_of_pos t (fun u hu => h u (by simp [hu]))
    simp only [List.length_cons, List.sum_cons]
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
    have hrev : ∃ pre dlast, ds = pre ++ [dlast] := by
      refine ⟨ds.dropLast, ds.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨pre, dlast, hsplit⟩ := hrev
    have hpre_len : pre.length = m := by
      have : (pre ++ [dlast]).length = m + 1 := by rwa [← hsplit]
      simp at this
      exact this
    have hpre_lt : Nat.ofDigits B pre < B ^ m := by
      have hpre_d : ∀ d ∈ pre, d < B := fun d h => hd d (by rw [hsplit]; simp [h])
      have hb := Nat.ofDigits_lt_base_pow_length hB hpre_d
      rwa [hpre_len] at hb
    have hdiv : x / B ^ m = dlast := by
      have hx' : x = Nat.ofDigits B pre + B ^ m * dlast := by
        rw [← hval, hsplit, Nat.ofDigits_append, hpre_len, Nat.ofDigits_singleton]
      rw [hx', Nat.add_mul_div_left _ _ (pow_pos (by omega) m),
          Nat.div_eq_of_lt hpre_lt, Nat.zero_add]
    rw [hdiv, hmod]
    have hmem : dlast ∈ d0 :: tl := by
      rw [← hds, hsplit]
      simp
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact le_rfl
    · rw [hds] at hp
      exact (List.pairwise_cons.mp hp).1 dlast htl

/-- Structural package proved unconditionally at every record-length transition `k` for `B ≥ 3`. -/
private lemma record_transition_structure (B k : ℕ) (hB : 3 ≤ B)
    (hrec : ∀ j ≤ k + 1,
      (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) :
    let x := b B k
    let y := b B (k + 1)
    let z := b B (k + 2)
    let L := (Nat.digits B z).length - 1
    1 ≤ L ∧
    (Nat.digits B x).length = L ∧
    (Nat.digits B y).length = L ∧
    0 ∉ Nat.digits B (x + y) ∧
    (Nat.digits B z).sum + (B - 1) * L = (Nat.digits B x).sum + (Nat.digits B y).sum ∧
    B * L + 1 ≤ (Nat.digits B x).sum + (Nat.digits B y).sum ∧
    B ≤ x / B ^ (L - 1) + y / B ^ (L - 1) ∧
    B + 1 ≤ x % B + y % B := by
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
  have hsum_lt : x + y < B ^ (L + 1) := by
    have h2B : 2 * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right (B ^ L) (by omega)
    rw [← pow_succ'] at h2B
    omega
  have hsum_len_le : (Nat.digits B (x + y)).length ≤ L + 1 :=
    digits_length_le_of_lt_pow B (L + 1) (x + y) hB2 hsum_lt
  have hno0 : 0 ∉ Nat.digits B (x + y) := by
    intro h0
    have hlt := sortDigits_length_lt_of_zero_mem B (x + y) hB2 h0
    have hz_eq : z = sortDigits B (x + y) := by
      change sortDigits B (y + x) = sortDigits B (x + y)
      rw [Nat.add_comm]
    rw [← hz_eq] at hlt
    omega
  have hsum_strong : B ^ L + B ^ (L - 1) ≤ x + y := by
    by_contra! hlt
    exact hno0 (zero_mem_digits_of_lt_pow_add_prev B hB2 L (x + y) hL_pos hsum_ge hlt)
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
  -- Exact universal-carry digit-sum conservation
  let xs := Nat.digitsAppend B L x
  let ys := Nat.digitsAppend B L y
  have hxs_val : Nat.ofDigits B xs = x := by simp [xs, Nat.digitsAppend, Nat.ofDigits_digits]
  have hys_val : Nat.ofDigits B ys = y := by simp [ys, Nat.digitsAppend, Nat.ofDigits_digits]
  have hxs_sum : xs.sum = (Nat.digits B x).sum := by simp [xs, Nat.digitsAppend]
  have hys_sum : ys.sum = (Nat.digits B y).sum := by simp [ys, Nat.digitsAppend]
  have hcarry := add_carry_sum_aux B hB2 L xs ys 0
    (Nat.length_digitsAppend hB2 L hx_lt)
    (Nat.length_digitsAppend hB2 L hy_lt)
    (Nat.lt_of_mem_digitsAppend hB2 L)
    (Nat.lt_of_mem_digitsAppend hB2 L)
    (digitsAppend_pairwise_of_fixed B L x hB2 (term_fixed B hB2 k))
    (digitsAppend_pairwise_of_fixed B L y hB2 (term_fixed B hB2 (k + 1)))
    (by omega)
    (by simpa [hxs_val, hys_val] using hsum_ge)
  simp only [hxs_val, hys_val, hxs_sum, hys_sum, add_zero] at hcarry
  have hz_sum_eq : (Nat.digits B z).sum = (Nat.digits B (x + y)).sum := by
    change (Nat.digits B (sortDigits B (y + x))).sum = _
    rw [Nat.add_comm, sortDigits_sum B _ hB2]
  have hcons : (Nat.digits B z).sum + (B - 1) * L =
      (Nat.digits B x).sum + (Nat.digits B y).sum := by
    rwa [← hz_sum_eq] at hcarry
  -- Lower bound on S(x + y) and S(x) + S(y)
  have hsum_len_ge : L + 1 ≤ (Nat.digits B (x + y)).length := by
    by_contra! hlt
    have := lt_pow_of_digits_length_le B L (x + y) hB2 (by omega)
    omega
  have hsum_pos_d : ∀ d ∈ Nat.digits B (x + y), 1 ≤ d := by
    intro d hd
    by_contra! h0
    have hd0 : d = 0 := by omega
    subst hd0
    exact hno0 hd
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
  have hx_lt' : x < B ^ ((L - 1) + 1) := by rwa [hL_eq]
  have hy_lt' : y < B ^ ((L - 1) + 1) := by rwa [hL_eq]
  have hx_mono : x / B ^ (L - 1) ≤ x % B :=
    msb_le_lsb_of_sorted hB2 hx_lt' (term_fixed B hB2 k)
  have hy_mono : y / B ^ (L - 1) ≤ y % B :=
    msb_le_lsb_of_sorted hB2 hy_lt' (term_fixed B hB2 (k + 1))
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
    exact hno0 (by rw [hdig]; simp)
  have hlsb_sum : B + 1 ≤ x % B + y % B := by
    have hge : B ≤ x % B + y % B := by omega
    have hne : x % B + y % B ≠ B := by
      intro heq
      apply hndiv
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq, Nat.mod_self]
    omega
  exact ⟨hL_pos, hx_len, hy_len, hno0, hcons, hxy_sum_lb, hmsb_sum, hlsb_sum⟩

end A237671R3H2R1

namespace OMA.R_oeis_a237671_R3_H2_R1

open OMA.S_oeis_a237671 A237671R3H2R1

/-- Odd bases `B ≥ 17`: bounded base-`B` digit-sum deficiency `(B - 1) * L - S(u)` for both
`L`-digit parents at every record-length transition `k`, equipped with the proved structural
hypotheses (exact length alignment, zero-free sum, combined digit-sum lower bound, and
endpoint column-sum bounds). -/
def H1 : Prop := ∀ B : ℕ, 17 ≤ B → B % 2 = 1 → ∃ D : ℕ, ∀ k : ℕ,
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
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

/-- Even bases `B ≥ 17`: bounded base-`B` digit-sum deficiency `(B - 1) * L - S(u)` for both
`L`-digit parents at every record-length transition `k`, equipped with the proved structural
hypotheses (exact length alignment, zero-free sum, combined digit-sum lower bound, and
endpoint column-sum bounds). -/
def H2 : Prop := ∀ B : ℕ, 17 ≤ B → B % 2 = 0 → ∃ D : ℕ, ∀ k : ℕ,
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
  (B - 1) * L ≤ (Nat.digits B x).sum + D ∧
  (B - 1) * L ≤ (Nat.digits B y).sum + D

theorem main : H1 → H2 → OMA.R_oeis_a237671_R3.H2 := by
  intro hodd heven B hB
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
    rcases (show B % 2 = 1 ∨ B % 2 = 0 by omega) with hpar | hpar
    · obtain ⟨D, hD⟩ := hodd B h17 hpar
      refine ⟨D, fun k hrec => ?_⟩
      obtain ⟨hL, hxl, hyl, hno0, hcons, hsumlb, hmsb, hlsb⟩ :=
        record_transition_structure B k hB hrec
      obtain ⟨hdefx, hdefy⟩ := hD k hrec hL hxl hyl hno0 hsumlb hmsb hlsb
      exact ⟨by omega, by omega⟩
    · obtain ⟨D, hD⟩ := heven B h17 hpar
      refine ⟨D, fun k hrec => ?_⟩
      obtain ⟨hL, hxl, hyl, hno0, hcons, hsumlb, hmsb, hlsb⟩ :=
        record_transition_structure B k hB hrec
      obtain ⟨hdefx, hdefy⟩ := hD k hrec hL hxl hyl hno0 hsumlb hmsb hlsb
      exact ⟨by omega, by omega⟩

end OMA.R_oeis_a237671_R3_H2_R1
