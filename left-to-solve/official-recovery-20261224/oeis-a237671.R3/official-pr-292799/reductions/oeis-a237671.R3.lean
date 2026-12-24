import OMAStatements.S_oeis_a237671

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R3 for OEIS A237671: One-Sided Digit-Sum Drop Criterion

We reduce the eventual periodicity conjecture `OMA.S_oeis_a237671.main` for all bases `n ≥ 2`
to two independent structural properties for bases `B ≥ 3`:

- `H1` (Consecutive Max-Digit Exclusion): for every base `B ≥ 3` and every index `i`,
  at least one of `b B i` and `b B (i + 1)` contains at most one digit equal to `B - 1`.
- `H2` (Bounded Digit-Sum Drop at Record Lengths): for every base `B ≥ 3`, there exists a
  uniform bound `D` such that whenever `b B (k + 2)` achieves a strict new record digit length,
  neither parent's base-`B` digit sum exceeds the child's digit sum by more than `D`.

The reduction proves that for any sorted operands `x, y < B^L` whose sum overflows `B^L`,
all `L` base-`B` columns carry, yielding the exact identity
`S(x + y) + (B - 1) * L = S(x) + S(y)`. Combined with `H1`, `H2`, and the upper bound
`S(u) ≤ (B - 2) * L + T(u)` (where `T(u)` counts digits equal to `B - 1`), this forces
`b B j < B^(D + 2)` for all `j`, which implies eventual periodicity by pigeonhole on
consecutive pairs.
-/

namespace OMA.R_oeis_a237671_R3

open OMA.S_oeis_a237671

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

private theorem digitsAppend_pairwise_of_fixed (B L x : ℕ) (hB : 2 ≤ B)
    (hx : x < B ^ L) (hfix : sortDigits B x = x) :
    (Nat.digitsAppend B L x).Pairwise (fun a b : ℕ => b ≤ a) := by
  let ds := Nat.digitsAppend B L x
  let ds' := ds.insertionSort (fun a b : ℕ => b ≤ a)
  have hlen : ds.length = L := Nat.length_digitsAppend hB L hx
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

private theorem ofDigits_add_lt_pow_of_le (B x y : ℕ) (hB : 2 ≤ B) (hxy : x + y + 1 ≤ B) :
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

private theorem add_carry_sum_aux (B : ℕ) (hB : 2 ≤ B) :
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

private theorem list_sum_le_count_max (B : ℕ) (hB : 2 ≤ B) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < B) →
      ds.sum ≤ (B - 2) * ds.length + ds.count (B - 1)
  | [], _ => by simp
  | d :: t, hd => by
    have hdB : d < B := hd d (by simp)
    have ih := list_sum_le_count_max B hB t (fun u hu => hd u (by simp [hu]))
    simp only [List.sum_cons, List.length_cons, List.count_cons]
    by_cases hmax : d = B - 1
    · subst hmax
      simp only [beq_self_eq_true, ↓reduceIte]
      have : (B - 2) * (t.length + 1) = (B - 2) * t.length + (B - 2) := by ring
      omega
    · have hbeq : (d == B - 1) = false := beq_false_of_ne hmax
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have : (B - 2) * (t.length + 1) = (B - 2) * t.length + (B - 2) := by ring
      omega

private theorem digits_sum_le_of_lt_pow (B L u : ℕ) (hB : 2 ≤ B) (hu : u < B ^ L) :
    (Nat.digits B u).sum ≤ (B - 2) * L + (Nat.digits B u).count (B - 1) := by
  have h1 := list_sum_le_count_max B hB (Nat.digits B u) (fun d hd => Nat.digits_lt_base hB hd)
  have hlen := digits_length_le_of_lt_pow B L u hB hu
  have hmul : (B - 2) * (Nat.digits B u).length ≤ (B - 2) * L :=
    Nat.mul_le_mul_left (B - 2) hlen
  omega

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

/-- Consecutive max-digit exclusion: for every base `B ≥ 3` and every index `i`, at least
one of `b B i` and `b B (i + 1)` contains at most one base-`B` digit equal to `B - 1`. -/
def H1 : Prop := ∀ B : ℕ, 3 ≤ B → ∀ i : ℕ,
  (Nat.digits B (OMA.S_oeis_a237671.b B i)).count (B - 1) ≤ 1 ∨
  (Nat.digits B (OMA.S_oeis_a237671.b B (i + 1))).count (B - 1) ≤ 1

/-- One-sided digit-sum drop bound at record-length transitions: for every base `B ≥ 3`,
there exists `D` such that whenever `b B (k + 2)` achieves a strict new record digit length,
neither parent's base-`B` digit sum exceeds that of `b B (k + 2)` by more than `D`. -/
def H2 : Prop := ∀ B : ℕ, 3 ≤ B → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  (Nat.digits B (OMA.S_oeis_a237671.b B k)).sum ≤
    (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).sum + D ∧
  (Nat.digits B (OMA.S_oeis_a237671.b B (k + 1))).sum ≤
    (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).sum + D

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
  obtain ⟨D, hD⟩ := h2 B h3
  have hbound : ∀ n : ℕ, b B n < B ^ (D + 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 =>
        simp only [b]
        exact pow_pos (by omega) _
      | 1 =>
        simp only [b]
        have : 1 < B ^ 1 := by simp; omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      | k + 2 =>
        by_contra! hge
        have hlt_prev : ∀ j ≤ k + 1, b B j < B ^ (D + 2) :=
          fun j hj => ih j (by omega)
        have hlen_gt : D + 2 < (Nat.digits B (b B (k + 2))).length := by
          by_contra! hle
          have := lt_pow_of_digits_length_le B (D + 2) (b B (k + 2)) hB hle
          omega
        have hrec : ∀ j ≤ k + 1,
            (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length := by
          intro j hj
          have hle := digits_length_le_of_lt_pow B (D + 2) (b B j) hB (hlt_prev j hj)
          omega
        obtain ⟨hdrop0, hdrop1⟩ := hD k hrec
        have hx_lt : b B k < B ^ (D + 2) := hlt_prev k (by omega)
        have hy_lt : b B (k + 1) < B ^ (D + 2) := hlt_prev (k + 1) (by omega)
        have hsum_ge : B ^ (D + 2) ≤ b B k + b B (k + 1) := by
          by_contra! hsum_lt
          have hz_lt : b B (k + 2) < B ^ (D + 2) := by
            change sortDigits B (b B (k + 1) + b B k) < B ^ (D + 2)
            rw [Nat.add_comm]
            exact sortDigits_lt_pow B (D + 2) _ hB hsum_lt
          omega
        let xs := Nat.digitsAppend B (D + 2) (b B k)
        let ys := Nat.digitsAppend B (D + 2) (b B (k + 1))
        have hxs_val : Nat.ofDigits B xs = b B k := by
          simp [xs, Nat.digitsAppend, Nat.ofDigits_digits]
        have hys_val : Nat.ofDigits B ys = b B (k + 1) := by
          simp [ys, Nat.digitsAppend, Nat.ofDigits_digits]
        have hxs_sum : xs.sum = (Nat.digits B (b B k)).sum := by
          simp [xs, Nat.digitsAppend]
        have hys_sum : ys.sum = (Nat.digits B (b B (k + 1))).sum := by
          simp [ys, Nat.digitsAppend]
        have hcarry := add_carry_sum_aux B hB (D + 2) xs ys 0
          (Nat.length_digitsAppend hB (D + 2) hx_lt)
          (Nat.length_digitsAppend hB (D + 2) hy_lt)
          (Nat.lt_of_mem_digitsAppend hB (D + 2))
          (Nat.lt_of_mem_digitsAppend hB (D + 2))
          (digitsAppend_pairwise_of_fixed B (D + 2) (b B k) hB hx_lt (term_fixed B hB k))
          (digitsAppend_pairwise_of_fixed B (D + 2) (b B (k + 1)) hB hy_lt
            (term_fixed B hB (k + 1)))
          (by omega)
          (by simpa [hxs_val, hys_val] using hsum_ge)
        simp only [hxs_val, hys_val, hxs_sum, hys_sum, add_zero] at hcarry
        have hz_sum : (Nat.digits B (b B (k + 2))).sum =
            (Nat.digits B (b B k + b B (k + 1))).sum := by
          change (Nat.digits B (sortDigits B (b B (k + 1) + b B k))).sum = _
          rw [Nat.add_comm, sortDigits_sum B _ hB]
        rw [← hz_sum] at hcarry
        have hSx := digits_sum_le_of_lt_pow B (D + 2) (b B k) hB hx_lt
        have hSy := digits_sum_le_of_lt_pow B (D + 2) (b B (k + 1)) hB hy_lt
        have hmul_diff : (B - 1) * (D + 2) = (B - 2) * (D + 2) + (D + 2) := by
          have : B - 1 = (B - 2) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        rcases h1 B h3 k with hTx | hTy
        · omega
        · omega
  exact periodic_of_bounded B (B ^ (D + 2)) hbound

end OMA.R_oeis_a237671_R3
