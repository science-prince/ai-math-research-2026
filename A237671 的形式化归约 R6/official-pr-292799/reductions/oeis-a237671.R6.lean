import OMAStatements.S_oeis_a237671

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R6 for OEIS A237671: Deficit Functional & Carry/Zero-Deletion Dynamics

We reduce the eventual periodicity conjecture `OMA.S_oeis_a237671.main` for all bases `n ≥ 2`
using the base-`B` **digit deficit functional**
`Δ_B(x) := (B - 1) * (Nat.digits B x).length - (Nat.digits B x).sum`
and its exact carry and zero-deletion transformation law.

## Unconditional Structural Results Proved Here
1. **Exact Digit-Sum Carry Conservation** (`sortDigits_sum_carry`, for all `B ≥ 2` and all `x, y`):
   `S(sortDigits B (x + y)) + (B - 1) * carryCount B x y = S(x) + S(y)`.
2. **Exact Length Zero-Deletion Law** (`sortDigits_length_zero`, for all `B ≥ 2` and `0 < x + y`):
   `L(sortDigits B (x + y)) + zeroCount B (x + y) = max L(x) L(y) + topCarry B x y`.
3. **Exact Deficit Transformation Law** (`deficit_step_law`, for all `B ≥ 2` and `0 < x + y`):
   `Δ_B(sortDigits B (x + y)) + (B - 1) * (min L(x) L(y) + zeroCount B (x + y)) =`
   `Δ_B(x) + Δ_B(y) + (B - 1) * (carryCount B x y + topCarry B x y)`.
4. **Record-Jump Deficit Superadditivity & Upper Bound** (`record_jump_deficit_superadd`,
   `record_jump_deficit_upper`, for all `B ≥ 3`): whenever `b B (k + 2)` achieves a strict new
   record base-`B` digit length `L + 1` over all `j ≤ k + 1`, both parents have exact length `L ≥ 1`,
   all `L` columns carry with zero `0`-digits in `b B k + b B (k + 1)`, and
   - `Δ_B(b B (k + 2)) = Δ_B(b B k) + Δ_B(b B (k + 1)) + (B - 1)`,
   - `Δ_B(b B k) + Δ_B(b B (k + 1)) + 1 ≤ (B - 2) * L`.
5. **Exact Small-Base Elimination**: eventual periodicity is proved unconditionally for `B = 2`
   and `B = 3`.

## Reduction Hypotheses (`B ≥ 4`)
- `H1` (**Record-Pair Deficit Lower Bound**): at every strict record-length jump `k`,
  `L(b B k) - 1 ≤ Δ_B(b B k) + Δ_B(b B (k + 1))`.
- `H2` (**Uniform Record-Child Deficit Ceiling**): for every base `B ≥ 4`, there exists `D` such
  that `Δ_B(b B (k + 2)) ≤ D` at every strict record-length jump `k`.
-/

namespace OMA.R_oeis_a237671_R6

open OMA.S_oeis_a237671

/-- Base-`B` digit deficit: total distance of all base-`B` digits of `x` below `B - 1`. -/
private def deficit (B x : ℕ) : ℕ :=
  (B - 1) * (Nat.digits B x).length - (Nat.digits B x).sum

/-- Exact column-by-column carry count for padded equal-length base-`B` digit lists. -/
private def carryCountAux (B : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], [], _ => 0
  | a :: xt, b :: yt, c =>
    if B ≤ a + b + c then 1 + carryCountAux B xt yt 1
    else carryCountAux B xt yt 0
  | _, _, _ => 0

/-- Exact number of base-`B` carries produced when adding `x + y`. -/
private def carryCount (B x y : ℕ) : ℕ :=
  let M := max (Nat.digits B x).length (Nat.digits B y).length
  carryCountAux B (Nat.digitsAppend B M x) (Nat.digitsAppend B M y) 0

/-- Top-column overflow carry indicator (`1` if `x + y ≥ B ^ max L(x) L(y)`, else `0`). -/
private def topCarry (B x y : ℕ) : ℕ :=
  let M := max (Nat.digits B x).length (Nat.digits B y).length
  if B ^ M ≤ x + y then 1 else 0

/-- Number of zero digits in the base-`B` representation of `m`. -/
private def zeroCount (B m : ℕ) : ℕ :=
  (Nat.digits B m).count 0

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

private theorem list_sum_le_mul_length (B : ℕ) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < B) → ds.sum ≤ (B - 1) * ds.length
  | [], _ => by simp
  | d :: t, hd => by
    have hdB : d < B := hd d (by simp)
    have ih := list_sum_le_mul_length B t (fun u hu => hd u (by simp [hu]))
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.mul_succ]
    omega

private theorem digits_sum_le_mul_length (B x : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B x).sum ≤ (B - 1) * (Nat.digits B x).length :=
  list_sum_le_mul_length B (Nat.digits B x) (fun _ hd => Nat.digits_lt_base hB hd)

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

private theorem add_carryCountAux_sum (B : ℕ) (hB : 2 ≤ B) :
    ∀ (xs ys : List ℕ) (c : ℕ),
      xs.length = ys.length →
      (∀ a ∈ xs, a < B) → (∀ b ∈ ys, b < B) →
      c ≤ 1 →
      (Nat.digits B (Nat.ofDigits B xs + Nat.ofDigits B ys + c)).sum +
        (B - 1) * carryCountAux B xs ys c =
        xs.sum + ys.sum + c
  | [], [], c, _, _, _, hc => by
    simp only [Nat.ofDigits_nil, zero_add, List.sum_nil, carryCountAux, mul_zero, add_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
    · simp
    · simp [Nat.digits_of_lt B 1 (by decide) hB]
  | a :: xt, b :: yt, c, hlen, hxd, hyd, hc => by
    have hlen' : xt.length = yt.length := by simpa using hlen
    have haB : a < B := hxd a (by simp)
    have hbB : b < B := hyd b (by simp)
    by_cases hcarry : B ≤ a + b + c
    · let d := a + b + c - B
      let q := Nat.ofDigits B xt + Nat.ofDigits B yt + 1
      have hdecomp : Nat.ofDigits B (a :: xt) + Nat.ofDigits B (b :: yt) + c = d + B * q := by
        simp only [Nat.ofDigits_cons, d, q]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      have ih := add_carryCountAux_sum B hB xt yt 1 hlen'
        (fun u hu => hxd u (by simp [hu]))
        (fun v hv => hyd v (by simp [hv]))
        (le_refl 1)
      have hcc : carryCountAux B (a :: xt) (b :: yt) c = 1 + carryCountAux B xt yt 1 := by
        simp [carryCountAux, hcarry]
      rw [hdecomp, Nat.digits_add B hB d q (by omega) (Or.inr (by omega)), List.sum_cons, hcc]
      simp only [List.sum_cons]
      rw [Nat.mul_add, Nat.mul_one]
      change d + (Nat.digits B q).sum + ((B - 1) + (B - 1) * carryCountAux B xt yt 1) =
        a + xt.sum + (b + yt.sum) + c
      change (Nat.digits B q).sum + (B - 1) * carryCountAux B xt yt 1 = xt.sum + yt.sum + 1 at ih
      omega
    · let d := a + b + c
      let q := Nat.ofDigits B xt + Nat.ofDigits B yt
      have hdecomp : Nat.ofDigits B (a :: xt) + Nat.ofDigits B (b :: yt) + c = d + B * q := by
        simp only [Nat.ofDigits_cons, d, q]
        ring
      have ih := add_carryCountAux_sum B hB xt yt 0 hlen'
        (fun u hu => hxd u (by simp [hu]))
        (fun v hv => hyd v (by simp [hv]))
        (Nat.zero_le 1)
      have hcc : carryCountAux B (a :: xt) (b :: yt) c = carryCountAux B xt yt 0 := by
        simp [carryCountAux, hcarry]
      rw [hdecomp, hcc]
      simp only [List.sum_cons]
      change (Nat.digits B q).sum + (B - 1) * carryCountAux B xt yt 0 = xt.sum + yt.sum + 0 at ih
      by_cases hq : q = 0
      · rw [hq, mul_zero, add_zero]
        rw [hq, Nat.digits_zero, List.sum_nil, zero_add] at ih
        by_cases hd0 : d = 0
        · rw [hd0, Nat.digits_zero, List.sum_nil, zero_add]
          omega
        · rw [Nat.digits_of_lt B d hd0 (by omega), List.sum_cons, List.sum_nil, add_zero]
          omega
      · rw [Nat.digits_add B hB d q (by omega) (Or.inr hq), List.sum_cons]
        omega
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen

/-- **Exact Digit-Sum Carry Conservation Law**: for all `B ≥ 2` and all `x, y : ℕ`,
`S(sortDigits B (x + y)) + (B - 1) * carryCount B x y = S(x) + S(y)`. -/
private theorem sortDigits_sum_carry (B x y : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B (sortDigits B (x + y))).sum + (B - 1) * carryCount B x y =
      (Nat.digits B x).sum + (Nat.digits B y).sum := by
  let M := max (Nat.digits B x).length (Nat.digits B y).length
  have hx_lt : x < B ^ M :=
    lt_pow_of_digits_length_le B M x hB (le_max_left _ _)
  have hy_lt : y < B ^ M :=
    lt_pow_of_digits_length_le B M y hB (le_max_right _ _)
  let xs := Nat.digitsAppend B M x
  let ys := Nat.digitsAppend B M y
  have hxs_len : xs.length = M := Nat.length_digitsAppend hB M hx_lt
  have hys_len : ys.length = M := Nat.length_digitsAppend hB M hy_lt
  have hxs_val : Nat.ofDigits B xs = x := by simp [xs, Nat.digitsAppend, Nat.ofDigits_digits]
  have hys_val : Nat.ofDigits B ys = y := by simp [ys, Nat.digitsAppend, Nat.ofDigits_digits]
  have hxs_sum : xs.sum = (Nat.digits B x).sum := by simp [xs, Nat.digitsAppend]
  have hys_sum : ys.sum = (Nat.digits B y).sum := by simp [ys, Nat.digitsAppend]
  have hmain := add_carryCountAux_sum B hB xs ys 0 (hxs_len.trans hys_len.symm)
    (Nat.lt_of_mem_digitsAppend hB M) (Nat.lt_of_mem_digitsAppend hB M) (Nat.zero_le 1)
  rw [hxs_val, hys_val, hxs_sum, hys_sum, add_zero, add_zero] at hmain
  rw [sortDigits_sum B (x + y) hB]
  exact hmain

private theorem getLast_le_of_pairwise :
    ∀ (u : List ℕ), u.Pairwise (fun a b : ℕ => b ≤ a) → ∀ (hne : u ≠ []),
      ∀ d ∈ u, u.getLast hne ≤ d
  | [], _, hne, _, _ => (hne rfl).elim
  | [a], _, _, d, hd => by
    simp only [List.mem_singleton] at hd
    subst hd
    simp
  | a :: b :: r, hpw, _, d, hd => by
    simp only [List.getLast_cons (List.cons_ne_nil b r)]
    rcases List.mem_cons.mp hd with rfl | hdt
    · exact (List.pairwise_cons.mp hpw).1 _ (List.getLast_mem (List.cons_ne_nil b r))
    · exact getLast_le_of_pairwise (b :: r) (List.pairwise_cons.mp hpw).2
        (List.cons_ne_nil b r) d hdt

private theorem sortDigits_zero_free (B m : ℕ) (hB : 2 ≤ B) :
    0 ∉ Nat.digits B (sortDigits B m) := by
  let ds := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)
  have hds : ∀ d ∈ ds, d < B := fun d hd =>
    Nat.digits_lt_base hB ((List.mem_insertionSort _).mp hd)
  have he : Nat.digitsAppend B ds.length (sortDigits B m) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  have hpw_ds : ds.Pairwise (fun a b : ℕ => b ≤ a) := List.pairwise_insertionSort _ _
  rw [← he] at hpw_ds
  have hpw_u : (Nat.digits B (sortDigits B m)).Pairwise (fun a b : ℕ => b ≤ a) :=
    (List.pairwise_append.mp hpw_ds).1
  intro hmem
  have hne : Nat.digits B (sortDigits B m) ≠ [] := List.ne_nil_of_mem hmem
  have hlast_ne : (Nat.digits B (sortDigits B m)).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero B (by
      intro hz
      rw [hz, Nat.digits_zero] at hne
      exact hne rfl)
  have h0 := getLast_le_of_pairwise _ hpw_u hne 0 hmem
  omega

private theorem sortDigits_length_eq (B m : ℕ) (hB : 2 ≤ B) :
    (Nat.digits B (sortDigits B m)).length + zeroCount B m = (Nat.digits B m).length := by
  let ds := (Nat.digits B m).insertionSort (fun a b : ℕ => b ≤ a)
  have hds : ∀ d ∈ ds, d < B := fun d hd =>
    Nat.digits_lt_base hB ((List.mem_insertionSort _).mp hd)
  have he : Nat.digitsAppend B ds.length (sortDigits B m) = ds :=
    (Nat.setInvOn_digitsAppend_ofDigits hB ds.length).1 ⟨rfl, hds⟩
  have hperm := List.perm_insertionSort (fun a b : ℕ => b ≤ a) (Nat.digits B m)
  have hlen_ds : ds.length = (Nat.digits B m).length := hperm.length_eq
  have hcnt_ds : ds.count 0 = (Nat.digits B m).count 0 := hperm.count_eq 0
  have hcnt_u : (Nat.digits B (sortDigits B m)).count 0 = 0 :=
    List.count_eq_zero.mpr (sortDigits_zero_free B m hB)
  have hcnt := congrArg (fun l => l.count 0) he
  simp only [Nat.digitsAppend, List.count_append, List.count_replicate, beq_self_eq_true,
    ↓reduceIte, hcnt_u, zero_add] at hcnt
  have hlen := congrArg List.length he
  simp only [Nat.digitsAppend, List.length_append, List.length_replicate] at hlen
  unfold zeroCount
  omega

private theorem digits_length_add (B x y : ℕ) (hB : 2 ≤ B) (hpos : 0 < x + y) :
    (Nat.digits B (x + y)).length =
      max (Nat.digits B x).length (Nat.digits B y).length + topCarry B x y := by
  let M := max (Nat.digits B x).length (Nat.digits B y).length
  have hM_pos : 1 ≤ M := by
    by_contra! hM0
    have hLx : (Nat.digits B x).length = 0 := by omega
    have hLy : (Nat.digits B y).length = 0 := by omega
    have hx0 : x < B ^ 0 := lt_pow_of_digits_length_le B 0 x hB (by omega)
    have hy0 : y < B ^ 0 := lt_pow_of_digits_length_le B 0 y hB (by omega)
    simp at hx0 hy0
    omega
  have hx_lt : x < B ^ M := lt_pow_of_digits_length_le B M x hB (le_max_left _ _)
  have hy_lt : y < B ^ M := lt_pow_of_digits_length_le B M y hB (le_max_right _ _)
  have hsum_lt_succ : x + y < B ^ (M + 1) := by
    rw [pow_succ']
    have h2 : 2 * B ^ M ≤ B * B ^ M := Nat.mul_le_mul_right (B ^ M) hB
    omega
  have hsum_ge_pred : B ^ (M - 1) ≤ x + y := by
    rcases le_total (Nat.digits B x).length (Nat.digits B y).length with hxy | hyx
    · have hLy : (Nat.digits B y).length = M := (max_eq_right hxy).symm
      have hy_ne : y ≠ 0 := by
        intro hy0; subst hy0; simp at hLy; omega
      have hpow := Nat.base_pow_length_digits_le B y (by omega) hy_ne
      rw [hLy] at hpow
      have hmul : B ^ M = B * B ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
      rw [hmul] at hpow
      have hle : B ^ (M - 1) ≤ y := by
        by_contra! hlt
        have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < B)
        omega
      omega
    · have hLx : (Nat.digits B x).length = M := (max_eq_left hyx).symm
      have hx_ne : x ≠ 0 := by
        intro hx0; subst hx0; simp at hLx; omega
      have hpow := Nat.base_pow_length_digits_le B x (by omega) hx_ne
      rw [hLx] at hpow
      have hmul : B ^ M = B * B ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
      rw [hmul] at hpow
      have hle : B ^ (M - 1) ≤ x := by
        by_contra! hlt
        have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < B)
        omega
      omega
  unfold topCarry
  change (Nat.digits B (x + y)).length = M + if B ^ M ≤ x + y then 1 else 0
  split_ifs with hov
  · have hle := digits_length_le_of_lt_pow B (M + 1) (x + y) hB hsum_lt_succ
    have hge : M + 1 ≤ (Nat.digits B (x + y)).length := by
      by_contra! hlt
      have := lt_pow_of_digits_length_le B M (x + y) hB (by omega)
      omega
    omega
  · have hle := digits_length_le_of_lt_pow B M (x + y) hB (by omega)
    have hge : M ≤ (Nat.digits B (x + y)).length := by
      by_contra! hlt
      have := lt_pow_of_digits_length_le B (M - 1) (x + y) hB (by omega)
      omega
    omega

/-- **Exact Length Zero-Deletion Law**: for all `B ≥ 2` and `0 < x + y`,
`L(sortDigits B (x + y)) + zeroCount B (x + y) = max L(x) L(y) + topCarry B x y`. -/
private theorem sortDigits_length_zero (B x y : ℕ) (hB : 2 ≤ B) (hpos : 0 < x + y) :
    (Nat.digits B (sortDigits B (x + y))).length + zeroCount B (x + y) =
      max (Nat.digits B x).length (Nat.digits B y).length + topCarry B x y := by
  rw [sortDigits_length_eq B (x + y) hB, digits_length_add B x y hB hpos]

/-- **Exact Deficit Carry/Zero-Deletion Transformation Law**: for all `B ≥ 2` and `0 < x + y`,
`deficit B (sortDigits B (x + y)) + (B - 1) * (min L(x) L(y) + zeroCount B (x + y)) =`
`deficit B x + deficit B y + (B - 1) * (carryCount B x y + topCarry B x y)`. -/
private theorem deficit_step_law (B x y : ℕ) (hB : 2 ≤ B) (hpos : 0 < x + y) :
    deficit B (sortDigits B (x + y)) +
      (B - 1) * (min (Nat.digits B x).length (Nat.digits B y).length + zeroCount B (x + y)) =
      deficit B x + deficit B y + (B - 1) * (carryCount B x y + topCarry B x y) := by
  unfold deficit
  have hsum := sortDigits_sum_carry B x y hB
  have hlen := sortDigits_length_zero B x y hB hpos
  have hSx := digits_sum_le_mul_length B x hB
  have hSy := digits_sum_le_mul_length B y hB
  have hSz := digits_sum_le_mul_length B (sortDigits B (x + y)) hB
  have hminmax : min (Nat.digits B x).length (Nat.digits B y).length +
      max (Nat.digits B x).length (Nat.digits B y).length =
      (Nat.digits B x).length + (Nat.digits B y).length := min_add_max _ _
  have hmul1 : (B - 1) * ((Nat.digits B (sortDigits B (x + y))).length +
      (min (Nat.digits B x).length (Nat.digits B y).length + zeroCount B (x + y))) =
      (B - 1) * (Nat.digits B (sortDigits B (x + y))).length +
      (B - 1) * (min (Nat.digits B x).length (Nat.digits B y).length + zeroCount B (x + y)) :=
    Nat.mul_add _ _ _
  have hmul2 : (B - 1) * ((Nat.digits B x).length + (Nat.digits B y).length + topCarry B x y) =
      (B - 1) * (Nat.digits B x).length + (B - 1) * (Nat.digits B y).length +
      (B - 1) * topCarry B x y := by
    rw [Nat.mul_add, Nat.mul_add]
  have hmul3 : (B - 1) * (carryCount B x y + topCarry B x y) =
      (B - 1) * carryCount B x y + (B - 1) * topCarry B x y := Nat.mul_add _ _ _
  have hlen_eq : (Nat.digits B (sortDigits B (x + y))).length +
      (min (Nat.digits B x).length (Nat.digits B y).length + zeroCount B (x + y)) =
      (Nat.digits B x).length + (Nat.digits B y).length + topCarry B x y := by omega
  rw [hlen_eq] at hmul1
  omega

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

private theorem carryCountAux_eq_length_of_overflow (B : ℕ) (hB : 2 ≤ B) :
    ∀ (L : ℕ) (xs ys : List ℕ) (c : ℕ),
      xs.length = L → ys.length = L →
      (∀ a ∈ xs, a < B) → (∀ b ∈ ys, b < B) →
      xs.Pairwise (fun u v : ℕ => v ≤ u) →
      ys.Pairwise (fun u v : ℕ => v ≤ u) →
      c ≤ 1 →
      B ^ L ≤ Nat.ofDigits B xs + Nat.ofDigits B ys + c →
      carryCountAux B xs ys c = L
  | 0, [], [], _, _, _, _, _, _, _, _, _ => by simp [carryCountAux]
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
    have ih := carryCountAux_eq_length_of_overflow B hB n xt yt 1 hxt hyt
      (fun a ha => hxd a (by simp [ha]))
      (fun b hb => hyd b (by simp [hb]))
      (List.pairwise_cons.mp hxp).2
      (List.pairwise_cons.mp hyp).2
      (le_refl 1) hq_ge
    simp only [carryCountAux, hcarry, ↓reduceIte]
    omega
  | 0, _ :: _, _, _, hxl, _, _, _, _, _, _, _ => by simp at hxl
  | 0, [], _ :: _, _, _, hyl, _, _, _, _, _, _ => by simp at hyl
  | _ + 1, [], _, _, hxl, _, _, _, _, _, _, _ => by simp at hxl
  | _ + 1, _ :: _, [], _, _, hyl, _, _, _, _, _, _ => by simp at hyl

private theorem div_pow_mod_mem_digits (B : ℕ) (hB : 2 ≤ B) :
    ∀ (k m : ℕ), B ^ k ≤ m → (m / B ^ k) % B ∈ Nat.digits B m
  | 0, m, hm => by
    simp only [pow_zero] at hm
    simp only [pow_zero, Nat.div_one]
    rw [Nat.digits_def' (by omega) (by omega)]
    simp
  | k + 1, m, hm => by
    have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by omega) _) hm
    rw [Nat.digits_def' (by omega) hm_pos]
    apply List.mem_cons_of_mem
    have hpow : B * B ^ k ≤ m := by rwa [← pow_succ']
    have hdiv_ge : B ^ k ≤ m / B := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hpow)
    have ih := div_pow_mod_mem_digits B hB k (m / B) hdiv_ge
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at ih

private theorem zero_mem_digits_of_between (B M m : ℕ) (hB : 2 ≤ B) (hM : 1 ≤ M)
    (hge : B ^ M ≤ m) (hlt : m < B ^ M + B ^ (M - 1)) :
    0 ∈ Nat.digits B m := by
  have hBM : B ^ M = B * B ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have hge_pred : B ^ (M - 1) ≤ m :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hge
  have hmem := div_pow_mod_mem_digits B hB (M - 1) m hge_pred
  have hdiv : m / B ^ (M - 1) = B := by
    have hge' : B * B ^ (M - 1) ≤ m := by omega
    have hlt' : m < (B + 1) * B ^ (M - 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.div_eq_of_lt_le hge' hlt'
  rwa [hdiv, Nat.mod_self] at hmem

/-- **Record-Jump Deficit Superadditivity**: for `B ≥ 3`, whenever `b B (k + 2)` achieves a
strict new record base-`B` digit length over all `j ≤ k + 1`, both parents have exact length
`L ≥ 1`, `b B (k + 2)` has length `L + 1`, and
`deficit B (b B (k + 2)) = deficit B (b B k) + deficit B (b B (k + 1)) + (B - 1)`. -/
private theorem record_jump_deficit_superadd (B k : ℕ) (hB : 3 ≤ B)
    (hrec : ∀ j ≤ k + 1,
      (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) :
    (Nat.digits B (b B k)).length = (Nat.digits B (b B (k + 1))).length ∧
    (Nat.digits B (b B (k + 2))).length = (Nat.digits B (b B k)).length + 1 ∧
    deficit B (b B (k + 2)) =
      deficit B (b B k) + deficit B (b B (k + 1)) + (B - 1) := by
  have hB2 : 2 ≤ B := by omega
  have hz_eq : b B (k + 2) = sortDigits B (b B k + b B (k + 1)) := by
    change sortDigits B (b B (k + 1) + b B k) = sortDigits B (b B k + b B (k + 1))
    rw [Nat.add_comm]
  have hL1 : (Nat.digits B (b B 1)).length = 1 := by
    simp [b, Nat.digits_of_lt B 1 (by decide) hB2]
  have hLz_ge2 : 2 ≤ (Nat.digits B (b B (k + 2))).length := by
    have := hrec 1 (by omega)
    omega
  have hpos : 0 < b B k + b B (k + 1) := by
    by_contra! h0
    have hxy0 : b B k + b B (k + 1) = 0 := by omega
    have hz0 : b B (k + 2) = 0 := by rw [hz_eq, hxy0]; simp [sortDigits]
    rw [hz0, Nat.digits_zero] at hLz_ge2
    simp at hLz_ge2
  let M := max (Nat.digits B (b B k)).length (Nat.digits B (b B (k + 1))).length
  have hlen := sortDigits_length_zero B (b B k) (b B (k + 1)) hB2 hpos
  rw [← hz_eq] at hlen
  have hLx_lt : (Nat.digits B (b B k)).length < (Nat.digits B (b B (k + 2))).length :=
    hrec k (by omega)
  have hLy_lt : (Nat.digits B (b B (k + 1))).length < (Nat.digits B (b B (k + 2))).length :=
    hrec (k + 1) (by omega)
  have hM_lt : M < (Nat.digits B (b B (k + 2))).length := max_lt hLx_lt hLy_lt
  have htc_le : topCarry B (b B k) (b B (k + 1)) ≤ 1 := by
    unfold topCarry; dsimp only; split_ifs <;> omega
  have htc1 : topCarry B (b B k) (b B (k + 1)) = 1 := by omega
  have hZ0 : zeroCount B (b B k + b B (k + 1)) = 0 := by omega
  have hLz_eq : (Nat.digits B (b B (k + 2))).length = M + 1 := by omega
  have hM_ge1 : 1 ≤ M := by omega
  have hov : B ^ M ≤ b B k + b B (k + 1) := by
    unfold topCarry at htc1
    dsimp only at htc1
    split_ifs at htc1 with h
    exact h
  have hnot0 : 0 ∉ Nat.digits B (b B k + b B (k + 1)) := List.count_eq_zero.mp hZ0
  have hstrong : B ^ M + B ^ (M - 1) ≤ b B k + b B (k + 1) := by
    by_contra! hlt
    exact hnot0 (zero_mem_digits_of_between B M (b B k + b B (k + 1)) hB2 hM_ge1 hov hlt)
  have hx_lt : b B k < B ^ M := lt_pow_of_digits_length_le B M (b B k) hB2 (le_max_left _ _)
  have hy_lt : b B (k + 1) < B ^ M :=
    lt_pow_of_digits_length_le B M (b B (k + 1)) hB2 (le_max_right _ _)
  have hLx_eq : (Nat.digits B (b B k)).length = M := by
    have hle : (Nat.digits B (b B k)).length ≤ M := le_max_left _ _
    have hge : M ≤ (Nat.digits B (b B k)).length := by
      by_contra! hlt
      have hx_small := lt_pow_of_digits_length_le B (M - 1) (b B k) hB2 (by omega)
      omega
    omega
  have hLy_eq : (Nat.digits B (b B (k + 1))).length = M := by
    have hle : (Nat.digits B (b B (k + 1))).length ≤ M := le_max_right _ _
    have hge : M ≤ (Nat.digits B (b B (k + 1))).length := by
      by_contra! hlt
      have hy_small := lt_pow_of_digits_length_le B (M - 1) (b B (k + 1)) hB2 (by omega)
      omega
    omega
  have hcc : carryCount B (b B k) (b B (k + 1)) = M := by
    unfold carryCount
    change carryCountAux B (Nat.digitsAppend B M (b B k))
      (Nat.digitsAppend B M (b B (k + 1))) 0 = M
    exact carryCountAux_eq_length_of_overflow B hB2 M _ _ 0
      (Nat.length_digitsAppend hB2 M hx_lt)
      (Nat.length_digitsAppend hB2 M hy_lt)
      (Nat.lt_of_mem_digitsAppend hB2 M)
      (Nat.lt_of_mem_digitsAppend hB2 M)
      (digitsAppend_pairwise_of_fixed B M (b B k) hB2 hx_lt (term_fixed B hB2 k))
      (digitsAppend_pairwise_of_fixed B M (b B (k + 1)) hB2 hy_lt (term_fixed B hB2 (k + 1)))
      (Nat.zero_le 1)
      (by simpa [Nat.digitsAppend, Nat.ofDigits_digits] using hov)
  have hlaw := deficit_step_law B (b B k) (b B (k + 1)) hB2 hpos
  rw [← hz_eq, hLx_eq, hLy_eq, min_self, hZ0, add_zero, hcc, htc1, Nat.mul_add, Nat.mul_one] at hlaw
  refine ⟨hLx_eq.trans hLy_eq.symm, by omega, by omega⟩

private theorem length_le_sum_of_zero_free :
    ∀ (ds : List ℕ), 0 ∉ ds → ds.length ≤ ds.sum
  | [], _ => by simp
  | d :: t, h => by
    have hd : d ≠ 0 := fun h0 => h (h0 ▸ by simp)
    have ih := length_le_sum_of_zero_free t (fun ht => h (by simp [ht]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- **Record-Jump Parent Deficit Upper Bound**: for `B ≥ 3`, at any strict record-length jump `k`,
`deficit B (b B k) + deficit B (b B (k + 1)) + 1 ≤ (B - 2) * (Nat.digits B (b B k)).length`. -/
private theorem record_jump_deficit_upper (B k : ℕ) (hB : 3 ≤ B)
    (hrec : ∀ j ≤ k + 1,
      (Nat.digits B (b B j)).length < (Nat.digits B (b B (k + 2))).length) :
    deficit B (b B k) + deficit B (b B (k + 1)) + 1 ≤
      (B - 2) * (Nat.digits B (b B k)).length := by
  have hB2 : 2 ≤ B := by omega
  obtain ⟨_, hLz_eq, hsup⟩ := record_jump_deficit_superadd B k hB hrec
  have hz_zf : 0 ∉ Nat.digits B (b B (k + 2)) := by
    change 0 ∉ Nat.digits B (sortDigits B (b B (k + 1) + b B k))
    exact sortDigits_zero_free B _ hB2
  have hsum_ge := length_le_sum_of_zero_free _ hz_zf
  have hDz_le : deficit B (b B (k + 2)) ≤ (B - 2) * (Nat.digits B (b B (k + 2))).length := by
    unfold deficit
    have hsplit : (B - 1) * (Nat.digits B (b B (k + 2))).length =
        (B - 2) * (Nat.digits B (b B (k + 2))).length + (Nat.digits B (b B (k + 2))).length := by
      have : B - 1 = (B - 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
  rw [hsup, hLz_eq, Nat.mul_succ] at hDz_le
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

/-- **Record-Pair Deficit Lower Bound**: for every base `B ≥ 4` and every strict record-length
jump `k`, the combined parent deficit `Δ_B(b B k) + Δ_B(b B (k + 1))` is at least `L(b B k) - 1`. -/
def H1 : Prop := ∀ B : ℕ, 4 ≤ B → ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  (Nat.digits B (OMA.S_oeis_a237671.b B k)).length - 1 ≤
    ((B - 1) * (Nat.digits B (OMA.S_oeis_a237671.b B k)).length -
      (Nat.digits B (OMA.S_oeis_a237671.b B k)).sum) +
    ((B - 1) * (Nat.digits B (OMA.S_oeis_a237671.b B (k + 1))).length -
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 1))).sum)

/-- **Uniform Record-Child Deficit Ceiling**: for every base `B ≥ 4`, there exists a uniform
bound `D` such that `Δ_B(b B (k + 2)) ≤ D` whenever `b B (k + 2)` achieves a strict new record
digit length. -/
def H2 : Prop := ∀ B : ℕ, 4 ≤ B → ∃ D : ℕ, ∀ k : ℕ,
  (∀ j ≤ k + 1,
    (Nat.digits B (OMA.S_oeis_a237671.b B j)).length <
      (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length) →
  (B - 1) * (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).length -
    (Nat.digits B (OMA.S_oeis_a237671.b B (k + 2))).sum ≤ D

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
  by_cases hB3 : B = 3
  · subst hB3
    have a : b 3 1 = b 3 4 := by decide
    have a' : b 3 (1 + 1) = b 3 (4 + 1) := by decide
    refine ⟨3, by decide, 1, ?_⟩
    intro k hk
    have h := repeat_tail 3 1 4 a a' (k - 1)
    rwa [show 1 + (k - 1) = k by omega, show 4 + (k - 1) = k + 3 by omega, eq_comm] at h
  have h4 : 4 ≤ B := by omega
  have h3 : 3 ≤ B := by omega
  obtain ⟨D, hD⟩ := h2 B h4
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
        obtain ⟨_, hLz_eq, hsup⟩ := record_jump_deficit_superadd B k h3 hrec
        have hlow : (Nat.digits B (b B k)).length - 1 ≤
            deficit B (b B k) + deficit B (b B (k + 1)) := h1 B h4 k hrec
        have hhigh : deficit B (b B (k + 2)) ≤ D := hD k hrec
        omega
  exact periodic_of_bounded B (B ^ (D + 2)) hbound

end OMA.R_oeis_a237671_R6
