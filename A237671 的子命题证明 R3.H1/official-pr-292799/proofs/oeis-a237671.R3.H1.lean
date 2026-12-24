import OMAReductions.R_oeis_a237671_R3

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Proof of `oeis-a237671.R3.H1`: Consecutive Max-Digit Exclusion

We prove that for every base `B ≥ 3` and every index `i : ℕ`, at least one of `b B i` and
`b B (i + 1)` has at most one base-`B` digit equal to `B - 1`.

Proof outline (by induction on `i`):
- Base `i = 0`: `b B 0 = 0` has zero digits equal to `B - 1`.
- Step `i → i + 1`: If `b B (i + 1)` has at most one digit `B - 1`, we are done. Otherwise,
  `b B (i + 1)` has at least two digits `B - 1` (forcing `1 ≤ i` since `b B 1 = 1` has none),
  and by IH `b B i` has at most one digit `B - 1`.
  Since `b B i > 0` and both `b B i` and `b B (i + 1)` are fixed points of `sortDigits B`,
  their padded base-`B` digit lists `x0 :: xt` and `y0 :: yt` are nonincreasing with `1 ≤ x0`,
  `y0 = B - 1`, and every digit of `xt` strictly less than `B - 1` (otherwise `x0 = B - 1`
  as well, giving at least two digits `B - 1` in `b B i`).
  Hence the units column carries (`x0 + y0 ≥ B`) with output digit `x0 - 1 ≤ B - 2 < B - 1`.
  Propagating carry `1` through `(xt, yt)`: while carries continue, each output digit is
  `a + b + 1 - B ≤ (B - 2) + (B - 1) + 1 - B = B - 2 < B - 1`; at the first column where
  the carry stops (`a + b + 1 < B`), at most one `B - 1` can be emitted, and monotonicity
  forces all higher column sums to be `≤ a + b ≤ B - 2`, producing zero carries and zero
  further `B - 1` digits. Since `sortDigits B` preserves the count of any nonzero digit,
  `b B (i + 2)` has at most one digit equal to `B - 1`.
-/

namespace OMA.P_oeis_a237671_R3_H1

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

private theorem sortDigits_pos (B m : ℕ) (hB : 2 ≤ B) (hm : 0 < m) :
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

private theorem b_pos (B : ℕ) (hB : 2 ≤ B) : ∀ k : ℕ, 1 ≤ k → 0 < b B k
  | 0, hk => by omega
  | 1, _ => by simp [b]
  | k + 2, _ => by
    have hprev := b_pos B hB (k + 1) (by omega)
    change 0 < sortDigits B (b B (k + 1) + b B k)
    exact sortDigits_pos B _ hB (by omega)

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

private theorem digitsAppend_count_ne_zero (B L d x : ℕ) (hd : d ≠ 0) :
    (Nat.digitsAppend B L x).count d = (Nat.digits B x).count d := by
  simp only [Nat.digitsAppend, List.count_append, List.count_replicate]
  have hbeq : (0 == d) = false := beq_false_of_ne (Ne.symm hd)
  rw [hbeq]
  simp

private theorem digitsAppend_pairwise_of_fixed (B L x : ℕ) (hB : 2 ≤ B)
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

private theorem count_max_add_no_carry (B : ℕ) (hB : 3 ≤ B) :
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
      simp only [Nat.ofDigits_cons, q]
      ring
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

private theorem count_max_add_carry_one (B : ℕ) (hB : 3 ≤ B) :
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
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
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
        simp only [Nat.ofDigits_cons, d, q]
        ring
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

private theorem head_pos_of_pairwise_ofDigits_pos (B : ℕ) (a : ℕ) (t : List ℕ)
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

private theorem step_forbid (B i : ℕ) (hB : 3 ≤ B)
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
    rw [digitsAppend_count_ne_zero B L (B - 1) x hMne]
    exact hx_cnt
  have hys_cnt : 2 ≤ ys.count (B - 1) := by
    rw [digitsAppend_count_ne_zero B L (B - 1) y hMne]
    exact hy_cnt
  cases hxs_eq : xs with
  | nil =>
    have hL0 : L = 0 := by rw [← hxs_len, hxs_eq]; simp
    have hys_nil : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hys_nil] at hys_cnt
    simp at hys_cnt
  | cons x0 xt =>
    cases hys_eq : ys with
    | nil =>
      rw [hys_eq] at hys_cnt
      simp at hys_cnt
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
        · have := (List.pairwise_cons.mp hys_p).1 (B - 1) htail
          omega
      have hxt_lt : ∀ a ∈ xt, a ≤ B - 2 := by
        intro a ha
        have haB : a < B := hxs_d a (by simp [ha])
        by_contra! hage
        have ha_eq : a = B - 1 := by omega
        subst ha_eq
        have hx0_ge : B - 1 ≤ x0 := (List.pairwise_cons.mp hxs_p).1 (B - 1) ha
        have hx0_eq : x0 = B - 1 := by omega
        subst hx0_eq
        have hxt_pos : 0 < xt.count (B - 1) := List.count_pos_iff.mpr ha
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hxs_cnt
        omega
      let d0 := x0 + y0 - B
      let q := Nat.ofDigits B xt + Nat.ofDigits B yt + 1
      have hsum_eq : x + y = d0 + B * q := by
        rw [← hxs_val, ← hys_val]
        simp only [Nat.ofDigits_cons, d0, q]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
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

end OMA.P_oeis_a237671_R3_H1

theorem OMA.solution : OMA.R_oeis_a237671_R3.H1 := by
  intro B hB i
  induction i with
  | zero =>
    left
    simp [OMA.S_oeis_a237671.b]
  | succ i ih =>
    by_cases hcur : (Nat.digits B (OMA.S_oeis_a237671.b B (i + 1))).count (B - 1) ≤ 1
    · exact Or.inl hcur
    · right
      have hprev : (Nat.digits B (OMA.S_oeis_a237671.b B i)).count (B - 1) ≤ 1 := by
        rcases ih with h | h
        · exact h
        · exact (hcur h).elim
      exact OMA.P_oeis_a237671_R3_H1.step_forbid B i hB hprev (by omega)
