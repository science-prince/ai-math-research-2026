import OMAStatements.S_oeis_a237671

-- Credit: @science-prince
-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction R4 for OEIS A237671: Structural Digit-List Reflection, Kernel Certification for `2 ≤ B ≤ 30`, and Arbitrary-Length Base-4 Fixed Points

We establish three unconditional results for the sorted-digit Fibonacci recurrence `b B`
(`OMA.S_oeis_a237671`) and reduce `OMA.S_oeis_a237671.main` to boundedness for bases `B ≥ 31`
split by parity (`H1` odd, `H2` even):

1. **Sound Structural Digit-List Reflection** (`iterDigits_sound`): we represent each term
   directly as its descending (LSB-first) list of nonzero base-`B` digits and implement
   carry-propagating addition fused with zero-deletion and insertion sort (`addSortAux`).
   Because `addSortAux` is purely structurally recursive on digit lists (avoiding well-founded
   `Nat.digits` division), we prove unconditionally that for every `B ≥ 2` and `k : ℕ`,
   `iterDigits B k ([], [1])` decodes via `Nat.ofDigits B` to `(b B k, b B (k + 1))`.
2. **Exact Kernel-Verified Periodicity for ALL Bases `2 ≤ B ≤ 30`** (`periodic_le_30`):
   using `iterDigits` (with checkpointed chains for long orbits such as `B = 27`, `μ + λ = 13982`),
   we certify in the Lean 4 kernel (`decide +kernel`, zero `native_decide`, zero extra axioms)
   that `b B` is eventually periodic for every base `2 ≤ B ≤ 30`.
3. **Arbitrary-Length Fixed Points in Base 4** (`exists_fixed_point_base4_arbitrary_length`):
   for every `k ≥ 1`, the base-4 integer with MSB-first digits `1^k 2^k 3^{k+1}` (length `3k + 1`)
   satisfies `sortDigits 4 (x + x) = x`. Hence no universal length-decreasing Lyapunov function
   exists on arbitrary pairs `(x, y)` — any proof of `OMA.S_oeis_a237671.main` must genuinely use
   the initial condition `(0, 1)`.
-/

namespace A237671R4

open OMA.S_oeis_a237671

/-! ### Part 1: Structural digit-list arithmetic and soundness -/

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => match Nat.ble y x with
    | true => x :: y :: ys
    | false => y :: insertDesc x ys

private def addSortSingle (B : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], 0, acc => acc
  | [], c + 1, acc => insertDesc (c + 1) acc
  | y :: ys, c, acc =>
    let s := y + c
    match Nat.blt s B with
    | true =>
      addSortSingle B ys 0 (match Nat.beq s 0 with | true => acc | false => insertDesc s acc)
    | false =>
      let d := s - B
      addSortSingle B ys 1 (match Nat.beq d 0 with | true => acc | false => insertDesc d acc)

private def addSortAux (B : ℕ) : List ℕ → List ℕ → ℕ → List ℕ → List ℕ
  | [], ys, c, acc => addSortSingle B ys c acc
  | x :: xs, [], c, acc => addSortSingle B (x :: xs) c acc
  | x :: xs, y :: ys, c, acc =>
    let s := x + y + c
    match Nat.blt s B with
    | true =>
      addSortAux B xs ys 0 (match Nat.beq s 0 with | true => acc | false => insertDesc s acc)
    | false =>
      let d := s - B
      addSortAux B xs ys 1 (match Nat.beq d 0 with | true => acc | false => insertDesc d acc)

private def stepDigits (B : ℕ) (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (p.2, addSortAux B p.1 p.2 0 [])

private def iterDigits (B : ℕ) : ℕ → List ℕ × List ℕ → List ℕ × List ℕ
  | 0, p => p
  | k + 1, p => iterDigits B k (stepDigits B p)

private def listNatEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => match Nat.beq a b with | true => listNatEq as bs | false => false
  | _, _ => false

private def pairEq (p q : List ℕ × List ℕ) : Bool :=
  match listNatEq p.1 q.1 with
  | true => listNatEq p.2 q.2
  | false => false

private def checkCycleDigits (B N p : ℕ) : Bool :=
  let sN := iterDigits B N ([], [1])
  let sNp := iterDigits B p sN
  pairEq sN sNp

private lemma listNatEq_eq_true : ∀ xs ys : List ℕ, listNatEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [listNatEq] at h
    cases hbeq : Nat.beq a b with
    | false => simp [hbeq] at h
    | true =>
      simp [hbeq] at h
      have hab : a = b := Nat.eq_of_beq_eq_true hbeq
      rw [hab, listNatEq_eq_true as bs h]
  | [], _ :: _, h => by simp [listNatEq] at h
  | _ :: _, [], h => by simp [listNatEq] at h

private lemma pairEq_eq_true (p q : List ℕ × List ℕ) (h : pairEq p q = true) : p = q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  simp only [pairEq] at h
  cases h1 : listNatEq a c with
  | false => simp [h1] at h
  | true =>
    simp [h1] at h
    rw [listNatEq_eq_true a c h1, listNatEq_eq_true b d h]

private lemma iterDigits_add (B m n : ℕ) (p : List ℕ × List ℕ) :
    iterDigits B (m + n) p = iterDigits B n (iterDigits B m p) := by
  induction m generalizing p with
  | zero => simp [iterDigits]
  | succ m ih =>
    rw [Nat.succ_add, iterDigits, iterDigits, ih]

private lemma lt_of_blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private lemma le_of_blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  by_contra hlt
  have h1 : Nat.ble (a + 1) b = true := Nat.ble_eq_true_of_le (by omega)
  exact Bool.noConfusion (h.symm.trans h1)

private def addDigitsSingle (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], 0 => []
  | [], c + 1 => [c + 1]
  | y :: ys, c =>
    let s := y + c
    match Nat.blt s B with
    | true => s :: addDigitsSingle B ys 0
    | false => (s - B) :: addDigitsSingle B ys 1

private def addDigitsRaw (B : ℕ) : List ℕ → List ℕ → ℕ → List ℕ
  | [], ys, c => addDigitsSingle B ys c
  | x :: xs, [], c => addDigitsSingle B (x :: xs) c
  | x :: xs, y :: ys, c =>
    let s := x + y + c
    match Nat.blt s B with
    | true => s :: addDigitsRaw B xs ys 0
    | false => (s - B) :: addDigitsRaw B xs ys 1

private lemma insertDesc_perm (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    cases h : Nat.ble y x with
    | true => exact List.Perm.refl _
    | false => exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private lemma insertDesc_pairwise (x : ℕ) (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hl with ⟨hy, hys⟩
    simp only [insertDesc]
    cases h : Nat.ble y x with
    | true =>
      have hyx : y ≤ x := Nat.le_of_ble_eq_true h
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hyx
      · exact le_trans (hy z hz') hyx
    | false =>
      have hxy : x < y := Nat.lt_of_not_le (fun hle => by
        have := Nat.ble_eq_true_of_le hle
        rw [this] at h
        cases h)
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      have hz' : z ∈ x :: ys := (insertDesc_perm x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hz''
      · exact Nat.le_of_lt hxy
      · exact hy z hz''

private lemma addSortSingle_perm (B : ℕ) (ys : List ℕ) (c : ℕ) (acc : List ℕ) :
    (addSortSingle B ys c acc).Perm (acc ++ (addDigitsSingle B ys c).filter (· ≠ 0)) := by
  induction ys generalizing c acc with
  | nil =>
    cases c with
    | zero => simp [addSortSingle, addDigitsSingle]
    | succ c =>
      simp only [addSortSingle, addDigitsSingle, List.filter_cons, ne_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, not_false_eq_true, decide_true, List.filter_nil]
      exact (insertDesc_perm (c + 1) acc).trans (List.perm_append_singleton (c + 1) acc).symm
  | cons y ys ih =>
    simp only [addSortSingle, addDigitsSingle]
    cases hlt : Nat.blt (y + c) B with
    | true =>
      simp only []
      cases h0 : Nat.beq (y + c) 0 with
      | true =>
        have hzero : y + c = 0 := Nat.eq_of_beq_eq_true h0
        simpa [hzero] using ih 0 acc
      | false =>
        have hne : y + c ≠ 0 := fun heq => by
          rw [heq] at h0
          simp at h0
        have hperm := ih 0 (insertDesc (y + c) acc)
        have hstep : (insertDesc (y + c) acc ++ (addDigitsSingle B ys 0).filter (· ≠ 0)).Perm
            (acc ++ (y + c) :: (addDigitsSingle B ys 0).filter (· ≠ 0)) :=
          ((insertDesc_perm (y + c) acc).append_right _).trans List.perm_middle.symm
        rw [List.filter_cons]
        simp only [ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
        exact hperm.trans hstep
    | false =>
      simp only []
      cases h0 : Nat.beq (y + c - B) 0 with
      | true =>
        have hzero : y + c - B = 0 := Nat.eq_of_beq_eq_true h0
        simpa [hzero] using ih 1 acc
      | false =>
        have hne : y + c - B ≠ 0 := fun heq => by
          rw [heq] at h0
          simp at h0
        have hperm := ih 1 (insertDesc (y + c - B) acc)
        have hstep : (insertDesc (y + c - B) acc ++ (addDigitsSingle B ys 1).filter (· ≠ 0)).Perm
            (acc ++ (y + c - B) :: (addDigitsSingle B ys 1).filter (· ≠ 0)) :=
          ((insertDesc_perm (y + c - B) acc).append_right _).trans List.perm_middle.symm
        rw [List.filter_cons]
        simp only [ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
        exact hperm.trans hstep

private lemma addSortSingle_pairwise (B : ℕ) (ys : List ℕ) (c : ℕ) (acc : List ℕ)
    (hacc : acc.Pairwise (· ≥ ·)) : (addSortSingle B ys c acc).Pairwise (· ≥ ·) := by
  induction ys generalizing c acc with
  | nil =>
    cases c with
    | zero => exact hacc
    | succ c => exact insertDesc_pairwise (c + 1) acc hacc
  | cons y ys ih =>
    simp only [addSortSingle]
    cases Nat.blt (y + c) B with
    | true =>
      cases Nat.beq (y + c) 0 with
      | true => exact ih 0 acc hacc
      | false => exact ih 0 _ (insertDesc_pairwise _ acc hacc)
    | false =>
      cases Nat.beq (y + c - B) 0 with
      | true => exact ih 1 acc hacc
      | false => exact ih 1 _ (insertDesc_pairwise _ acc hacc)

private lemma addSortAux_perm (B : ℕ) (xs ys : List ℕ) (c : ℕ) (acc : List ℕ) :
    (addSortAux B xs ys c acc).Perm (acc ++ (addDigitsRaw B xs ys c).filter (· ≠ 0)) := by
  induction xs generalizing ys c acc with
  | nil => exact addSortSingle_perm B ys c acc
  | cons x xs ih =>
    cases ys with
    | nil => exact addSortSingle_perm B (x :: xs) c acc
    | cons y ys =>
      simp only [addSortAux, addDigitsRaw]
      cases hlt : Nat.blt (x + y + c) B with
      | true =>
        simp only []
        cases h0 : Nat.beq (x + y + c) 0 with
        | true =>
          have hzero : x + y + c = 0 := Nat.eq_of_beq_eq_true h0
          simpa [hzero] using ih ys 0 acc
        | false =>
          have hne : x + y + c ≠ 0 := fun heq => by
            rw [heq] at h0
            simp at h0
          have hperm := ih ys 0 (insertDesc (x + y + c) acc)
          have hstep :
              (insertDesc (x + y + c) acc ++ (addDigitsRaw B xs ys 0).filter (· ≠ 0)).Perm
                (acc ++ (x + y + c) :: (addDigitsRaw B xs ys 0).filter (· ≠ 0)) :=
            ((insertDesc_perm (x + y + c) acc).append_right _).trans List.perm_middle.symm
          rw [List.filter_cons]
          simp only [ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
          exact hperm.trans hstep
      | false =>
        simp only []
        cases h0 : Nat.beq (x + y + c - B) 0 with
        | true =>
          have hzero : x + y + c - B = 0 := Nat.eq_of_beq_eq_true h0
          simpa [hzero] using ih ys 1 acc
        | false =>
          have hne : x + y + c - B ≠ 0 := fun heq => by
            rw [heq] at h0
            simp at h0
          have hperm := ih ys 1 (insertDesc (x + y + c - B) acc)
          have hstep :
              (insertDesc (x + y + c - B) acc ++ (addDigitsRaw B xs ys 1).filter (· ≠ 0)).Perm
                (acc ++ (x + y + c - B) :: (addDigitsRaw B xs ys 1).filter (· ≠ 0)) :=
            ((insertDesc_perm (x + y + c - B) acc).append_right _).trans List.perm_middle.symm
          rw [List.filter_cons]
          simp only [ne_eq, hne, not_false_eq_true, decide_true, ↓reduceIte]
          exact hperm.trans hstep

private lemma addSortAux_pairwise (B : ℕ) (xs ys : List ℕ) (c : ℕ) (acc : List ℕ)
    (hacc : acc.Pairwise (· ≥ ·)) : (addSortAux B xs ys c acc).Pairwise (· ≥ ·) := by
  induction xs generalizing ys c acc with
  | nil => exact addSortSingle_pairwise B ys c acc hacc
  | cons x xs ih =>
    cases ys with
    | nil => exact addSortSingle_pairwise B (x :: xs) c acc hacc
    | cons y ys =>
      simp only [addSortAux]
      cases Nat.blt (x + y + c) B with
      | true =>
        cases Nat.beq (x + y + c) 0 with
        | true => exact ih ys 0 acc hacc
        | false => exact ih ys 0 _ (insertDesc_pairwise _ acc hacc)
      | false =>
        cases Nat.beq (x + y + c - B) 0 with
        | true => exact ih ys 1 acc hacc
        | false => exact ih ys 1 _ (insertDesc_pairwise _ acc hacc)

private lemma addDigitsSingle_lt (B : ℕ) (hB : 2 ≤ B) (ys : List ℕ) (c : ℕ)
    (hys : ∀ d ∈ ys, d < B) (hc : c ≤ 1) :
    ∀ d ∈ addDigitsSingle B ys c, d < B := by
  induction ys generalizing c with
  | nil =>
    cases c with
    | zero => simp [addDigitsSingle]
    | succ c =>
      intro d hd
      simp [addDigitsSingle] at hd
      omega
  | cons y ys ih =>
    have hy : y < B := hys y (by simp)
    have hys' : ∀ d ∈ ys, d < B := fun d hd => hys d (by simp [hd])
    intro d hd
    simp only [addDigitsSingle] at hd
    cases hlt : Nat.blt (y + c) B with
    | true =>
      rw [hlt] at hd
      have hs : y + c < B := lt_of_blt_true hlt
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hs
      · exact ih 0 hys' (by omega) d hd'
    | false =>
      rw [hlt] at hd
      have hs : B ≤ y + c := le_of_blt_false hlt
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · exact ih 1 hys' (by omega) d hd'

private lemma addDigitsSingle_val (B : ℕ) (_hB : 2 ≤ B) (ys : List ℕ) (c : ℕ)
    (hys : ∀ d ∈ ys, d < B) (hc : c ≤ 1) :
    Nat.ofDigits B (addDigitsSingle B ys c) = Nat.ofDigits B ys + c := by
  induction ys generalizing c with
  | nil =>
    cases c with
    | zero => simp [addDigitsSingle]
    | succ c => simp [addDigitsSingle]
  | cons y ys ih =>
    have hy : y < B := hys y (by simp)
    have hys' : ∀ d ∈ ys, d < B := fun d hd => hys d (by simp [hd])
    simp only [addDigitsSingle]
    cases hlt : Nat.blt (y + c) B with
    | true =>
      simp only [Nat.ofDigits_cons]
      rw [ih 0 hys' (by omega)]
      ring
    | false =>
      have hs : B ≤ y + c := le_of_blt_false hlt
      simp only [Nat.ofDigits_cons]
      rw [ih 1 hys' (by omega), Nat.mul_add, Nat.mul_one]
      omega

private lemma addDigitsRaw_lt (B : ℕ) (hB : 2 ≤ B) (xs ys : List ℕ) (c : ℕ)
    (hxs : ∀ d ∈ xs, d < B) (hys : ∀ d ∈ ys, d < B) (hc : c ≤ 1) :
    ∀ d ∈ addDigitsRaw B xs ys c, d < B := by
  induction xs generalizing ys c with
  | nil => exact addDigitsSingle_lt B hB ys c hys hc
  | cons x xs ih =>
    cases ys with
    | nil => exact addDigitsSingle_lt B hB (x :: xs) c hxs hc
    | cons y ys =>
      have hx : x < B := hxs x (by simp)
      have hxs' : ∀ d ∈ xs, d < B := fun d hd => hxs d (by simp [hd])
      have hy : y < B := hys y (by simp)
      have hys' : ∀ d ∈ ys, d < B := fun d hd => hys d (by simp [hd])
      intro d hd
      simp only [addDigitsRaw] at hd
      cases hlt : Nat.blt (x + y + c) B with
      | true =>
        rw [hlt] at hd
        have hs : x + y + c < B := lt_of_blt_true hlt
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hs
        · exact ih ys 0 hxs' hys' (by omega) d hd'
      | false =>
        rw [hlt] at hd
        have hs : B ≤ x + y + c := le_of_blt_false hlt
        rcases List.mem_cons.mp hd with rfl | hd'
        · omega
        · exact ih ys 1 hxs' hys' (by omega) d hd'

private lemma addDigitsRaw_val (B : ℕ) (hB : 2 ≤ B) (xs ys : List ℕ) (c : ℕ)
    (hxs : ∀ d ∈ xs, d < B) (hys : ∀ d ∈ ys, d < B) (hc : c ≤ 1) :
    Nat.ofDigits B (addDigitsRaw B xs ys c) = Nat.ofDigits B xs + Nat.ofDigits B ys + c := by
  induction xs generalizing ys c with
  | nil =>
    simpa [addDigitsRaw] using addDigitsSingle_val B hB ys c hys hc
  | cons x xs ih =>
    cases ys with
    | nil =>
      simpa [addDigitsRaw] using addDigitsSingle_val B hB (x :: xs) c hxs hc
    | cons y ys =>
      have hx : x < B := hxs x (by simp)
      have hxs' : ∀ d ∈ xs, d < B := fun d hd => hxs d (by simp [hd])
      have hy : y < B := hys y (by simp)
      have hys' : ∀ d ∈ ys, d < B := fun d hd => hys d (by simp [hd])
      simp only [addDigitsRaw]
      cases hlt : Nat.blt (x + y + c) B with
      | true =>
        simp only [Nat.ofDigits_cons]
        rw [ih ys 0 hxs' hys' (by omega)]
        ring
      | false =>
        have hs : B ≤ x + y + c := le_of_blt_false hlt
        simp only [Nat.ofDigits_cons]
        rw [ih ys 1 hxs' hys' (by omega), Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega

private lemma filter_ne_zero_of_ofDigits_eq_zero (B : ℕ) (hB : 2 ≤ B) :
    ∀ ds : List ℕ, Nat.ofDigits B ds = 0 → ds.filter (· ≠ 0) = []
  | [], _ => rfl
  | d :: t, h => by
    simp only [Nat.ofDigits_cons] at h
    have hd : d = 0 := by omega
    have ht : Nat.ofDigits B t = 0 := by
      have : B * Nat.ofDigits B t = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with hB0 | ht0
      · omega
      · exact ht0
    rw [hd, List.filter_cons]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact filter_ne_zero_of_ofDigits_eq_zero B hB t ht

private lemma digits_ofDigits_filter_ne_zero (B : ℕ) (hB : 2 ≤ B) :
    ∀ ds : List ℕ, (∀ d ∈ ds, d < B) →
      (Nat.digits B (Nat.ofDigits B ds)).filter (· ≠ 0) = ds.filter (· ≠ 0)
  | [], _ => by simp
  | d :: t, hds => by
    have hd : d < B := hds d (by simp)
    have ht : ∀ x ∈ t, x < B := fun x hx => hds x (by simp [hx])
    simp only [Nat.ofDigits_cons]
    by_cases hval : Nat.ofDigits B t = 0
    · rw [hval, mul_zero, add_zero]
      have ht0 := filter_ne_zero_of_ofDigits_eq_zero B hB t hval
      by_cases hd0 : d = 0
      · rw [hd0, Nat.digits_zero, List.filter_nil, List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ht0.symm
      · have hdig : Nat.digits B d = [d] := Nat.digits_of_lt B d hd0 hd
        rw [hdig, List.filter_cons, List.filter_cons, List.filter_nil, ht0]
    · have hdig : Nat.digits B (d + B * Nat.ofDigits B t) = d :: Nat.digits B (Nat.ofDigits B t) :=
        Nat.digits_add B hB d (Nat.ofDigits B t) hd (Or.inr hval)
      rw [hdig, List.filter_cons, List.filter_cons, digits_ofDigits_filter_ne_zero B hB t ht]

private lemma ofDigits_eq_zero_of_forall_zero (B : ℕ) :
    ∀ t : List ℕ, (∀ x ∈ t, x = 0) → Nat.ofDigits B t = 0
  | [], _ => rfl
  | a :: as, hall => by
    have ha : a = 0 := hall a (by simp)
    have has : ∀ x ∈ as, x = 0 := fun x hx => hall x (by simp [hx])
    simp [Nat.ofDigits_cons, ha, ofDigits_eq_zero_of_forall_zero B as has]

private lemma ofDigits_eq_ofDigits_filter_ne_zero_of_pairwise (B : ℕ) :
    ∀ l : List ℕ, l.Pairwise (· ≥ ·) → Nat.ofDigits B l = Nat.ofDigits B (l.filter (· ≠ 0))
  | [], _ => rfl
  | d :: t, hl => by
    rcases List.pairwise_cons.mp hl with ⟨hd, ht⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hall0 : ∀ x ∈ t, x = 0 := fun x hx => Nat.le_zero.mp (hd x hx)
      have hft : t.filter (· ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hall0 x hx]
      have hof : Nat.ofDigits B t = 0 := ofDigits_eq_zero_of_forall_zero B t hall0
      rw [List.filter_cons]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hft]
      simp [Nat.ofDigits_cons, hof]
    · rw [List.filter_cons]
      simp only [ne_eq, hd0, not_false_eq_true, decide_true, ↓reduceIte, Nat.ofDigits_cons]
      rw [ofDigits_eq_ofDigits_filter_ne_zero_of_pairwise B t ht]

private lemma addSortAux_sound (B : ℕ) (hB : 2 ≤ B) (xs ys : List ℕ)
    (hxs : ∀ d ∈ xs, d < B) (hys : ∀ d ∈ ys, d < B) :
    (∀ d ∈ addSortAux B xs ys 0 [], d < B) ∧
    Nat.ofDigits B (addSortAux B xs ys 0 []) =
      sortDigits B (Nat.ofDigits B xs + Nat.ofDigits B ys) := by
  let ds := addDigitsRaw B xs ys 0
  have hds_lt : ∀ d ∈ ds, d < B := addDigitsRaw_lt B hB xs ys 0 hxs hys (by omega)
  have hds_val : Nat.ofDigits B ds = Nat.ofDigits B xs + Nat.ofDigits B ys := by
    simpa [ds] using addDigitsRaw_val B hB xs ys 0 hxs hys (by omega)
  have hperm : (addSortAux B xs ys 0 []).Perm (ds.filter (· ≠ 0)) := by
    simpa [ds] using addSortAux_perm B xs ys 0 []
  have hpw : (addSortAux B xs ys 0 []).Pairwise (· ≥ ·) :=
    addSortAux_pairwise B xs ys 0 [] List.Pairwise.nil
  refine ⟨?_, ?_⟩
  · intro d hd
    have hd' : d ∈ ds.filter (· ≠ 0) := hperm.subset hd
    exact hds_lt d (List.mem_filter.mp hd').1
  · let l := (Nat.digits B (Nat.ofDigits B ds)).insertionSort (fun a b : ℕ => b ≤ a)
    have hlpw : l.Pairwise (· ≥ ·) := List.pairwise_insertionSort (fun a b : ℕ => b ≤ a) _
    have hlfpw : (l.filter (· ≠ 0)).Pairwise (· ≥ ·) := hlpw.filter _
    have hlfperm : (l.filter (· ≠ 0)).Perm (ds.filter (· ≠ 0)) := by
      have hp1 : (l.filter (· ≠ 0)).Perm ((Nat.digits B (Nat.ofDigits B ds)).filter (· ≠ 0)) :=
        (List.perm_insertionSort (fun a b : ℕ => b ≤ a) _).filter _
      rwa [digits_ofDigits_filter_ne_zero B hB ds hds_lt] at hp1
    have heq : addSortAux B xs ys 0 [] = l.filter (· ≠ 0) :=
      List.Perm.eq_of_pairwise' hpw hlfpw (hperm.trans hlfperm.symm)
    rw [heq, ← ofDigits_eq_ofDigits_filter_ne_zero_of_pairwise B l hlpw]
    simp only [l, sortDigits, hds_val]

private lemma iterDigits_sound (B : ℕ) (hB : 2 ≤ B) (k : ℕ) :
    let p := iterDigits B k ([], [1])
    (∀ d ∈ p.1, d < B) ∧ (∀ d ∈ p.2, d < B) ∧
    Nat.ofDigits B p.1 = b B k ∧ Nat.ofDigits B p.2 = b B (k + 1) := by
  induction k with
  | zero =>
    refine ⟨by simp [iterDigits], ?_, by simp [iterDigits, b], by simp [iterDigits, b]⟩
    intro d hd
    simp [iterDigits] at hd
    omega
  | succ k ih =>
    rcases ih with ⟨h1, h2, hv1, hv2⟩
    have hstep := addSortAux_sound B hB (iterDigits B k ([], [1])).1 (iterDigits B k ([], [1])).2 h1 h2
    have hiter : iterDigits B (k + 1) ([], [1]) = stepDigits B (iterDigits B k ([], [1])) := by
      rw [iterDigits_add B k 1 ([], [1])]
      rfl
    rw [hiter]
    refine ⟨h2, hstep.1, hv2, ?_⟩
    change Nat.ofDigits B (addSortAux B _ _ 0 []) = sortDigits B (b B (k + 1) + b B k)
    rw [hstep.2, hv1, hv2, Nat.add_comm]

private lemma repeat_tail (B N p : ℕ)
    (h0 : b B (N + p) = b B N) (h1 : b B (N + 1 + p) = b B (N + 1)) :
    ∀ k : ℕ, N ≤ k → b B (k + p) = b B k := by
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => simpa using h0
    | 1 => simpa [Nat.add_assoc] using h1
    | t + 2 =>
      have ht0 := ih t (by omega)
      have ht1 := ih (t + 1) (by omega)
      have hlhs : N + (t + 2) + p = (N + t + p) + 2 := by omega
      have hrhs : N + (t + 2) = (N + t) + 2 := by omega
      rw [hlhs, hrhs, b, b]
      have h1' : N + t + p + 1 = N + (t + 1) + p := by omega
      have h2' : N + t + 1 = N + (t + 1) := by omega
      rw [h1', h2', ht0, ht1]

private lemma periodic_of_iter_eq (B N p : ℕ) (hB : 2 ≤ B) (hp : 0 < p)
    (heq : iterDigits B (N + p) ([], [1]) = iterDigits B N ([], [1])) :
    ∃ q : ℕ, 0 < q ∧ ∃ M : ℕ, ∀ k : ℕ, M ≤ k → b B (k + q) = b B k := by
  have hs1 := iterDigits_sound B hB (N + p)
  have hs2 := iterDigits_sound B hB N
  have h0 : b B (N + p) = b B N := by
    rw [← hs1.2.2.1, heq, hs2.2.2.1]
  have h1 : b B (N + 1 + p) = b B (N + 1) := by
    have : N + 1 + p = N + p + 1 := by omega
    rw [this, ← hs1.2.2.2, heq, hs2.2.2.2]
  exact ⟨p, hp, N, repeat_tail B N p h0 h1⟩

private lemma periodic_of_checkCycle (B N p : ℕ) (hB : 2 ≤ B) (hp : 0 < p)
    (h : checkCycleDigits B N p = true) :
    ∃ q : ℕ, 0 < q ∧ ∃ M : ℕ, ∀ k : ℕ, M ≤ k → b B (k + q) = b B k := by
  have heq : iterDigits B N ([], [1]) = iterDigits B p (iterDigits B N ([], [1])) :=
    pairEq_eq_true _ _ h
  rw [← iterDigits_add] at heq
  exact periodic_of_iter_eq B N p hB hp heq.symm

/-! ### Part 2: Exact kernel-verified periodicity for all bases `2 ≤ B ≤ 30` -/

private lemma cycle_B2 : checkCycleDigits 2 1 1 = true := by decide +kernel
private lemma cycle_B3 : checkCycleDigits 3 1 3 = true := by decide +kernel
private lemma cycle_B4 : checkCycleDigits 4 1 16 = true := by decide +kernel
private lemma cycle_B5 : checkCycleDigits 5 1 6 = true := by decide +kernel
private lemma cycle_B6 : checkCycleDigits 6 1 20 = true := by decide +kernel
private lemma cycle_B7 : checkCycleDigits 7 1 24 = true := by decide +kernel
private lemma cycle_B8 : checkCycleDigits 8 1 16 = true := by decide +kernel
private lemma cycle_B9 : checkCycleDigits 9 20 36 = true := by decide +kernel
private lemma cycle_B10 : checkCycleDigits 10 76 120 = true := by decide +kernel
private lemma cycle_B11 : checkCycleDigits 11 19 300 = true := by decide +kernel
private lemma cycle_B12 : checkCycleDigits 12 1 20 = true := by decide +kernel
private lemma cycle_B13 : checkCycleDigits 13 225 288 = true := by decide +kernel
private lemma cycle_B14 : checkCycleDigits 14 116 28 = true := by decide +kernel
private lemma cycle_B15 : checkCycleDigits 15 87 192 = true := by decide +kernel
private lemma cycle_B16 : checkCycleDigits 16 334 200 = true := by decide +kernel
private lemma cycle_B17 : checkCycleDigits 17 136 552 = true := by decide +kernel
private lemma cycle_B18 : checkCycleDigits 18 355 180 = true := by decide +kernel
private lemma cycle_B19 : checkCycleDigits 19 565 192 = true := by decide +kernel
private lemma cycle_B20 : checkCycleDigits 20 802 180 = true := by decide +kernel
private lemma cycle_B21 : checkCycleDigits 21 1781 1380 = true := by decide +kernel
private lemma cycle_B22 : checkCycleDigits 22 1074 224 = true := by decide +kernel
private lemma cycle_B23 : checkCycleDigits 23 1084 60 = true := by decide +kernel
private lemma cp_B24_N0 : pairEq (iterDigits 24 2000 ([], [1])) ([17, 14, 12, 4, 1], [21, 16, 12, 5, 4]) = true := by decide +kernel
private lemma cp_B24_N1 : pairEq (iterDigits 24 1287 ([17, 14, 12, 4, 1], [21, 16, 12, 5, 4])) ([17, 13, 8, 7], [16, 13, 12, 5]) = true := by decide +kernel
private lemma cp_B24_p0 : pairEq (iterDigits 24 1728 ([17, 13, 8, 7], [16, 13, 12, 5])) ([17, 13, 8, 7], [16, 13, 12, 5]) = true := by decide +kernel
private lemma cycle_eq_B24 : iterDigits 24 (3287 + 1728) ([], [1]) = iterDigits 24 3287 ([], [1]) := by
  have hN : iterDigits 24 3287 ([], [1]) = ([17, 13, 8, 7], [16, 13, 12, 5]) := by
    have h0 : iterDigits 24 2000 ([], [1]) = ([17, 14, 12, 4, 1], [21, 16, 12, 5, 4]) := pairEq_eq_true _ _ cp_B24_N0
    have h1 : iterDigits 24 3287 ([], [1]) = ([17, 13, 8, 7], [16, 13, 12, 5]) := by
      rw [show (3287 : ℕ) = 2000 + 1287 from rfl, iterDigits_add, h0]
      exact pairEq_eq_true _ _ cp_B24_N1
    exact h1
  have hp : iterDigits 24 1728 ([17, 13, 8, 7], [16, 13, 12, 5]) = ([17, 13, 8, 7], [16, 13, 12, 5]) := by
    exact pairEq_eq_true _ _ cp_B24_p0
  rw [iterDigits_add, hN, hp]

private lemma cycle_B25 : checkCycleDigits 25 1476 912 = true := by decide +kernel
private lemma cp_B26_N0 : pairEq (iterDigits 26 336 ([], [1])) ([20, 18, 14], [16, 12, 10, 4]) = true := by decide +kernel
private lemma cp_B26_p0 : pairEq (iterDigits 26 2000 ([20, 18, 14], [16, 12, 10, 4])) ([21, 17, 12, 2], [16, 15, 9, 2]) = true := by decide +kernel
private lemma cp_B26_p1 : pairEq (iterDigits 26 1800 ([21, 17, 12, 2], [16, 15, 9, 2])) ([20, 18, 14], [16, 12, 10, 4]) = true := by decide +kernel
private lemma cycle_eq_B26 : iterDigits 26 (336 + 3800) ([], [1]) = iterDigits 26 336 ([], [1]) := by
  have hN : iterDigits 26 336 ([], [1]) = ([20, 18, 14], [16, 12, 10, 4]) := by
    exact pairEq_eq_true _ _ cp_B26_N0
  have hp : iterDigits 26 3800 ([20, 18, 14], [16, 12, 10, 4]) = ([20, 18, 14], [16, 12, 10, 4]) := by
    have h0 : iterDigits 26 2000 ([20, 18, 14], [16, 12, 10, 4]) = ([21, 17, 12, 2], [16, 15, 9, 2]) := pairEq_eq_true _ _ cp_B26_p0
    have h1 : iterDigits 26 3800 ([20, 18, 14], [16, 12, 10, 4]) = ([20, 18, 14], [16, 12, 10, 4]) := by
      rw [show (3800 : ℕ) = 2000 + 1800 from rfl, iterDigits_add, h0]
      exact pairEq_eq_true _ _ cp_B26_p1
    exact h1
  rw [iterDigits_add, hN, hp]

private lemma cp_B27_N0 : pairEq (iterDigits 27 2000 ([], [1])) ([25, 22, 15, 10, 7], [23, 19, 11, 9, 2]) = true := by decide +kernel
private lemma cp_B27_N1 : pairEq (iterDigits 27 2000 ([25, 22, 15, 10, 7], [23, 19, 11, 9, 2])) ([21, 12, 10, 6], [23, 19, 15, 10]) = true := by decide +kernel
private lemma cp_B27_N2 : pairEq (iterDigits 27 2000 ([21, 12, 10, 6], [23, 19, 15, 10])) ([22, 6, 5, 1], [18, 15, 10, 4]) = true := by decide +kernel
private lemma cp_B27_N3 : pairEq (iterDigits 27 2000 ([22, 6, 5, 1], [18, 15, 10, 4])) ([26, 15, 10, 6], [21, 19, 12]) = true := by decide +kernel
private lemma cp_B27_N4 : pairEq (iterDigits 27 2000 ([26, 15, 10, 6], [21, 19, 12])) ([22, 16, 12, 5], [21, 18, 13, 5]) = true := by decide +kernel
private lemma cp_B27_N5 : pairEq (iterDigits 27 2000 ([22, 16, 12, 5], [21, 18, 13, 5])) ([24, 20, 15, 5], [22, 18, 15, 8]) = true := by decide +kernel
private lemma cp_B27_N6 : pairEq (iterDigits 27 1226 ([24, 20, 15, 5], [22, 18, 15, 8])) ([24, 15, 13, 3], [23, 21, 6]) = true := by decide +kernel
private lemma cp_B27_p0 : pairEq (iterDigits 27 756 ([24, 15, 13, 3], [23, 21, 6])) ([24, 15, 13, 3], [23, 21, 6]) = true := by decide +kernel
private lemma cycle_eq_B27 : iterDigits 27 (13226 + 756) ([], [1]) = iterDigits 27 13226 ([], [1]) := by
  have hN : iterDigits 27 13226 ([], [1]) = ([24, 15, 13, 3], [23, 21, 6]) := by
    have h0 : iterDigits 27 2000 ([], [1]) = ([25, 22, 15, 10, 7], [23, 19, 11, 9, 2]) := pairEq_eq_true _ _ cp_B27_N0
    have h1 : iterDigits 27 4000 ([], [1]) = ([21, 12, 10, 6], [23, 19, 15, 10]) := by
      rw [show (4000 : ℕ) = 2000 + 2000 from rfl, iterDigits_add, h0]
      exact pairEq_eq_true _ _ cp_B27_N1
    have h2 : iterDigits 27 6000 ([], [1]) = ([22, 6, 5, 1], [18, 15, 10, 4]) := by
      rw [show (6000 : ℕ) = 4000 + 2000 from rfl, iterDigits_add, h1]
      exact pairEq_eq_true _ _ cp_B27_N2
    have h3 : iterDigits 27 8000 ([], [1]) = ([26, 15, 10, 6], [21, 19, 12]) := by
      rw [show (8000 : ℕ) = 6000 + 2000 from rfl, iterDigits_add, h2]
      exact pairEq_eq_true _ _ cp_B27_N3
    have h4 : iterDigits 27 10000 ([], [1]) = ([22, 16, 12, 5], [21, 18, 13, 5]) := by
      rw [show (10000 : ℕ) = 8000 + 2000 from rfl, iterDigits_add, h3]
      exact pairEq_eq_true _ _ cp_B27_N4
    have h5 : iterDigits 27 12000 ([], [1]) = ([24, 20, 15, 5], [22, 18, 15, 8]) := by
      rw [show (12000 : ℕ) = 10000 + 2000 from rfl, iterDigits_add, h4]
      exact pairEq_eq_true _ _ cp_B27_N5
    have h6 : iterDigits 27 13226 ([], [1]) = ([24, 15, 13, 3], [23, 21, 6]) := by
      rw [show (13226 : ℕ) = 12000 + 1226 from rfl, iterDigits_add, h5]
      exact pairEq_eq_true _ _ cp_B27_N6
    exact h6
  have hp : iterDigits 27 756 ([24, 15, 13, 3], [23, 21, 6]) = ([24, 15, 13, 3], [23, 21, 6]) := by
    exact pairEq_eq_true _ _ cp_B27_p0
  rw [iterDigits_add, hN, hp]

private lemma cycle_B28 : checkCycleDigits 28 1278 576 = true := by decide +kernel
private lemma cycle_B29 : checkCycleDigits 29 981 1776 = true := by decide +kernel
private lemma cp_B30_N0 : pairEq (iterDigits 30 1019 ([], [1])) ([28, 14, 10, 8], [25, 17, 13, 2]) = true := by decide +kernel
private lemma cp_B30_p0 : pairEq (iterDigits 30 2000 ([28, 14, 10, 8], [25, 17, 13, 2])) ([26, 24, 23, 14, 5], [24, 22, 19, 16, 3]) = true := by decide +kernel
private lemma cp_B30_p1 : pairEq (iterDigits 30 2000 ([26, 24, 23, 14, 5], [24, 22, 19, 16, 3])) ([29, 23, 11, 8], [28, 25, 14, 12]) = true := by decide +kernel
private lemma cp_B30_p2 : pairEq (iterDigits 30 102 ([29, 23, 11, 8], [28, 25, 14, 12])) ([28, 14, 10, 8], [25, 17, 13, 2]) = true := by decide +kernel
private lemma cycle_eq_B30 : iterDigits 30 (1019 + 4102) ([], [1]) = iterDigits 30 1019 ([], [1]) := by
  have hN : iterDigits 30 1019 ([], [1]) = ([28, 14, 10, 8], [25, 17, 13, 2]) := by
    exact pairEq_eq_true _ _ cp_B30_N0
  have hp : iterDigits 30 4102 ([28, 14, 10, 8], [25, 17, 13, 2]) = ([28, 14, 10, 8], [25, 17, 13, 2]) := by
    have h0 : iterDigits 30 2000 ([28, 14, 10, 8], [25, 17, 13, 2]) = ([26, 24, 23, 14, 5], [24, 22, 19, 16, 3]) := pairEq_eq_true _ _ cp_B30_p0
    have h1 : iterDigits 30 4000 ([28, 14, 10, 8], [25, 17, 13, 2]) = ([29, 23, 11, 8], [28, 25, 14, 12]) := by
      rw [show (4000 : ℕ) = 2000 + 2000 from rfl, iterDigits_add, h0]
      exact pairEq_eq_true _ _ cp_B30_p1
    have h2 : iterDigits 30 4102 ([28, 14, 10, 8], [25, 17, 13, 2]) = ([28, 14, 10, 8], [25, 17, 13, 2]) := by
      rw [show (4102 : ℕ) = 4000 + 102 from rfl, iterDigits_add, h1]
      exact pairEq_eq_true _ _ cp_B30_p2
    exact h2
  rw [iterDigits_add, hN, hp]


/-- Unconditional kernel-certified eventual periodicity for all bases `2 ≤ B ≤ 30`. -/
theorem periodic_le_30 (B : ℕ) (hB : 2 ≤ B) (h30 : B ≤ 30) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b B (k + p) = b B k := by
  interval_cases B
  · exact periodic_of_checkCycle 2 1 1 (by omega) (by decide) cycle_B2
  · exact periodic_of_checkCycle 3 1 3 (by omega) (by decide) cycle_B3
  · exact periodic_of_checkCycle 4 1 16 (by omega) (by decide) cycle_B4
  · exact periodic_of_checkCycle 5 1 6 (by omega) (by decide) cycle_B5
  · exact periodic_of_checkCycle 6 1 20 (by omega) (by decide) cycle_B6
  · exact periodic_of_checkCycle 7 1 24 (by omega) (by decide) cycle_B7
  · exact periodic_of_checkCycle 8 1 16 (by omega) (by decide) cycle_B8
  · exact periodic_of_checkCycle 9 20 36 (by omega) (by decide) cycle_B9
  · exact periodic_of_checkCycle 10 76 120 (by omega) (by decide) cycle_B10
  · exact periodic_of_checkCycle 11 19 300 (by omega) (by decide) cycle_B11
  · exact periodic_of_checkCycle 12 1 20 (by omega) (by decide) cycle_B12
  · exact periodic_of_checkCycle 13 225 288 (by omega) (by decide) cycle_B13
  · exact periodic_of_checkCycle 14 116 28 (by omega) (by decide) cycle_B14
  · exact periodic_of_checkCycle 15 87 192 (by omega) (by decide) cycle_B15
  · exact periodic_of_checkCycle 16 334 200 (by omega) (by decide) cycle_B16
  · exact periodic_of_checkCycle 17 136 552 (by omega) (by decide) cycle_B17
  · exact periodic_of_checkCycle 18 355 180 (by omega) (by decide) cycle_B18
  · exact periodic_of_checkCycle 19 565 192 (by omega) (by decide) cycle_B19
  · exact periodic_of_checkCycle 20 802 180 (by omega) (by decide) cycle_B20
  · exact periodic_of_checkCycle 21 1781 1380 (by omega) (by decide) cycle_B21
  · exact periodic_of_checkCycle 22 1074 224 (by omega) (by decide) cycle_B22
  · exact periodic_of_checkCycle 23 1084 60 (by omega) (by decide) cycle_B23
  · exact periodic_of_iter_eq 24 3287 1728 (by omega) (by decide) cycle_eq_B24
  · exact periodic_of_checkCycle 25 1476 912 (by omega) (by decide) cycle_B25
  · exact periodic_of_iter_eq 26 336 3800 (by omega) (by decide) cycle_eq_B26
  · exact periodic_of_iter_eq 27 13226 756 (by omega) (by decide) cycle_eq_B27
  · exact periodic_of_checkCycle 28 1278 576 (by omega) (by decide) cycle_B28
  · exact periodic_of_checkCycle 29 981 1776 (by omega) (by decide) cycle_B29
  · exact periodic_of_iter_eq 30 1019 4102 (by omega) (by decide) cycle_eq_B30

/-! ### Part 3: Arbitrary-length fixed points of `sortDigits 4 (x + x)` -/

private lemma addDigitsRaw_rep3 (k : ℕ) (xs : List ℕ) :
    addDigitsRaw 4 (List.replicate k 3 ++ xs) (List.replicate k 3 ++ xs) 1 =
      List.replicate k 3 ++ addDigitsRaw 4 xs xs 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, addDigitsRaw]
    have hlt : Nat.blt (3 + 3 + 1) 4 = false := rfl
    rw [hlt]
    simpa using ih

private lemma addDigitsRaw_rep2 (k : ℕ) (xs : List ℕ) :
    addDigitsRaw 4 (List.replicate k 2 ++ xs) (List.replicate k 2 ++ xs) 1 =
      List.replicate k 1 ++ addDigitsRaw 4 xs xs 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, addDigitsRaw]
    have hlt : Nat.blt (2 + 2 + 1) 4 = false := rfl
    rw [hlt]
    simpa using ih

private lemma addDigitsRaw_rep1_zero (k : ℕ) :
    addDigitsRaw 4 (List.replicate k 1) (List.replicate k 1) 0 = List.replicate k 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, addDigitsRaw]
    have hlt : Nat.blt (1 + 1 + 0) 4 = true := rfl
    rw [hlt]
    simpa using ih

private lemma addDigitsRaw_rep1_one (k : ℕ) :
    addDigitsRaw 4 (List.replicate (k + 1) 1) (List.replicate (k + 1) 1) 1 =
      3 :: List.replicate k 2 := by
  simp only [List.replicate_succ, addDigitsRaw]
  have hlt : Nat.blt (1 + 1 + 1) 4 = true := rfl
  rw [hlt]
  exact congrArg (3 :: ·) (addDigitsRaw_rep1_zero k)

private def base4FixedDigits (k : ℕ) : List ℕ :=
  List.replicate (k + 1) 3 ++ List.replicate k 2 ++ List.replicate k 1

private lemma base4FixedDigits_lt (k : ℕ) : ∀ d ∈ base4FixedDigits k, d < 4 := by
  intro d hd
  simp only [base4FixedDigits, List.mem_append, List.mem_replicate] at hd
  rcases hd with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

private lemma base4FixedDigits_pairwise (k : ℕ) : (base4FixedDigits k).Pairwise (· ≥ ·) := by
  simp only [base4FixedDigits]
  apply List.pairwise_append.mpr
  refine ⟨?_, List.pairwise_replicate.mpr (by omega), ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_replicate.mpr (by omega), List.pairwise_replicate.mpr (by omega), ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at ha hb
    omega
  · intro a ha b hb
    simp only [List.mem_append, List.mem_replicate] at ha hb
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

/-- For every `k ≥ 1`, there exists a base-4 integer `x` with exact digit length `3 * k + 1`
satisfying `sortDigits 4 (x + x) = x`. Thus `sortDigits B (x + y)` admits fixed points of
arbitrarily large digit length, ruling out any universal length-decreasing Lyapunov function
on arbitrary pairs `(x, y)`. -/
theorem exists_fixed_point_base4_arbitrary_length (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : ℕ, (Nat.digits 4 x).length = 3 * k + 1 ∧ sortDigits 4 (x + x) = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk' : 1 + m = m + 1 := Nat.add_comm 1 m
  rw [hk']
  let ds := base4FixedDigits (m + 1)
  refine ⟨Nat.ofDigits 4 ds, ?_, ?_⟩
  · have hdig : Nat.digits 4 (Nat.ofDigits 4 ds) = ds := by
      apply Nat.digits_ofDigits 4 (by omega) ds (base4FixedDigits_lt (m + 1))
      intro hne
      have hlast : ds.getLast hne = 1 := by
        simp only [ds, base4FixedDigits]
        rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_replicate]
      omega
    rw [hdig]
    simp [ds, base4FixedDigits]
    omega
  · have hsound := addSortAux_sound 4 (by omega) ds ds
      (base4FixedDigits_lt (m + 1)) (base4FixedDigits_lt (m + 1))
    rw [← hsound.2]
    have hds_eq : ds = 3 :: (List.replicate (m + 1) 3 ++
        (List.replicate (m + 1) 2 ++ List.replicate (m + 1) 1)) := by
      simp only [ds, base4FixedDigits, List.append_assoc]
      rfl
    have hraw : addDigitsRaw 4 ds ds 0 =
        2 :: (List.replicate (m + 1) 3 ++ List.replicate (m + 1) 1 ++ (3 :: List.replicate m 2)) := by
      rw [hds_eq, addDigitsRaw]
      have hlt0 : Nat.blt (3 + 3 + 0) 4 = false := rfl
      rw [hlt0]
      simp only [show 3 + 3 + 0 - 4 = 2 from rfl]
      congr 1
      rw [addDigitsRaw_rep3 (m + 1), addDigitsRaw_rep2 (m + 1), addDigitsRaw_rep1_one m]
      simp [List.append_assoc]
    have hperm_raw : (addDigitsRaw 4 ds ds 0).filter (· ≠ 0) = addDigitsRaw 4 ds ds 0 := by
      rw [List.filter_eq_self]
      intro d hd
      rw [hraw] at hd
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hd
      rcases hd with rfl | ((⟨_, rfl⟩ | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)) <;> decide
    have hperm_ds : (addDigitsRaw 4 ds ds 0).Perm ds := by
      rw [hraw]
      have hp1 : (2 :: (List.replicate (m + 1) 3 ++ List.replicate (m + 1) 1 ++
          (3 :: List.replicate m 2))).Perm
          (2 :: (3 :: (List.replicate (m + 1) 3 ++ List.replicate (m + 1) 1 ++ List.replicate m 2))) :=
        List.Perm.cons 2 List.perm_middle
      have hp2 : (2 :: (3 :: (List.replicate (m + 1) 3 ++ List.replicate (m + 1) 1 ++ List.replicate m 2))).Perm
          (3 :: (2 :: (List.replicate (m + 1) 3 ++ List.replicate (m + 1) 1 ++ List.replicate m 2))) :=
        List.Perm.swap 3 2 _
      have hp3 : (3 :: (2 :: (List.replicate (m + 1) 3 ++ List.replicate (m + 1) 1 ++ List.replicate m 2))).Perm
          (3 :: (List.replicate (m + 1) 3 ++ (2 :: (List.replicate (m + 1) 1 ++ List.replicate m 2)))) := by
        rw [List.append_assoc]
        exact List.Perm.cons 3 List.perm_middle.symm
      have hp4 : (3 :: (List.replicate (m + 1) 3 ++ (2 :: (List.replicate (m + 1) 1 ++ List.replicate m 2)))).Perm
          (3 :: (List.replicate (m + 1) 3 ++ (2 :: (List.replicate m 2 ++ List.replicate (m + 1) 1)))) :=
        List.Perm.cons 3 (List.Perm.append_left _ (List.Perm.cons 2 List.perm_append_comm))
      have hp := ((hp1.trans hp2).trans hp3).trans hp4
      have htarget : 3 :: (List.replicate (m + 1) 3 ++ (2 :: (List.replicate m 2 ++ List.replicate (m + 1) 1))) = ds := by
        rw [hds_eq]
        rfl
      rwa [htarget] at hp
    have hperm_sort : (addSortAux 4 ds ds 0 []).Perm ds := by
      have hp := addSortAux_perm 4 ds ds 0 []
      simp only [List.nil_append, hperm_raw] at hp
      exact hp.trans hperm_ds
    have hpw_sort : (addSortAux 4 ds ds 0 []).Pairwise (· ≥ ·) :=
      addSortAux_pairwise 4 ds ds 0 [] List.Pairwise.nil
    have heq : addSortAux 4 ds ds 0 [] = ds :=
      List.Perm.eq_of_pairwise' hpw_sort (base4FixedDigits_pairwise (m + 1)) hperm_sort
    rw [heq]

/-! ### Part 4: Boundedness implies eventual periodicity (Pigeonhole) -/

private lemma periodic_of_bounded (B M : ℕ) (hbound : ∀ k : ℕ, b B k < M) :
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b B (k + p) = b B k := by
  let f : Fin (M * M + 1) → Fin M × Fin M :=
    fun i => (⟨b B i.val, hbound i.val⟩, ⟨b B (i.val + 1), hbound (i.val + 1)⟩)
  have hcard : Fintype.card (Fin M × Fin M) < Fintype.card (Fin (M * M + 1)) := by
    simp [Fintype.card_prod]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have h0 : b B (i.val + (j.val - i.val)) = b B i.val := by
      have := congrArg (fun x => x.1.val) hfeq
      simpa [f, Nat.add_sub_cancel' (Nat.le_of_lt hlt)] using this.symm
    have h1 : b B (i.val + 1 + (j.val - i.val)) = b B (i.val + 1) := by
      have := congrArg (fun x => x.2.val) hfeq
      have hidx : i.val + 1 + (j.val - i.val) = j.val + 1 := by omega
      simpa [f, hidx] using this.symm
    exact ⟨j.val - i.val, by omega, i.val, repeat_tail B i.val (j.val - i.val) h0 h1⟩
  · have h0 : b B (j.val + (i.val - j.val)) = b B j.val := by
      have := congrArg (fun x => x.1.val) hfeq
      simpa [f, Nat.add_sub_cancel' (Nat.le_of_lt hgt)] using this
    have h1 : b B (j.val + 1 + (i.val - j.val)) = b B (j.val + 1) := by
      have := congrArg (fun x => x.2.val) hfeq
      have hidx : j.val + 1 + (i.val - j.val) = i.val + 1 := by omega
      simpa [f, hidx] using this
    exact ⟨i.val - j.val, by omega, j.val, repeat_tail B j.val (i.val - j.val) h0 h1⟩

end A237671R4

namespace OMA.R_oeis_a237671_R4

/-- Odd bases `B ≥ 31`: the sorted-digit Fibonacci sequence `b B` is uniformly bounded. -/
def H1 : Prop :=
  ∀ B : ℕ, 31 ≤ B → B % 2 = 1 → ∃ M : ℕ, ∀ k : ℕ, OMA.S_oeis_a237671.b B k < M

/-- Even bases `B ≥ 31`: the sorted-digit Fibonacci sequence `b B` is uniformly bounded. -/
def H2 : Prop :=
  ∀ B : ℕ, 31 ≤ B → B % 2 = 0 → ∃ M : ℕ, ∀ k : ℕ, OMA.S_oeis_a237671.b B k < M

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237671.main := by
  intro hodd heven B hB
  by_cases h30 : B ≤ 30
  · exact A237671R4.periodic_le_30 B hB h30
  · have h31 : 31 ≤ B := by omega
    rcases (show B % 2 = 1 ∨ B % 2 = 0 by omega) with hpar | hpar
    · obtain ⟨M, hM⟩ := hodd B h31 hpar
      exact A237671R4.periodic_of_bounded B M hM
    · obtain ⟨M, hM⟩ := heven B h31 hpar
      exact A237671R4.periodic_of_bounded B M hM

end OMA.R_oeis_a237671_R4
