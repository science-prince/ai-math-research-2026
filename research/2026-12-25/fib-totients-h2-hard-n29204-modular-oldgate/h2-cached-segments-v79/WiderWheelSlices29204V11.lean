import WiderOldSmallGate29204V10

namespace WiderWheelSlices29204V11
open WiderModularStripGenericV4 WiderModularData29204V7 WiderResidualData
open WiderRankAPCount WiderRankAPWheel

private theorem seqEq : ∀ n, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seqEq n,seqEq (n+1)]

theorem quotientBlockSound {m D q : Nat}
    (hm : m < 2^15) (ok : smallBlock m D q) :
    ((WiderRankFastCutoff.fastFib m) / D).Coprime q := by
  let F := WiderRankFastCutoff.fastFib m
  let C := F/D
  have er : WiderFrontRankCore.resIter (D*q) 15 m = F % (D*q) := by
    change WiderFrontRankCore.resIter (D*q) 15 m = WiderRankFastCutoff.fastFib m % (D*q)
    rw [WiderFrontRankCore.resIter_eq _ _ _ hm,seqEq,WiderRankFastCutoff.fastFib_eq hm]
  have ep : WiderFrontRankCore.resIter (D*q) 15 m / D = C % q := by
    rw [er]
    exact Nat.mod_mul_right_div_self F D q
  change Nat.Coprime (WiderFrontRankCore.resIter (D*q) 15 m / D) q at ok
  rw [ep] at ok
  change C.gcd q = 1
  rw [Nat.gcd_comm C q,Nat.gcd_rec]
  exact ok

theorem emptyTail (W lo hi s a h : Nat) :
    ∀ start, hi < s*start+a → apWheelTree W lo hi s a h start = 1 := by
  induction h with
  | zero =>
    intro start outside
    change (if lo < s*start+a ∧ s*start+a ≤ hi ∧ (s*start+a).gcd W = 1
      then s*start+a else 1) = 1
    exact if_neg (fun b => (Nat.not_le_of_gt outside) b.2.1)
  | succ h ih =>
    intro start outside
    have outsideR : hi < s*(start+2^h)+a :=
      Nat.lt_of_lt_of_le outside
        (Nat.add_le_add_right (Nat.mul_le_mul_left s (Nat.le_add_right _ _)) a)
    change apWheelTree W lo hi s a h start *
      apWheelTree W lo hi s a h (start+2^h) = 1
    rw [ih start outside, ih (start+2^h) outsideR, Nat.one_mul]

theorem coprimeTreeFromSlices (C W lo hi s a h k : Nat) :
    ∀ start, (∀ i, i < 2^k →
      C.Coprime (apWheelTree W lo hi s a h (start+2^h*i))) →
      C.Coprime (apWheelTree W lo hi s a (h+k) start) := by
  induction k with
  | zero =>
    intro start H
    simpa only [Nat.add_zero,Nat.mul_zero] using H 0 (by decide)
  | succ k ih =>
    intro start H
    change C.Coprime (apWheelTree W lo hi s a (h+k) start *
      apWheelTree W lo hi s a (h+k) (start+2^(h+k)))
    refine Nat.coprime_mul_iff_right.mpr ⟨ih start ?_,ih (start+2^(h+k)) ?_⟩
    · intro i hi
      apply H i
      rw [Nat.pow_succ,Nat.mul_two]
      omega
    · intro i hi
      have hi' : 2^k+i < 2^(k+1) := by
        rw [Nat.pow_succ,Nat.mul_two]
        omega
      have eq : (start+2^(h+k))+2^h*i = start+2^h*(2^k+i) := by
        rw [Nat.pow_add,Nat.mul_add,Nat.add_assoc]
      rw [eq]
      exact H (2^k+i) hi'

theorem exactOldProgressionBySlices {m D W lo cut a s h count : Nat}
    (hm : m < 2^15) (hs : 0 < s)
    (fit : h ≤ (before a s cut - before a s lo).log2 + 1)
    (endBound : before a s cut ≤ before a s lo + 2^h*count)
    (H : ∀ i, i < count →
      smallBlock m D (apWheelTree W lo cut s a h (before a s lo + 2^h*i))) :
    WiderRankCutoffWheel.checkProgression ((WiderRankFastCutoff.fastFib m) / D) W lo cut a s = true := by
  let k := (before a s cut - before a s lo).log2 + 1
  let start := before a s lo
  let C := (WiderRankFastCutoff.fastFib m) / D
  change (C.gcd (apWheelTree W lo cut s a k start) == 1) = true
  apply beq_iff_eq.mpr
  change C.Coprime (apWheelTree W lo cut s a k start)
  have ek : k = h+(k-h) := (Nat.add_sub_of_le fit).symm
  rw [ek]
  apply coprimeTreeFromSlices C W lo cut s a h (k-h) start
  intro i _
  by_cases ib : i < count
  · exact quotientBlockSound hm (H i ib)
  · have il : count ≤ i := Nat.le_of_not_gt ib
    have jbound : before a s cut ≤ start+2^h*i := Nat.le_trans endBound
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ il) start)
    have out : cut < s*(start+2^h*i)+a := by
      apply Nat.lt_of_not_ge
      intro hle
      have hle' : a+s*(start+2^h*i) ≤ cut := by simpa only [Nat.add_comm] using hle
      exact (Nat.not_lt_of_ge jbound) ((before_spec hs).mpr hle')
    have ee := emptyTail W lo cut s a h (start+2^h*i) out
    simpa only [ee] using Nat.coprime_one_right C

#print axioms quotientBlockSound
#print axioms emptyTail
#print axioms coprimeTreeFromSlices
#print axioms exactOldProgressionBySlices

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem actualOldGap : r.cheapGap := by decide +kernel
#print axioms actualOldGap

abbrev c29204 : Nat := WiderRankFastCutoff.fastFib 29204 / powers ex

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sample32 : c29204.Coprime (apWheelTree 30030 1001 1793133 98 1 5 16200) :=
  @quotientBlockSound 29204 (powers ex) (apWheelTree 30030 1001 1793133 98 1 5 16200) (by decide) (by decide +kernel)
#print axioms sample32

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sample64 : c29204.Coprime (apWheelTree 30030 1001 1793133 98 1 6 16400) :=
  @quotientBlockSound 29204 (powers ex) (apWheelTree 30030 1001 1793133 98 1 6 16400) (by decide) (by decide +kernel)
#print axioms sample64

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem sample128 : c29204.Coprime (apWheelTree 30030 1001 1793133 98 1 7 16500) :=
  @quotientBlockSound 29204 (powers ex) (apWheelTree 30030 1001 1793133 98 1 7 16500) (by decide) (by decide +kernel)
#print axioms sample128

end WiderWheelSlices29204V11
