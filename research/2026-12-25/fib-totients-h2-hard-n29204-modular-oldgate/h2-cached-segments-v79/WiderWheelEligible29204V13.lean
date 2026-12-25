import WiderWheelSlices29204V11

namespace WiderWheelEligible29204V13
open WiderResidualData WiderModularStripGenericV4 WiderModularData29204V7
open WiderWheelSlices29204V11 WiderRankCutoffWheel

def shortEligible (m D threshold : Nat) : List Nat :=
  WiderSmallDivisor.minimalCover
    ((WiderSmallDivisor.divs178 m).filter
      (fun d => if threshold ≤ d then true
        else decide (¬ WiderRankFastCutoff.fastFib d ∣ D)))

private theorem boolEqOfTruth (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem survivorWithoutLargeFib {m d D C threshold : Nat}
    (hm : 0 < m) (hM : m < 2^15) (hd : 0 < d) (hdm : d ∣ m)
    (hD : 0 < D) (cop : C.Coprime D) (eF : D*C = WiderRankFastCutoff.fastFib m)
    (ht : threshold < 2^15) (hb : D < WiderRankFastCutoff.fastFib threshold) :
    decide (1 < C.gcd (WiderRankFastCutoff.fastFib d)) =
      (if threshold ≤ d then true else decide (¬ WiderRankFastCutoff.fastFib d ∣ D)) := by
  let f := WiderRankFastCutoff.fastFib d
  have dm := Nat.le_of_dvd hm hdm
  have hdmax := Nat.lt_of_le_of_lt dm hM
  have fp : 0 < f := by
    change 0 < WiderRankFastCutoff.fastFib d
    rw [WiderRankFastCutoff.fastFib_eq hdmax]
    exact Nat.fib_pos.mpr hd
  have fd : f ∣ D*C := by
    change WiderRankFastCutoff.fastFib d ∣ D*C
    rw [eF,WiderRankFastCutoff.fastFib_eq hM,WiderRankFastCutoff.fastFib_eq hdmax]
    exact Nat.fib_dvd d m hdm
  have H : 1 < C.gcd f ↔ ¬ f ∣ D := by
    constructor
    · intro hh hf
      have xx := Nat.Coprime.coprime_dvd_right hf cop
      change C.gcd f = 1 at xx
      omega
    · intro hf
      by_contra hh
      have ep : 0 < C.gcd f := Nat.gcd_pos_of_pos_right _ fp
      have g : C.gcd f = 1 := by omega
      have cop' : f.Coprime C := Nat.Coprime.symm g
      exact hf (Nat.Coprime.dvd_of_dvd_mul_right cop' fd)
  by_cases hh : threshold ≤ d
  · have ord : WiderRankFastCutoff.fastFib threshold ≤ f := by
      calc
        _ = Nat.fib threshold := WiderRankFastCutoff.fastFib_eq ht
        _ ≤ Nat.fib d := Nat.fib_mono hh
        _ = f := (WiderRankFastCutoff.fastFib_eq hdmax).symm
    have ndiv : ¬ f ∣ D := fun hh' =>
      (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hb ord)) (Nat.le_of_dvd hD hh')
    exact by simpa only [if_pos hh] using decide_eq_true_eq.mpr (H.mpr ndiv)
  · apply boolEqOfTruth
    simpa only [if_neg hh,decide_eq_true_eq] using H

theorem exactEligibleBridge {m fuel D C threshold : Nat} {L : List Nat}
    (hm : 0 < m) (hM : m < 2^15)
    (hD : 0 < D) (cop : C.Coprime D) (eF : D*C = WiderRankFastCutoff.fastFib m)
    (hstrip : WiderRankStripped.stripMany fuel L (WiderRankFastCutoff.fastFib m) = C)
    (ht : threshold < 2^15) (hb : D < WiderRankFastCutoff.fastFib threshold) :
    WiderRankFastCutoff.eligible m fuel L = shortEligible m D threshold := by
  unfold WiderRankFastCutoff.eligible shortEligible WiderRankStripped.survivingDivisors
  rw [hstrip]
  apply congrArg WiderSmallDivisor.minimalCover
  apply List.filter_congr
  intro d hd
  have Hd := WiderSmallDivisor.divs178_sound hm hd
  exact survivorWithoutLargeFib hm hM Hd.1 Hd.2 hD cop eF ht hb

#print axioms survivorWithoutLargeFib
#print axioms exactEligibleBridge

private theorem seqEq : ∀ n, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seqEq n,seqEq (n+1)]

private theorem resEq {m Q : Nat} (hm : m < 2^15) :
    WiderFrontRankCore.resIter Q 15 m = WiderRankFastCutoff.fastFib m % Q := by
  rw [WiderFrontRankCore.resIter_eq _ _ _ hm,seqEq,WiderRankFastCutoff.fastFib_eq hm]

private theorem divisorExact : powers ex ∣ WiderRankFastCutoff.fastFib 29204 :=
  Nat.dvd_of_mod_eq_zero (Eq.trans (@resEq 29204 (powers ex) (by decide)).symm dSmall)

theorem cFactor :
    powers ex * c29204 = WiderRankFastCutoff.fastFib 29204 :=
  Nat.mul_div_cancel' divisorExact

theorem cCoprimeDivisor : c29204.Coprime (powers ex) := by
  have ek : powers ex = (keys ex).prod := by decide +kernel
  have mk : (keys ex).prod ∈ allBlocks := by decide +kernel
  have a : c29204.Coprime (keys ex).prod :=
    @quotientBlockSound 29204 (powers ex) (keys ex).prod (by decide) (blocksGood _ mk)
  exact Eq.mpr (congrArg (fun t : Nat => c29204.Coprime t) ek) a

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem eligibleLiteral : shortEligible 29204 (powers ex) 196 = [49,149] := by
  decide +kernel

theorem oldEligible :
    WiderRankFastCutoff.eligible r.lower 64 r.lowerPrimes = [49,149] :=
  Eq.trans
    (@exactEligibleBridge 29204 64 (powers ex) c29204 196 (keys ex)
      (by decide) (by decide) (by decide) cCoprimeDivisor cFactor
      WiderOldSmallGate29204V10.exactCofactor (by decide) (by decide +kernel))
    eligibleLiteral

#print axioms cFactor
#print axioms cCoprimeDivisor
#print axioms eligibleLiteral
#print axioms oldEligible

theorem oldWheelByFour
    (h0 : checkProgression c29204 30030 1001 1793133 1 98 = true)
    (h1 : checkProgression c29204 30030 1001 1793133 97 98 = true)
    (h2 : checkProgression c29204 30030 1001 1793133 1 298 = true)
    (h3 : checkProgression c29204 30030 1001 1793133 297 298 = true) :
    WiderResidualBatch.wheeled r = true := by
  unfold WiderResidualBatch.wheeled WiderRankFastCutoff.checks
  rw [oldEligible, WiderOldSmallGate29204V10.exactCofactor]
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h0,h1⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h2,h3⟩,rfl⟩⟩

#print axioms oldWheelByFour

def blockFirst (i : Nat) : Nat :=
  WiderRankAPWheel.apWheelTree 30030 1001 1793133 98 1 7 (11+128*i)

def firstStreamCheck (i : Nat) : Bool :=
  decide (smallBlock 29204 (powers ex) (blockFirst i))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem batch0 : (List.range 4).all firstStreamCheck = true := by
  decide +kernel
#print axioms batch0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem batch1 : (List.range 4).all (fun i => firstStreamCheck (4+i)) = true := by
  decide +kernel
#print axioms batch1

theorem firstEightVerified (i : Nat) (hi : i < 8) :
    smallBlock 29204 (powers ex) (blockFirst i) := by
  by_cases hh : i < 4
  · have H := (List.all_eq_true.mp batch0) i (List.mem_range.mpr hh)
    exact of_decide_eq_true H
  · have j : i-4 < 4 := by omega
    have H := (List.all_eq_true.mp batch1) (i-4) (List.mem_range.mpr j)
    have e : 4+(i-4)=i := by omega
    change firstStreamCheck (4+(i-4))=true at H
    rw [e] at H
    exact of_decide_eq_true H
#print axioms firstEightVerified

end WiderWheelEligible29204V13
