import WiderWheelEligible29204V13

namespace WiderHardData11570V21
open WiderResidualData WiderModularStripGenericV4 WiderModularData29204V7
open WiderWheelSlices29204V11 WiderWheelEligible29204V13

def factors : Exponents := [(2,1),(13,1),(37,1),(113,1),(173,1),(421,1),(797,1),(1217,1),(3457,1),(42293,1),(54833,1),(514229,1)]
def r11570 : Row := ⟨11570,751805,true,[2, 13, 37, 113, 173, 421, 797, 1217, 3457, 42293, 54833, 514229],[5, 11, 131, 179, 233, 521, 1069, 2081, 24571, 208261]⟩
abbrev C : Nat := WiderRankFastCutoff.fastFib 11571 / powers factors
def ranks11570 : List Nat := [551, 203, 87, 133]

private def tdLoop (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if p < d * d then true else (p % d != 0 && tdLoop p fuel (d + 1))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem tdLoop_sound (p : ℕ) : ∀ fuel d, tdLoop p fuel d = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [tdLoop] at h
  | succ fuel ih =>
    intro d h e hde hep hdvd
    simp only [tdLoop] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [hlt, if_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with heq | hlt2
      · subst heq; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 e hlt2 hep hdvd

private def isPrimeTD (p : ℕ) : Bool := decide (2 ≤ p) && tdLoop p 1450 2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime_of_td {p : ℕ} (h : isPrimeTD p = true) : p.Prime := by
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  exact tdLoop_sound p 1450 2 h.2 _ hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)


set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem exactTrialKeys : (keys factors).all isPrimeTD = true := by decide +kernel

theorem keysPrime (p : Nat) (hp : p ∈ keys factors) : p.Prime :=
  prime_of_td ((List.all_eq_true.mp exactTrialKeys) p hp)

private theorem exBound (p : Nat × Nat) (hp : p ∈ factors) : p.2 ≤ 64 :=
  of_decide_eq_true ((List.all_eq_true.mp
    (show factors.all (fun z => decide (z.2 ≤ (64:Nat))) = true by decide)) p hp)

private theorem joinAll (f : Nat → Bool) (a b : List Nat)
    (h : a.all f = true) (g : b.all f = true) : (a++b).all f = true := by
  simp only [List.all_append,h,g,Bool.true_and]

def part0 : List Nat := [699686633331530968391872105100639040000, 117185449020601917433350582531875471213]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart0 : part0.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart0

def part1 : List Nat := [1136346917477773178942732284246743713203, 2926941502295236828970050966794481268381]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart1 : part1.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart1

def part2 : List Nat := [732784939506751445188797868886441727269, 30324914675758041192281132037539557679]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart2 : part2.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart2

def part3 : List Nat := [424245566722244859638729967853263291607, 2755491100416560482299846665881929404923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart3 : part3.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart3

def part4 : List Nat := [24060581762701535131589025916732266917, 106768633290740064373724085541823957261]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart4 : part4.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart4

def part5 : List Nat := [403323543826671667708586382524878143061, 971230541]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart5 : part5.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart5

def part6 : List Nat := [31658990210707486823501696883931114]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart6 : part6.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart6

def blocks : List Nat := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem factorsExact : blocks.prod = WiderRankFastCutoff.q1001 * (keys factors).prod := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem dSmall : WiderFrontRankCore.resIter (powers factors) 15 11571 = 0 := by decide +kernel

theorem allGood : blocks.all (fun q => decide (smallBlock 11571 (powers factors) q)) = true :=
  (@joinAll (fun q => decide (smallBlock 11571 (powers factors) q)) part0 (part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6) checkPart0 (@joinAll (fun q => decide (smallBlock 11571 (powers factors) q)) part1 (part2 ++ part3 ++ part4 ++ part5 ++ part6) checkPart1 (@joinAll (fun q => decide (smallBlock 11571 (powers factors) q)) part2 (part3 ++ part4 ++ part5 ++ part6) checkPart2 (@joinAll (fun q => decide (smallBlock 11571 (powers factors) q)) part3 (part4 ++ part5 ++ part6) checkPart3 (@joinAll (fun q => decide (smallBlock 11571 (powers factors) q)) part4 (part5 ++ part6) checkPart4 (@joinAll (fun q => decide (smallBlock 11571 (powers factors) q)) part5 (part6) checkPart5 checkPart6))))))

theorem blocksGood (q : Nat) (hq : q ∈ blocks) : smallBlock 11571 (powers factors) q :=
  of_decide_eq_true ((List.all_eq_true.mp allGood) q hq)

theorem oldPair : WiderRankStripped.stripMany 64 r11570.lowerPrimes (WiderRankFastCutoff.fastFib r11570.lower) = C ∧
    C.Coprime WiderRankFastCutoff.q1001 :=
  @directWithoutUnsplitResidue 11571 64 WiderRankFastCutoff.q1001 factors blocks
    (by decide) (by decide) (by decide) keysPrime exBound factorsExact dSmall blocksGood

theorem oldCofactor :
    WiderRankStripped.stripMany 64 r11570.lowerPrimes (WiderRankFastCutoff.fastFib r11570.lower) = C :=
  oldPair.1

theorem oldSmallGate : WiderResidualBatch.smallCoprime r11570 :=
  Eq.mpr (congrArg (fun q : Nat => q.Coprime WiderRankFastCutoff.q1001) oldPair.1) oldPair.2

private theorem seqEq : ∀ n, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seqEq n,seqEq (n+1)]

private theorem resEq (n Q : Nat) (hn : n < 2^15) :
    WiderFrontRankCore.resIter Q 15 n = WiderRankFastCutoff.fastFib n % Q := by
  rw [WiderFrontRankCore.resIter_eq _ _ _ hn,seqEq,WiderRankFastCutoff.fastFib_eq hn]

theorem cFactor : powers factors * C = WiderRankFastCutoff.fastFib 11571 :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((resEq 11571 (powers factors) (by decide)).symm.trans dSmall))

theorem coprimeD : C.Coprime (powers factors) :=
  @quotientBlockSound 11571 (powers factors) (powers factors) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem eligibleLiteral : shortEligible 11571 (powers factors) 167 = ranks11570 := by decide +kernel

theorem oldEligible : WiderRankFastCutoff.eligible r11570.lower 64 r11570.lowerPrimes = ranks11570 :=
  Eq.trans (@exactEligibleBridge 11571 64 (powers factors) C 167 (keys factors)
    (by decide) (by decide) (by decide) coprimeD cFactor oldCofactor (by decide) (by decide +kernel))
    eligibleLiteral

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem oldGap : r11570.cheapGap := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem oldPrimes : WiderResidualBatch.primeLists r11570 = true := by decide +kernel
#print axioms exactTrialKeys
#print axioms factorsExact
#print axioms dSmall
#print axioms allGood
#print axioms blocksGood
#print axioms oldPair
#print axioms oldCofactor
#print axioms oldSmallGate
#print axioms cFactor
#print axioms coprimeD
#print axioms eligibleLiteral
#print axioms oldEligible
#print axioms oldGap
#print axioms oldPrimes

end WiderHardData11570V21
