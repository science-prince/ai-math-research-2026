import WiderWheelEligible29204V13

namespace WiderHardData14791V26
open WiderResidualData WiderModularStripGenericV4 WiderModularData29204V7
open WiderWheelSlices29204V11 WiderWheelEligible29204V13

def factors : Exponents := [(3,1),(7,1),(3697,1),(6709,1),(144481,1)]
def rowData : Row := ⟨14791,454213,true,[3, 7, 3697, 6709, 144481],[13]⟩
abbrev C : Nat := WiderRankFastCutoff.fastFib 14792 / powers factors
def ranksExact : List Nat := [43]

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
theorem checkPart0 : part0.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart0

def part1 : List Nat := [1136346917477773178942732284246743713203, 2926941502295236828970050966794481268381]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart1 : part1.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart1

def part2 : List Nat := [732784939506751445188797868886441727269, 30324914675758041192281132037539557679]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart2 : part2.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart2

def part3 : List Nat := [424245566722244859638729967853263291607, 2755491100416560482299846665881929404923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart3 : part3.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart3

def part4 : List Nat := [24060581762701535131589025916732266917, 106768633290740064373724085541823957261]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart4 : part4.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart4

def part5 : List Nat := [403323543826671667708586382524878143061, 971230541]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart5 : part5.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart5

def part6 : List Nat := [75255332002473]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart6 : part6.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart6

def blocks : List Nat := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem factorsExact : blocks.prod = WiderRankFastCutoff.q1001 * (keys factors).prod := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem dSmall : WiderFrontRankCore.resIter (powers factors) 15 14792 = 0 := by decide +kernel

theorem allGood : blocks.all (fun q => decide (smallBlock 14792 (powers factors) q)) = true :=
  (@joinAll (fun q => decide (smallBlock 14792 (powers factors) q)) part0 (part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6) checkPart0 (@joinAll (fun q => decide (smallBlock 14792 (powers factors) q)) part1 (part2 ++ part3 ++ part4 ++ part5 ++ part6) checkPart1 (@joinAll (fun q => decide (smallBlock 14792 (powers factors) q)) part2 (part3 ++ part4 ++ part5 ++ part6) checkPart2 (@joinAll (fun q => decide (smallBlock 14792 (powers factors) q)) part3 (part4 ++ part5 ++ part6) checkPart3 (@joinAll (fun q => decide (smallBlock 14792 (powers factors) q)) part4 (part5 ++ part6) checkPart4 (@joinAll (fun q => decide (smallBlock 14792 (powers factors) q)) part5 (part6) checkPart5 checkPart6))))))

theorem blocksGood (q : Nat) (hq : q ∈ blocks) : smallBlock 14792 (powers factors) q :=
  of_decide_eq_true ((List.all_eq_true.mp allGood) q hq)

theorem oldPair : WiderRankStripped.stripMany 64 rowData.lowerPrimes (WiderRankFastCutoff.fastFib rowData.lower) = C ∧
    C.Coprime WiderRankFastCutoff.q1001 :=
  @directWithoutUnsplitResidue 14792 64 WiderRankFastCutoff.q1001 factors blocks
    (by decide) (by decide) (by decide) keysPrime exBound factorsExact dSmall blocksGood

theorem oldCofactor :
    WiderRankStripped.stripMany 64 rowData.lowerPrimes (WiderRankFastCutoff.fastFib rowData.lower) = C :=
  oldPair.1

theorem oldSmallGate : WiderResidualBatch.smallCoprime rowData :=
  Eq.mpr (congrArg (fun q : Nat => q.Coprime WiderRankFastCutoff.q1001) oldPair.1) oldPair.2

private theorem seqEq : ∀ n, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seqEq n,seqEq (n+1)]

private theorem resEq (n Q : Nat) (hn : n < 2^15) :
    WiderFrontRankCore.resIter Q 15 n = WiderRankFastCutoff.fastFib n % Q := by
  rw [WiderFrontRankCore.resIter_eq _ _ _ hn,seqEq,WiderRankFastCutoff.fastFib_eq hn]

theorem cFactor : powers factors * C = WiderRankFastCutoff.fastFib 14792 :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((resEq 14792 (powers factors) (by decide)).symm.trans dSmall))

theorem coprimeD : C.Coprime (powers factors) :=
  @quotientBlockSound 14792 (powers factors) (powers factors) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem eligibleLiteral : shortEligible 14792 (powers factors) 69 = ranksExact := by decide +kernel

theorem oldEligible : WiderRankFastCutoff.eligible rowData.lower 64 rowData.lowerPrimes = ranksExact :=
  Eq.trans (@exactEligibleBridge 14792 64 (powers factors) C 69 (keys factors)
    (by decide) (by decide) (by decide) coprimeD cFactor oldCofactor (by decide) (by decide +kernel))
    eligibleLiteral

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem oldGap : rowData.cheapGap := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem oldPrimes : WiderResidualBatch.primeLists rowData = true := by decide +kernel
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

end WiderHardData14791V26

namespace WiderHardWheel14791V26
open WiderResidualData WiderModularStripGenericV4 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel WiderHardData14791V26

def piece (a s h lo i : Nat) :=
  apWheelTree 30030 1001 454213 s a h (lo+2^h*i)

def test (a s h lo i : Nat) : Bool :=
  decide (smallBlock 14792 (powers factors) (piece a s h lo i))

def Claim (a s h lo l u : Nat) : Prop :=
  ∀ i, l ≤ i → i < u → smallBlock 14792 (powers factors) (piece a s h lo i)

theorem pack {a s h lo l k : Nat}
    (H : (List.range k).all (fun i => test a s h lo (l+i)) = true) :
    Claim a s h lo l (l+k) := by
  intro i hl hu
  have hi : i-l < k := by omega
  have T := (List.all_eq_true.mp H) (i-l) (List.mem_range.mpr hi)
  change test a s h lo (l+(i-l)) = true at T
  have e : l+(i-l)=i := Nat.add_sub_of_le hl
  rw [e] at T
  exact of_decide_eq_true T

theorem join {a s h lo l k u : Nat} (L : Claim a s h lo l k) (R : Claim a s h lo k u) :
    Claim a s h lo l u := by
  intro i hl hu
  by_cases hs : i < k
  · exact L i hl hs
  · exact R i (Nat.le_of_not_gt hs) hu


set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_0 : (List.range 4).all (fun z => test 1 86 7 12 (0+z)) = true := by
  decide +kernel
#print axioms checked0_0

theorem part0_0 : Claim 1 86 7 12 0 4 := @pack 1 86 7 12 0 4 checked0_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_1 : (List.range 4).all (fun z => test 1 86 7 12 (4+z)) = true := by
  decide +kernel
#print axioms checked0_1

theorem part0_1 : Claim 1 86 7 12 4 8 := @pack 1 86 7 12 4 4 checked0_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_2 : (List.range 4).all (fun z => test 1 86 7 12 (8+z)) = true := by
  decide +kernel
#print axioms checked0_2

theorem part0_2 : Claim 1 86 7 12 8 12 := @pack 1 86 7 12 8 4 checked0_2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_3 : (List.range 4).all (fun z => test 1 86 7 12 (12+z)) = true := by
  decide +kernel
#print axioms checked0_3

theorem part0_3 : Claim 1 86 7 12 12 16 := @pack 1 86 7 12 12 4 checked0_3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_4 : (List.range 4).all (fun z => test 1 86 7 12 (16+z)) = true := by
  decide +kernel
#print axioms checked0_4

theorem part0_4 : Claim 1 86 7 12 16 20 := @pack 1 86 7 12 16 4 checked0_4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_5 : (List.range 4).all (fun z => test 1 86 7 12 (20+z)) = true := by
  decide +kernel
#print axioms checked0_5

theorem part0_5 : Claim 1 86 7 12 20 24 := @pack 1 86 7 12 20 4 checked0_5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_6 : (List.range 4).all (fun z => test 1 86 7 12 (24+z)) = true := by
  decide +kernel
#print axioms checked0_6

theorem part0_6 : Claim 1 86 7 12 24 28 := @pack 1 86 7 12 24 4 checked0_6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_7 : (List.range 4).all (fun z => test 1 86 7 12 (28+z)) = true := by
  decide +kernel
#print axioms checked0_7

theorem part0_7 : Claim 1 86 7 12 28 32 := @pack 1 86 7 12 28 4 checked0_7

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_8 : (List.range 4).all (fun z => test 1 86 7 12 (32+z)) = true := by
  decide +kernel
#print axioms checked0_8

theorem part0_8 : Claim 1 86 7 12 32 36 := @pack 1 86 7 12 32 4 checked0_8

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_9 : (List.range 4).all (fun z => test 1 86 7 12 (36+z)) = true := by
  decide +kernel
#print axioms checked0_9

theorem part0_9 : Claim 1 86 7 12 36 40 := @pack 1 86 7 12 36 4 checked0_9

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_10 : (List.range 2).all (fun z => test 1 86 7 12 (40+z)) = true := by
  decide +kernel
#print axioms checked0_10

theorem part0_10 : Claim 1 86 7 12 40 42 := @pack 1 86 7 12 40 2 checked0_10

theorem stream0 : Claim 1 86 7 12 0 42 := (join (join (join part0_0 part0_1) (join part0_2 (join part0_3 part0_4))) (join (join part0_5 (join part0_6 part0_7)) (join part0_8 (join part0_9 part0_10))))
theorem original0 : checkProgression C 30030 1001 454213 1 86 = true :=
  @exactOldProgressionBySlices 14792 (powers factors) 30030 1001 454213 1 86 7 42
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream0 z (Nat.zero_le z) hz)
#print axioms original0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_0 : (List.range 4).all (fun z => test 85 86 7 11 (0+z)) = true := by
  decide +kernel
#print axioms checked1_0

theorem part1_0 : Claim 85 86 7 11 0 4 := @pack 85 86 7 11 0 4 checked1_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_1 : (List.range 4).all (fun z => test 85 86 7 11 (4+z)) = true := by
  decide +kernel
#print axioms checked1_1

theorem part1_1 : Claim 85 86 7 11 4 8 := @pack 85 86 7 11 4 4 checked1_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_2 : (List.range 4).all (fun z => test 85 86 7 11 (8+z)) = true := by
  decide +kernel
#print axioms checked1_2

theorem part1_2 : Claim 85 86 7 11 8 12 := @pack 85 86 7 11 8 4 checked1_2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_3 : (List.range 4).all (fun z => test 85 86 7 11 (12+z)) = true := by
  decide +kernel
#print axioms checked1_3

theorem part1_3 : Claim 85 86 7 11 12 16 := @pack 85 86 7 11 12 4 checked1_3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_4 : (List.range 4).all (fun z => test 85 86 7 11 (16+z)) = true := by
  decide +kernel
#print axioms checked1_4

theorem part1_4 : Claim 85 86 7 11 16 20 := @pack 85 86 7 11 16 4 checked1_4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_5 : (List.range 4).all (fun z => test 85 86 7 11 (20+z)) = true := by
  decide +kernel
#print axioms checked1_5

theorem part1_5 : Claim 85 86 7 11 20 24 := @pack 85 86 7 11 20 4 checked1_5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_6 : (List.range 4).all (fun z => test 85 86 7 11 (24+z)) = true := by
  decide +kernel
#print axioms checked1_6

theorem part1_6 : Claim 85 86 7 11 24 28 := @pack 85 86 7 11 24 4 checked1_6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_7 : (List.range 4).all (fun z => test 85 86 7 11 (28+z)) = true := by
  decide +kernel
#print axioms checked1_7

theorem part1_7 : Claim 85 86 7 11 28 32 := @pack 85 86 7 11 28 4 checked1_7

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_8 : (List.range 4).all (fun z => test 85 86 7 11 (32+z)) = true := by
  decide +kernel
#print axioms checked1_8

theorem part1_8 : Claim 85 86 7 11 32 36 := @pack 85 86 7 11 32 4 checked1_8

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_9 : (List.range 4).all (fun z => test 85 86 7 11 (36+z)) = true := by
  decide +kernel
#print axioms checked1_9

theorem part1_9 : Claim 85 86 7 11 36 40 := @pack 85 86 7 11 36 4 checked1_9

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_10 : (List.range 2).all (fun z => test 85 86 7 11 (40+z)) = true := by
  decide +kernel
#print axioms checked1_10

theorem part1_10 : Claim 85 86 7 11 40 42 := @pack 85 86 7 11 40 2 checked1_10

theorem stream1 : Claim 85 86 7 11 0 42 := (join (join (join part1_0 part1_1) (join part1_2 (join part1_3 part1_4))) (join (join part1_5 (join part1_6 part1_7)) (join part1_8 (join part1_9 part1_10))))
theorem original1 : checkProgression C 30030 1001 454213 85 86 = true :=
  @exactOldProgressionBySlices 14792 (powers factors) 30030 1001 454213 85 86 7 42
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream1 z (Nat.zero_le z) hz)
#print axioms original1

theorem originalWheel : WiderResidualBatch.wheeled rowData = true := by
  unfold WiderResidualBatch.wheeled WiderRankFastCutoff.checks
  rw [oldEligible,oldCofactor]
  apply List.all_eq_true.mpr
  intro q hq
  simp only [ranksExact,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact Bool.and_eq_true_iff.mpr ⟨original0,original1⟩
#print axioms originalWheel

theorem actualComparison : (Nat.fib 14791).totient ≠ (Nat.fib 14792).totient :=
  WiderResidualBatch.certifiedRow rowData (by decide) (by decide) (by decide)
    oldPrimes oldSmallGate originalWheel oldGap
#print axioms actualComparison
#print axioms pack
#print axioms join

end WiderHardWheel14791V26
