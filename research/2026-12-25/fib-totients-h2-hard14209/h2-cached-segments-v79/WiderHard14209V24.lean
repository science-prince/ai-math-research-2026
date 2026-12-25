import WiderWheelEligible29204V13

namespace WiderHardData14209V24
open WiderResidualData WiderModularStripGenericV4 WiderModularData29204V7
open WiderWheelSlices29204V11 WiderWheelEligible29204V13

def factors : Exponents := [(5,1),(11,1),(13,1),(29,2),(59,1),(71,1),(97,1),(491,1),(911,1),(1217,1),(1471,1),(19489,1)]
def rowData : Row := ⟨14209,104905,true,[5, 11, 13, 29, 59, 71, 97, 491, 911, 1217, 1471, 19489],[233, 17489]⟩
abbrev C : Nat := WiderRankFastCutoff.fastFib 14210 / powers factors
def ranksExact : List Nat := [29, 35, 49]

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
theorem checkPart0 : part0.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart0

def part1 : List Nat := [1136346917477773178942732284246743713203, 2926941502295236828970050966794481268381]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart1 : part1.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart1

def part2 : List Nat := [732784939506751445188797868886441727269, 30324914675758041192281132037539557679]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart2 : part2.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart2

def part3 : List Nat := [424245566722244859638729967853263291607, 2755491100416560482299846665881929404923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart3 : part3.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart3

def part4 : List Nat := [24060581762701535131589025916732266917, 106768633290740064373724085541823957261]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart4 : part4.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart4

def part5 : List Nat := [403323543826671667708586382524878143061, 971230541]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart5 : part5.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart5

def part6 : List Nat := [131485786949128181022174865]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checkPart6 : part6.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true := by decide +kernel
#print axioms checkPart6

def blocks : List Nat := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem factorsExact : blocks.prod = WiderRankFastCutoff.q1001 * (keys factors).prod := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem dSmall : WiderFrontRankCore.resIter (powers factors) 15 14210 = 0 := by decide +kernel

theorem allGood : blocks.all (fun q => decide (smallBlock 14210 (powers factors) q)) = true :=
  (@joinAll (fun q => decide (smallBlock 14210 (powers factors) q)) part0 (part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6) checkPart0 (@joinAll (fun q => decide (smallBlock 14210 (powers factors) q)) part1 (part2 ++ part3 ++ part4 ++ part5 ++ part6) checkPart1 (@joinAll (fun q => decide (smallBlock 14210 (powers factors) q)) part2 (part3 ++ part4 ++ part5 ++ part6) checkPart2 (@joinAll (fun q => decide (smallBlock 14210 (powers factors) q)) part3 (part4 ++ part5 ++ part6) checkPart3 (@joinAll (fun q => decide (smallBlock 14210 (powers factors) q)) part4 (part5 ++ part6) checkPart4 (@joinAll (fun q => decide (smallBlock 14210 (powers factors) q)) part5 (part6) checkPart5 checkPart6))))))

theorem blocksGood (q : Nat) (hq : q ∈ blocks) : smallBlock 14210 (powers factors) q :=
  of_decide_eq_true ((List.all_eq_true.mp allGood) q hq)

theorem oldPair : WiderRankStripped.stripMany 64 rowData.lowerPrimes (WiderRankFastCutoff.fastFib rowData.lower) = C ∧
    C.Coprime WiderRankFastCutoff.q1001 :=
  @directWithoutUnsplitResidue 14210 64 WiderRankFastCutoff.q1001 factors blocks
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

theorem cFactor : powers factors * C = WiderRankFastCutoff.fastFib 14210 :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((resEq 14210 (powers factors) (by decide)).symm.trans dSmall))

theorem coprimeD : C.Coprime (powers factors) :=
  @quotientBlockSound 14210 (powers factors) (powers factors) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem eligibleLiteral : shortEligible 14210 (powers factors) 134 = ranksExact := by decide +kernel

theorem oldEligible : WiderRankFastCutoff.eligible rowData.lower 64 rowData.lowerPrimes = ranksExact :=
  Eq.trans (@exactEligibleBridge 14210 64 (powers factors) C 134 (keys factors)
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

end WiderHardData14209V24

namespace WiderHardWheel14209V24
open WiderResidualData WiderModularStripGenericV4 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel WiderHardData14209V24

def piece (a s h lo i : Nat) :=
  apWheelTree 30030 1001 104905 s a h (lo+2^h*i)

def test (a s h lo i : Nat) : Bool :=
  decide (smallBlock 14210 (powers factors) (piece a s h lo i))

def Claim (a s h lo l u : Nat) : Prop :=
  ∀ i, l ≤ i → i < u → smallBlock 14210 (powers factors) (piece a s h lo i)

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
theorem checked0_0 : (List.range 4).all (fun z => test 1 58 7 18 (0+z)) = true := by
  decide +kernel
#print axioms checked0_0

theorem part0_0 : Claim 1 58 7 18 0 4 := @pack 1 58 7 18 0 4 checked0_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_1 : (List.range 4).all (fun z => test 1 58 7 18 (4+z)) = true := by
  decide +kernel
#print axioms checked0_1

theorem part0_1 : Claim 1 58 7 18 4 8 := @pack 1 58 7 18 4 4 checked0_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_2 : (List.range 4).all (fun z => test 1 58 7 18 (8+z)) = true := by
  decide +kernel
#print axioms checked0_2

theorem part0_2 : Claim 1 58 7 18 8 12 := @pack 1 58 7 18 8 4 checked0_2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked0_3 : (List.range 2).all (fun z => test 1 58 7 18 (12+z)) = true := by
  decide +kernel
#print axioms checked0_3

theorem part0_3 : Claim 1 58 7 18 12 14 := @pack 1 58 7 18 12 2 checked0_3

theorem stream0 : Claim 1 58 7 18 0 14 := (join (join part0_0 part0_1) (join part0_2 part0_3))
theorem original0 : checkProgression C 30030 1001 104905 1 58 = true :=
  @exactOldProgressionBySlices 14210 (powers factors) 30030 1001 104905 1 58 7 14
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream0 z (Nat.zero_le z) hz)
#print axioms original0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_0 : (List.range 4).all (fun z => test 57 58 7 17 (0+z)) = true := by
  decide +kernel
#print axioms checked1_0

theorem part1_0 : Claim 57 58 7 17 0 4 := @pack 57 58 7 17 0 4 checked1_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_1 : (List.range 4).all (fun z => test 57 58 7 17 (4+z)) = true := by
  decide +kernel
#print axioms checked1_1

theorem part1_1 : Claim 57 58 7 17 4 8 := @pack 57 58 7 17 4 4 checked1_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_2 : (List.range 4).all (fun z => test 57 58 7 17 (8+z)) = true := by
  decide +kernel
#print axioms checked1_2

theorem part1_2 : Claim 57 58 7 17 8 12 := @pack 57 58 7 17 8 4 checked1_2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_3 : (List.range 2).all (fun z => test 57 58 7 17 (12+z)) = true := by
  decide +kernel
#print axioms checked1_3

theorem part1_3 : Claim 57 58 7 17 12 14 := @pack 57 58 7 17 12 2 checked1_3

theorem stream1 : Claim 57 58 7 17 0 14 := (join (join part1_0 part1_1) (join part1_2 part1_3))
theorem original1 : checkProgression C 30030 1001 104905 57 58 = true :=
  @exactOldProgressionBySlices 14210 (powers factors) 30030 1001 104905 57 58 7 14
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream1 z (Nat.zero_le z) hz)
#print axioms original1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked2_0 : (List.range 4).all (fun z => test 1 70 7 15 (0+z)) = true := by
  decide +kernel
#print axioms checked2_0

theorem part2_0 : Claim 1 70 7 15 0 4 := @pack 1 70 7 15 0 4 checked2_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked2_1 : (List.range 4).all (fun z => test 1 70 7 15 (4+z)) = true := by
  decide +kernel
#print axioms checked2_1

theorem part2_1 : Claim 1 70 7 15 4 8 := @pack 1 70 7 15 4 4 checked2_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked2_2 : (List.range 4).all (fun z => test 1 70 7 15 (8+z)) = true := by
  decide +kernel
#print axioms checked2_2

theorem part2_2 : Claim 1 70 7 15 8 12 := @pack 1 70 7 15 8 4 checked2_2

theorem stream2 : Claim 1 70 7 15 0 12 := (join part2_0 (join part2_1 part2_2))
theorem original2 : checkProgression C 30030 1001 104905 1 70 = true :=
  @exactOldProgressionBySlices 14210 (powers factors) 30030 1001 104905 1 70 7 12
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream2 z (Nat.zero_le z) hz)
#print axioms original2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked3_0 : (List.range 4).all (fun z => test 69 70 7 14 (0+z)) = true := by
  decide +kernel
#print axioms checked3_0

theorem part3_0 : Claim 69 70 7 14 0 4 := @pack 69 70 7 14 0 4 checked3_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked3_1 : (List.range 4).all (fun z => test 69 70 7 14 (4+z)) = true := by
  decide +kernel
#print axioms checked3_1

theorem part3_1 : Claim 69 70 7 14 4 8 := @pack 69 70 7 14 4 4 checked3_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked3_2 : (List.range 4).all (fun z => test 69 70 7 14 (8+z)) = true := by
  decide +kernel
#print axioms checked3_2

theorem part3_2 : Claim 69 70 7 14 8 12 := @pack 69 70 7 14 8 4 checked3_2

theorem stream3 : Claim 69 70 7 14 0 12 := (join part3_0 (join part3_1 part3_2))
theorem original3 : checkProgression C 30030 1001 104905 69 70 = true :=
  @exactOldProgressionBySlices 14210 (powers factors) 30030 1001 104905 69 70 7 12
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream3 z (Nat.zero_le z) hz)
#print axioms original3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_0 : (List.range 4).all (fun z => test 1 98 7 11 (0+z)) = true := by
  decide +kernel
#print axioms checked4_0

theorem part4_0 : Claim 1 98 7 11 0 4 := @pack 1 98 7 11 0 4 checked4_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_1 : (List.range 4).all (fun z => test 1 98 7 11 (4+z)) = true := by
  decide +kernel
#print axioms checked4_1

theorem part4_1 : Claim 1 98 7 11 4 8 := @pack 1 98 7 11 4 4 checked4_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_2 : (List.range 1).all (fun z => test 1 98 7 11 (8+z)) = true := by
  decide +kernel
#print axioms checked4_2

theorem part4_2 : Claim 1 98 7 11 8 9 := @pack 1 98 7 11 8 1 checked4_2

theorem stream4 : Claim 1 98 7 11 0 9 := (join part4_0 (join part4_1 part4_2))
theorem original4 : checkProgression C 30030 1001 104905 1 98 = true :=
  @exactOldProgressionBySlices 14210 (powers factors) 30030 1001 104905 1 98 7 9
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream4 z (Nat.zero_le z) hz)
#print axioms original4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_0 : (List.range 4).all (fun z => test 97 98 7 10 (0+z)) = true := by
  decide +kernel
#print axioms checked5_0

theorem part5_0 : Claim 97 98 7 10 0 4 := @pack 97 98 7 10 0 4 checked5_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_1 : (List.range 4).all (fun z => test 97 98 7 10 (4+z)) = true := by
  decide +kernel
#print axioms checked5_1

theorem part5_1 : Claim 97 98 7 10 4 8 := @pack 97 98 7 10 4 4 checked5_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_2 : (List.range 1).all (fun z => test 97 98 7 10 (8+z)) = true := by
  decide +kernel
#print axioms checked5_2

theorem part5_2 : Claim 97 98 7 10 8 9 := @pack 97 98 7 10 8 1 checked5_2

theorem stream5 : Claim 97 98 7 10 0 9 := (join part5_0 (join part5_1 part5_2))
theorem original5 : checkProgression C 30030 1001 104905 97 98 = true :=
  @exactOldProgressionBySlices 14210 (powers factors) 30030 1001 104905 97 98 7 9
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream5 z (Nat.zero_le z) hz)
#print axioms original5

theorem originalWheel : WiderResidualBatch.wheeled rowData = true := by
  unfold WiderResidualBatch.wheeled WiderRankFastCutoff.checks
  rw [oldEligible,oldCofactor]
  apply List.all_eq_true.mpr
  intro q hq
  simp only [ranksExact,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact Bool.and_eq_true_iff.mpr ⟨original0,original1⟩
  · exact Bool.and_eq_true_iff.mpr ⟨original2,original3⟩
  · exact Bool.and_eq_true_iff.mpr ⟨original4,original5⟩
#print axioms originalWheel

theorem actualComparison : (Nat.fib 14209).totient ≠ (Nat.fib 14210).totient :=
  WiderResidualBatch.certifiedRow rowData (by decide) (by decide) (by decide)
    oldPrimes oldSmallGate originalWheel oldGap
#print axioms actualComparison
#print axioms pack
#print axioms join

end WiderHardWheel14209V24
