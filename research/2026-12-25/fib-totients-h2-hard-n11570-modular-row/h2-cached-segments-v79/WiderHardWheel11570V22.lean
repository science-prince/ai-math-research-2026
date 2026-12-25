import WiderHardData11570V21

namespace WiderHardWheel11570V22
open WiderResidualData WiderModularStripGenericV4 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel WiderHardData11570V21

def piece (a s h lo i : Nat) :=
  apWheelTree 30030 1001 751805 s a h (lo+2^h*i)

def test (a s h lo i : Nat) : Bool :=
  decide (smallBlock 11571 (powers factors) (piece a s h lo i))

def Claim (a s h lo l u : Nat) : Prop :=
  ∀ i, l ≤ i → i < u → smallBlock 11571 (powers factors) (piece a s h lo i)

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
theorem checked0_0 : (List.range 3).all (fun z => test 1 2204 7 1 (0+z)) = true := by
  decide +kernel
#print axioms checked0_0

theorem part0_0 : Claim 1 2204 7 1 0 3 := @pack 1 2204 7 1 0 3 checked0_0

theorem stream0 : Claim 1 2204 7 1 0 3 := part0_0
theorem original0 : checkProgression C 30030 1001 751805 1 2204 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 1 2204 7 3
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream0 z (Nat.zero_le z) hz)
#print axioms original0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked1_0 : (List.range 3).all (fun z => test 1101 2204 7 0 (0+z)) = true := by
  decide +kernel
#print axioms checked1_0

theorem part1_0 : Claim 1101 2204 7 0 0 3 := @pack 1101 2204 7 0 0 3 checked1_0

theorem stream1 : Claim 1101 2204 7 0 0 3 := part1_0
theorem original1 : checkProgression C 30030 1001 751805 1101 2204 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 1101 2204 7 3
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream1 z (Nat.zero_le z) hz)
#print axioms original1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked2_0 : (List.range 4).all (fun z => test 1 812 7 2 (0+z)) = true := by
  decide +kernel
#print axioms checked2_0

theorem part2_0 : Claim 1 812 7 2 0 4 := @pack 1 812 7 2 0 4 checked2_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked2_1 : (List.range 4).all (fun z => test 1 812 7 2 (4+z)) = true := by
  decide +kernel
#print axioms checked2_1

theorem part2_1 : Claim 1 812 7 2 4 8 := @pack 1 812 7 2 4 4 checked2_1

theorem stream2 : Claim 1 812 7 2 0 8 := (join part2_0 part2_1)
theorem original2 : checkProgression C 30030 1001 751805 1 812 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 1 812 7 8
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream2 z (Nat.zero_le z) hz)
#print axioms original2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked3_0 : (List.range 4).all (fun z => test 405 812 7 1 (0+z)) = true := by
  decide +kernel
#print axioms checked3_0

theorem part3_0 : Claim 405 812 7 1 0 4 := @pack 405 812 7 1 0 4 checked3_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked3_1 : (List.range 4).all (fun z => test 405 812 7 1 (4+z)) = true := by
  decide +kernel
#print axioms checked3_1

theorem part3_1 : Claim 405 812 7 1 4 8 := @pack 405 812 7 1 4 4 checked3_1

theorem stream3 : Claim 405 812 7 1 0 8 := (join part3_0 part3_1)
theorem original3 : checkProgression C 30030 1001 751805 405 812 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 405 812 7 8
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream3 z (Nat.zero_le z) hz)
#print axioms original3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_0 : (List.range 4).all (fun z => test 1 348 7 3 (0+z)) = true := by
  decide +kernel
#print axioms checked4_0

theorem part4_0 : Claim 1 348 7 3 0 4 := @pack 1 348 7 3 0 4 checked4_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_1 : (List.range 4).all (fun z => test 1 348 7 3 (4+z)) = true := by
  decide +kernel
#print axioms checked4_1

theorem part4_1 : Claim 1 348 7 3 4 8 := @pack 1 348 7 3 4 4 checked4_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_2 : (List.range 4).all (fun z => test 1 348 7 3 (8+z)) = true := by
  decide +kernel
#print axioms checked4_2

theorem part4_2 : Claim 1 348 7 3 8 12 := @pack 1 348 7 3 8 4 checked4_2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_3 : (List.range 4).all (fun z => test 1 348 7 3 (12+z)) = true := by
  decide +kernel
#print axioms checked4_3

theorem part4_3 : Claim 1 348 7 3 12 16 := @pack 1 348 7 3 12 4 checked4_3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked4_4 : (List.range 1).all (fun z => test 1 348 7 3 (16+z)) = true := by
  decide +kernel
#print axioms checked4_4

theorem part4_4 : Claim 1 348 7 3 16 17 := @pack 1 348 7 3 16 1 checked4_4

theorem stream4 : Claim 1 348 7 3 0 17 := (join (join part4_0 part4_1) (join part4_2 (join part4_3 part4_4)))
theorem original4 : checkProgression C 30030 1001 751805 1 348 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 1 348 7 17
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream4 z (Nat.zero_le z) hz)
#print axioms original4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_0 : (List.range 4).all (fun z => test 173 348 7 3 (0+z)) = true := by
  decide +kernel
#print axioms checked5_0

theorem part5_0 : Claim 173 348 7 3 0 4 := @pack 173 348 7 3 0 4 checked5_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_1 : (List.range 4).all (fun z => test 173 348 7 3 (4+z)) = true := by
  decide +kernel
#print axioms checked5_1

theorem part5_1 : Claim 173 348 7 3 4 8 := @pack 173 348 7 3 4 4 checked5_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_2 : (List.range 4).all (fun z => test 173 348 7 3 (8+z)) = true := by
  decide +kernel
#print axioms checked5_2

theorem part5_2 : Claim 173 348 7 3 8 12 := @pack 173 348 7 3 8 4 checked5_2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_3 : (List.range 4).all (fun z => test 173 348 7 3 (12+z)) = true := by
  decide +kernel
#print axioms checked5_3

theorem part5_3 : Claim 173 348 7 3 12 16 := @pack 173 348 7 3 12 4 checked5_3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked5_4 : (List.range 1).all (fun z => test 173 348 7 3 (16+z)) = true := by
  decide +kernel
#print axioms checked5_4

theorem part5_4 : Claim 173 348 7 3 16 17 := @pack 173 348 7 3 16 1 checked5_4

theorem stream5 : Claim 173 348 7 3 0 17 := (join (join part5_0 part5_1) (join part5_2 (join part5_3 part5_4)))
theorem original5 : checkProgression C 30030 1001 751805 173 348 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 173 348 7 17
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream5 z (Nat.zero_le z) hz)
#print axioms original5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked6_0 : (List.range 4).all (fun z => test 1 532 7 2 (0+z)) = true := by
  decide +kernel
#print axioms checked6_0

theorem part6_0 : Claim 1 532 7 2 0 4 := @pack 1 532 7 2 0 4 checked6_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked6_1 : (List.range 4).all (fun z => test 1 532 7 2 (4+z)) = true := by
  decide +kernel
#print axioms checked6_1

theorem part6_1 : Claim 1 532 7 2 4 8 := @pack 1 532 7 2 4 4 checked6_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked6_2 : (List.range 4).all (fun z => test 1 532 7 2 (8+z)) = true := by
  decide +kernel
#print axioms checked6_2

theorem part6_2 : Claim 1 532 7 2 8 12 := @pack 1 532 7 2 8 4 checked6_2

theorem stream6 : Claim 1 532 7 2 0 12 := (join part6_0 (join part6_1 part6_2))
theorem original6 : checkProgression C 30030 1001 751805 1 532 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 1 532 7 12
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream6 z (Nat.zero_le z) hz)
#print axioms original6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked7_0 : (List.range 4).all (fun z => test 265 532 7 2 (0+z)) = true := by
  decide +kernel
#print axioms checked7_0

theorem part7_0 : Claim 265 532 7 2 0 4 := @pack 265 532 7 2 0 4 checked7_0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked7_1 : (List.range 4).all (fun z => test 265 532 7 2 (4+z)) = true := by
  decide +kernel
#print axioms checked7_1

theorem part7_1 : Claim 265 532 7 2 4 8 := @pack 265 532 7 2 4 4 checked7_1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked7_2 : (List.range 4).all (fun z => test 265 532 7 2 (8+z)) = true := by
  decide +kernel
#print axioms checked7_2

theorem part7_2 : Claim 265 532 7 2 8 12 := @pack 265 532 7 2 8 4 checked7_2

theorem stream7 : Claim 265 532 7 2 0 12 := (join part7_0 (join part7_1 part7_2))
theorem original7 : checkProgression C 30030 1001 751805 265 532 = true :=
  @exactOldProgressionBySlices 11571 (powers factors) 30030 1001 751805 265 532 7 12
    (by decide) (by decide) (by decide) (by decide)
    (fun z hz => stream7 z (Nat.zero_le z) hz)
#print axioms original7

theorem originalWheel : WiderResidualBatch.wheeled r11570 = true := by
  unfold WiderResidualBatch.wheeled WiderRankFastCutoff.checks
  rw [oldEligible,oldCofactor]
  apply List.all_eq_true.mpr
  intro q hq
  simp only [ranks11570,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Bool.and_eq_true_iff.mpr ⟨original0,original1⟩
  · exact Bool.and_eq_true_iff.mpr ⟨original2,original3⟩
  · exact Bool.and_eq_true_iff.mpr ⟨original4,original5⟩
  · exact Bool.and_eq_true_iff.mpr ⟨original6,original7⟩
#print axioms originalWheel

theorem actualComparison : (Nat.fib 11570).totient ≠ (Nat.fib 11571).totient :=
  WiderResidualBatch.certifiedRow r11570 (by decide) (by decide) (by decide)
    oldPrimes oldSmallGate originalWheel oldGap
#print axioms actualComparison
#print axioms pack
#print axioms join

end WiderHardWheel11570V22
