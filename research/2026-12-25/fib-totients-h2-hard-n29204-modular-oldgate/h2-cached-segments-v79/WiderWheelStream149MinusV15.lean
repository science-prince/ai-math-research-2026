import WiderWheelEligible29204V13

namespace WiderWheelStream149MinusV15
open WiderModularStripGenericV4 WiderModularData29204V7 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel

def block149Minus (i : Nat) : Nat := apWheelTree 30030 1001 1793133 298 297 7 (3+128*i)

def check149Minus (i : Nat) : Bool :=
  decide (smallBlock 29204 (powers ex) (block149Minus i))

def Claim (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → smallBlock 29204 (powers ex) (block149Minus i)

theorem pack {lo width : Nat}
    (H : (List.range width).all (fun i => check149Minus (lo+i)) = true) :
    Claim lo (lo+width) := by
  intro i hl hu
  have hi : i-lo < width := by omega
  have T := (List.all_eq_true.mp H) (i-lo) (List.mem_range.mpr hi)
  change check149Minus (lo+(i-lo)) = true at T
  have e : lo+(i-lo)=i := Nat.add_sub_of_le hl
  rw [e] at T
  exact of_decide_eq_true T

theorem join {a b c : Nat} (L : Claim a b) (R : Claim b c) : Claim a c := by
  intro i hl hh
  by_cases h : i < b
  · exact L i hl h
  · exact R i (Nat.le_of_not_gt h) hh

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase0 : (List.range 4).all (fun j => check149Minus (0+j)) = true := by
  decide +kernel
#print axioms phase0

theorem piece0 : Claim 0 4 := @pack 0 4 phase0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase1 : (List.range 4).all (fun j => check149Minus (4+j)) = true := by
  decide +kernel
#print axioms phase1

theorem piece1 : Claim 4 8 := @pack 4 4 phase1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase2 : (List.range 4).all (fun j => check149Minus (8+j)) = true := by
  decide +kernel
#print axioms phase2

theorem piece2 : Claim 8 12 := @pack 8 4 phase2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase3 : (List.range 4).all (fun j => check149Minus (12+j)) = true := by
  decide +kernel
#print axioms phase3

theorem piece3 : Claim 12 16 := @pack 12 4 phase3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase4 : (List.range 4).all (fun j => check149Minus (16+j)) = true := by
  decide +kernel
#print axioms phase4

theorem piece4 : Claim 16 20 := @pack 16 4 phase4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase5 : (List.range 4).all (fun j => check149Minus (20+j)) = true := by
  decide +kernel
#print axioms phase5

theorem piece5 : Claim 20 24 := @pack 20 4 phase5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase6 : (List.range 4).all (fun j => check149Minus (24+j)) = true := by
  decide +kernel
#print axioms phase6

theorem piece6 : Claim 24 28 := @pack 24 4 phase6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase7 : (List.range 4).all (fun j => check149Minus (28+j)) = true := by
  decide +kernel
#print axioms phase7

theorem piece7 : Claim 28 32 := @pack 28 4 phase7

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase8 : (List.range 4).all (fun j => check149Minus (32+j)) = true := by
  decide +kernel
#print axioms phase8

theorem piece8 : Claim 32 36 := @pack 32 4 phase8

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase9 : (List.range 4).all (fun j => check149Minus (36+j)) = true := by
  decide +kernel
#print axioms phase9

theorem piece9 : Claim 36 40 := @pack 36 4 phase9

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase10 : (List.range 4).all (fun j => check149Minus (40+j)) = true := by
  decide +kernel
#print axioms phase10

theorem piece10 : Claim 40 44 := @pack 40 4 phase10

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase11 : (List.range 3).all (fun j => check149Minus (44+j)) = true := by
  decide +kernel
#print axioms phase11

theorem piece11 : Claim 44 47 := @pack 44 3 phase11

theorem all47 : Claim 0 47 := (join (join (join (join piece0 piece1) piece2) (join (join piece3 piece4) piece5)) (join (join (join piece6 piece7) piece8) (join (join piece9 piece10) piece11)))
#print axioms all47

theorem original149Minus :
    checkProgression c29204 30030 1001 1793133 297 298 = true :=
  @exactOldProgressionBySlices 29204 (powers ex) 30030 1001 1793133 297 298 7 47
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi => all47 i (Nat.zero_le i) hi)
#print axioms original149Minus
end WiderWheelStream149MinusV15
