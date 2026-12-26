import WiderWheelEligible29204V13

namespace WiderWheelStream49MinusV17
open WiderModularStripGenericV4 WiderModularData29204V7 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel

def block49Minus (i : Nat) : Nat := apWheelTree 30030 1001 1793133 98 97 7 (10+128*i)

def check49Minus (i : Nat) : Bool :=
  decide (smallBlock 29204 (powers ex) (block49Minus i))

def Claim (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → smallBlock 29204 (powers ex) (block49Minus i)

theorem pack {lo width : Nat}
    (H : (List.range width).all (fun i => check49Minus (lo+i)) = true) :
    Claim lo (lo+width) := by
  intro i hl hu
  have hi : i-lo < width := by omega
  have T := (List.all_eq_true.mp H) (i-lo) (List.mem_range.mpr hi)
  change check49Minus (lo+(i-lo)) = true at T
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
theorem phase0 : (List.range 4).all (fun j => check49Minus (0+j)) = true := by
  decide +kernel
#print axioms phase0

theorem piece0 : Claim 0 4 := @pack 0 4 phase0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase1 : (List.range 4).all (fun j => check49Minus (4+j)) = true := by
  decide +kernel
#print axioms phase1

theorem piece1 : Claim 4 8 := @pack 4 4 phase1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase2 : (List.range 4).all (fun j => check49Minus (8+j)) = true := by
  decide +kernel
#print axioms phase2

theorem piece2 : Claim 8 12 := @pack 8 4 phase2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase3 : (List.range 4).all (fun j => check49Minus (12+j)) = true := by
  decide +kernel
#print axioms phase3

theorem piece3 : Claim 12 16 := @pack 12 4 phase3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase4 : (List.range 4).all (fun j => check49Minus (16+j)) = true := by
  decide +kernel
#print axioms phase4

theorem piece4 : Claim 16 20 := @pack 16 4 phase4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase5 : (List.range 4).all (fun j => check49Minus (20+j)) = true := by
  decide +kernel
#print axioms phase5

theorem piece5 : Claim 20 24 := @pack 20 4 phase5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase6 : (List.range 4).all (fun j => check49Minus (24+j)) = true := by
  decide +kernel
#print axioms phase6

theorem piece6 : Claim 24 28 := @pack 24 4 phase6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase7 : (List.range 4).all (fun j => check49Minus (28+j)) = true := by
  decide +kernel
#print axioms phase7

theorem piece7 : Claim 28 32 := @pack 28 4 phase7

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase8 : (List.range 4).all (fun j => check49Minus (32+j)) = true := by
  decide +kernel
#print axioms phase8

theorem piece8 : Claim 32 36 := @pack 32 4 phase8

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase9 : (List.range 4).all (fun j => check49Minus (36+j)) = true := by
  decide +kernel
#print axioms phase9

theorem piece9 : Claim 36 40 := @pack 36 4 phase9

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase10 : (List.range 4).all (fun j => check49Minus (40+j)) = true := by
  decide +kernel
#print axioms phase10

theorem piece10 : Claim 40 44 := @pack 40 4 phase10

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase11 : (List.range 4).all (fun j => check49Minus (44+j)) = true := by
  decide +kernel
#print axioms phase11

theorem piece11 : Claim 44 48 := @pack 44 4 phase11

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase12 : (List.range 4).all (fun j => check49Minus (48+j)) = true := by
  decide +kernel
#print axioms phase12

theorem piece12 : Claim 48 52 := @pack 48 4 phase12

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase13 : (List.range 4).all (fun j => check49Minus (52+j)) = true := by
  decide +kernel
#print axioms phase13

theorem piece13 : Claim 52 56 := @pack 52 4 phase13

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase14 : (List.range 4).all (fun j => check49Minus (56+j)) = true := by
  decide +kernel
#print axioms phase14

theorem piece14 : Claim 56 60 := @pack 56 4 phase14

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase15 : (List.range 4).all (fun j => check49Minus (60+j)) = true := by
  decide +kernel
#print axioms phase15

theorem piece15 : Claim 60 64 := @pack 60 4 phase15

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase16 : (List.range 4).all (fun j => check49Minus (64+j)) = true := by
  decide +kernel
#print axioms phase16

theorem piece16 : Claim 64 68 := @pack 64 4 phase16

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase17 : (List.range 4).all (fun j => check49Minus (68+j)) = true := by
  decide +kernel
#print axioms phase17

theorem piece17 : Claim 68 72 := @pack 68 4 phase17

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase18 : (List.range 4).all (fun j => check49Minus (72+j)) = true := by
  decide +kernel
#print axioms phase18

theorem piece18 : Claim 72 76 := @pack 72 4 phase18

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase19 : (List.range 4).all (fun j => check49Minus (76+j)) = true := by
  decide +kernel
#print axioms phase19

theorem piece19 : Claim 76 80 := @pack 76 4 phase19

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase20 : (List.range 4).all (fun j => check49Minus (80+j)) = true := by
  decide +kernel
#print axioms phase20

theorem piece20 : Claim 80 84 := @pack 80 4 phase20

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase21 : (List.range 4).all (fun j => check49Minus (84+j)) = true := by
  decide +kernel
#print axioms phase21

theorem piece21 : Claim 84 88 := @pack 84 4 phase21

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase22 : (List.range 4).all (fun j => check49Minus (88+j)) = true := by
  decide +kernel
#print axioms phase22

theorem piece22 : Claim 88 92 := @pack 88 4 phase22

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase23 : (List.range 4).all (fun j => check49Minus (92+j)) = true := by
  decide +kernel
#print axioms phase23

theorem piece23 : Claim 92 96 := @pack 92 4 phase23

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase24 : (List.range 4).all (fun j => check49Minus (96+j)) = true := by
  decide +kernel
#print axioms phase24

theorem piece24 : Claim 96 100 := @pack 96 4 phase24

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase25 : (List.range 4).all (fun j => check49Minus (100+j)) = true := by
  decide +kernel
#print axioms phase25

theorem piece25 : Claim 100 104 := @pack 100 4 phase25

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase26 : (List.range 4).all (fun j => check49Minus (104+j)) = true := by
  decide +kernel
#print axioms phase26

theorem piece26 : Claim 104 108 := @pack 104 4 phase26

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase27 : (List.range 4).all (fun j => check49Minus (108+j)) = true := by
  decide +kernel
#print axioms phase27

theorem piece27 : Claim 108 112 := @pack 108 4 phase27

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase28 : (List.range 4).all (fun j => check49Minus (112+j)) = true := by
  decide +kernel
#print axioms phase28

theorem piece28 : Claim 112 116 := @pack 112 4 phase28

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase29 : (List.range 4).all (fun j => check49Minus (116+j)) = true := by
  decide +kernel
#print axioms phase29

theorem piece29 : Claim 116 120 := @pack 116 4 phase29

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase30 : (List.range 4).all (fun j => check49Minus (120+j)) = true := by
  decide +kernel
#print axioms phase30

theorem piece30 : Claim 120 124 := @pack 120 4 phase30

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase31 : (List.range 4).all (fun j => check49Minus (124+j)) = true := by
  decide +kernel
#print axioms phase31

theorem piece31 : Claim 124 128 := @pack 124 4 phase31

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase32 : (List.range 4).all (fun j => check49Minus (128+j)) = true := by
  decide +kernel
#print axioms phase32

theorem piece32 : Claim 128 132 := @pack 128 4 phase32

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase33 : (List.range 4).all (fun j => check49Minus (132+j)) = true := by
  decide +kernel
#print axioms phase33

theorem piece33 : Claim 132 136 := @pack 132 4 phase33

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase34 : (List.range 4).all (fun j => check49Minus (136+j)) = true := by
  decide +kernel
#print axioms phase34

theorem piece34 : Claim 136 140 := @pack 136 4 phase34

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem phase35 : (List.range 3).all (fun j => check49Minus (140+j)) = true := by
  decide +kernel
#print axioms phase35

theorem piece35 : Claim 140 143 := @pack 140 3 phase35

theorem all143 : Claim 0 143 := (join (join (join (join (join (join piece0 piece1) piece2) (join piece3 piece4)) (join (join piece5 piece6) (join piece7 piece8))) (join (join (join (join piece9 piece10) piece11) (join piece12 piece13)) (join (join piece14 piece15) (join piece16 piece17)))) (join (join (join (join (join piece18 piece19) piece20) (join piece21 piece22)) (join (join piece23 piece24) (join piece25 piece26))) (join (join (join (join piece27 piece28) piece29) (join piece30 piece31)) (join (join piece32 piece33) (join piece34 piece35)))))
#print axioms all143

theorem original49Minus :
    checkProgression c29204 30030 1001 1793133 97 98 = true :=
  @exactOldProgressionBySlices 29204 (powers ex) 30030 1001 1793133 97 98 7 143
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi => all143 i (Nat.zero_le i) hi)
#print axioms original49Minus
end WiderWheelStream49MinusV17
