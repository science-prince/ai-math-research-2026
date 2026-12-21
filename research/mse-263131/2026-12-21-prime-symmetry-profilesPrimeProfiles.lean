import Lean

namespace SteinerPrimeProfile
set_option linter.unusedVariables false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def C (n k : Nat) : Nat :=
  if k > n then 0 else
  (List.range k |>.foldl (fun x j => x * (n-j)) 1) /
    (List.range k |>.foldl (fun x j => x * (j+1)) 1)

theorem fixed_subdesign :
    ((List.range 39).map (fun x => x+6)).filter
      (fun f => f ≥ 9 && (List.range 6).all
        (fun i => C (f-i) (6-i) % C (9-i) (6-i) == 0)) = [9] := by decide

theorem large_orders :
    (([11,13,17,19,23,29,31,37,41,43] : List Nat).filter
      (fun p => (C 45 6 / C 9 6) % p == 0)).map (fun p => (p,45%p)) =
      [(11,1),(41,4),(43,2)] := by decide

theorem local_counts : C 40 1 / C 4 1 = 10 ∧
    (C 43 4 / C 7 4) % 7 = 5 ∧ C 5 2 % C 3 2 = 1 := by decide

#print axioms fixed_subdesign
#print axioms large_orders
#print axioms local_counts
theorem exclude_2_9 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 84) (h1 : 35*x1+10*x2 = 2268) (h2 : 10*x2+9*x3 = 5508) (h3 : x3+4*x4 = 816) (h4 : 6300+336*x0 ≤ 11172) : False := by omega
#print axioms exclude_2_9
theorem exclude_2_11 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 462) (h1 : 35*x1+10*x2 = 5610) (h2 : 10*x2+9*x3 = 7480) (h3 : x3+4*x4 = 680) (h4 : 23100+336*x0 ≤ 31680) : False := by omega
#print axioms exclude_2_11
theorem exclude_2_13 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 1716) (h1 : 35*x1+10*x2 = 11440) (h2 : 10*x2+9*x3 = 9360) (h3 : x3+4*x4 = 560) (h4 : 64350+336*x0 ≤ 75790) : False := by omega
#print axioms exclude_2_13
theorem exclude_2_15 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 5005) (h1 : 35*x1+10*x2 = 20475) (h2 : 10*x2+9*x3 = 11025) (h3 : x3+4*x4 = 455) (h4 : 150150+336*x0 ≤ 161980) : False := by omega
#print axioms exclude_2_15
theorem exclude_2_17 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 12376) (h1 : 35*x1+10*x2 = 33320) (h2 : 10*x2+9*x3 = 12376) (h3 : x3+4*x4 = 364) (h4 : 309400+336*x0 ≤ 318920) : False := by omega
#print axioms exclude_2_17
theorem exclude_2_19 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 27132) (h1 : 35*x1+10*x2 = 50388) (h2 : 10*x2+9*x3 = 13338) (h3 : x3+4*x4 = 286) (h4 : 581400+336*x0 ≤ 589152) : False := by omega
#print axioms exclude_2_19
theorem exclude_2_21 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 54264) (h1 : 35*x1+10*x2 = 71820) (h2 : 10*x2+9*x3 = 13860) (h3 : x3+4*x4 = 220) (h4 : 1017450+336*x0 ≤ 1033410) : False := by omega
#print axioms exclude_2_21
theorem exclude_2_23 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 100947) (h1 : 35*x1+10*x2 = 97405) (h2 : 10*x2+9*x3 = 13915) (h3 : x3+4*x4 = 165) (h4 : 1682450+336*x0 ≤ 1735580) : False := by omega
#print axioms exclude_2_23
theorem exclude_2_25 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 177100) (h1 : 35*x1+10*x2 = 126500) (h2 : 10*x2+9*x3 = 13500) (h3 : x3+4*x4 = 120) (h4 : 2656500+336*x0 ≤ 2808300) : False := by omega
#print axioms exclude_2_25
theorem exclude_2_27 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 296010) (h1 : 35*x1+10*x2 = 157950) (h2 : 10*x2+9*x3 = 12636) (h3 : x3+4*x4 = 84) (h4 : 4036500+336*x0 ≤ 4399200) : False := by omega
#print axioms exclude_2_27
theorem exclude_2_29 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 475020) (h1 : 35*x1+10*x2 = 190008) (h2 : 10*x2+9*x3 = 11368) (h3 : x3+4*x4 = 56) (h4 : 5937750+336*x0 ≤ 6697782) : False := by omega
#print axioms exclude_2_29
theorem exclude_2_31 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 736281) (h1 : 35*x1+10*x2 = 220255) (h2 : 10*x2+9*x3 = 9765) (h3 : x3+4*x4 = 35) (h4 : 8495550+336*x0 ≤ 9942940) : False := by omega
#print axioms exclude_2_31
theorem exclude_2_33 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 1107568) (h1 : 35*x1+10*x2 = 245520) (h2 : 10*x2+9*x3 = 7920) (h3 : x3+4*x4 = 20) (h4 : 11866800+336*x0 ≤ 14431120) : False := by omega
#print axioms exclude_2_33
theorem exclude_2_35 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 1623160) (h1 : 35*x1+10*x2 = 261800) (h2 : 10*x2+9*x3 = 5950) (h3 : x3+4*x4 = 10) (h4 : 16231600+336*x0 ≤ 20525120) : False := by omega
#print axioms exclude_2_35
theorem exclude_2_37 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 2324784) (h1 : 35*x1+10*x2 = 264180) (h2 : 10*x2+9*x3 = 3996) (h3 : x3+4*x4 = 4) (h4 : 21794850+336*x0 ≤ 28663530) : False := by omega
#print axioms exclude_2_37
theorem exclude_2_39 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 3262623) (h1 : 35*x1+10*x2 = 246753) (h2 : 10*x2+9*x3 = 2223) (h3 : x3+4*x4 = 1) (h4 : 28787850+336*x0 ≤ 39370812) : False := by omega
#print axioms exclude_2_39
theorem exclude_2_41 (x0 x1 x2 x3 x4 : Nat) (h0 : 84*x0+7*x1 = 4496388) (h1 : 35*x1+10*x2 = 202540) (h2 : 10*x2+9*x3 = 820) (h3 : x3+4*x4 = 0) (h4 : 37469900+336*x0 ≤ 53268020) : False := by omega
#print axioms exclude_2_41
theorem exclude_3_6 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 1) (h1 : 20*x1+2*x2 = 260) (h2 : x2+3*x3 = 78) : False := by omega
#print axioms exclude_3_6
theorem exclude_3_9 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 84) (h1 : 20*x1+2*x2 = 1008) (h2 : x2+3*x3 = 66) : False := by omega
#print axioms exclude_3_9
theorem exclude_3_12 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 924) (h1 : 20*x1+2*x2 = 2420) (h2 : x2+3*x3 = 55) : False := by omega
#print axioms exclude_3_12
theorem exclude_3_15 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 5005) (h1 : 20*x1+2*x2 = 4550) (h2 : x2+3*x3 = 45) : False := by omega
#print axioms exclude_3_15
theorem exclude_3_18 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 18564) (h1 : 20*x1+2*x2 = 7344) (h2 : x2+3*x3 = 36) : False := by omega
#print axioms exclude_3_18
theorem exclude_3_21 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 54264) (h1 : 20*x1+2*x2 = 10640) (h2 : x2+3*x3 = 28) : False := by omega
#print axioms exclude_3_21
theorem exclude_3_24 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 134596) (h1 : 20*x1+2*x2 = 14168) (h2 : x2+3*x3 = 21) : False := by omega
#print axioms exclude_3_24
theorem exclude_3_27 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 296010) (h1 : 20*x1+2*x2 = 17550) (h2 : x2+3*x3 = 15) : False := by omega
#print axioms exclude_3_27
theorem exclude_3_30 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 593775) (h1 : 20*x1+2*x2 = 20300) (h2 : x2+3*x3 = 10) : False := by omega
#print axioms exclude_3_30
theorem exclude_3_33 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 1107568) (h1 : 20*x1+2*x2 = 21824) (h2 : x2+3*x3 = 6) : False := by omega
#print axioms exclude_3_33
theorem exclude_3_36 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 1947792) (h1 : 20*x1+2*x2 = 21420) (h2 : x2+3*x3 = 3) : False := by omega
#print axioms exclude_3_36
theorem exclude_3_39 (x0 x1 x2 x3 : Nat) (h0 : 84*x0+x1 = 3262623) (h1 : 20*x1+2*x2 = 18278) (h2 : x2+3*x3 = 1) : False := by omega
#print axioms exclude_3_39
end SteinerPrimeProfile
