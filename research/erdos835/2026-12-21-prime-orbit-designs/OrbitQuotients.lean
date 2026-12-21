import Std

/-!
Finite, independent checks for the small invariant Johnson quotient cases.
None of these declarations proves existence of an optimal coloring of J(32,16).
-/
namespace JohnsonOrbitQuotients

def masks (n k : Nat) : List Nat :=
  (List.range (2^n)).filter fun x =>
    ((List.range n).countP fun j => x.testBit j) == k

def leBits (a b : Nat) : Bool := (a &&& b) == a
def hit (a : Nat) (b : List Nat) : Nat := b.countP (leBits a)

def anchoredSix : List Nat := (masks 6 3).filter fun x => x.testBit 0

def sixDesign (bits : Nat) : List Nat :=
  anchoredSix.zipIdx |>.map fun (b,i) => if bits.testBit i then b else 63-b

def sixPredicate (bits : Nat) : Bool :=
  (masks 6 2).all fun a => hit a (sixDesign bits) == 2

-- Exact independent enumeration of all 2^10 complement selectors.
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem q5_design_count :
    (List.range 1024).countP sixPredicate = 12 := by decide

def permutationsThree : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def latin (a b c : List Nat) : Bool :=
  ((List.range 3).all fun j =>
     let x := a[j]?.getD 3
     let y := b[j]?.getD 3
     let z := c[j]?.getD 3
     x != y && x != z && y != z)

set_option maxHeartbeats 0 in
theorem q7_design_count :
    ((permutationsThree.flatMap fun a => permutationsThree.flatMap fun b =>
        permutationsThree.map fun c => latin a b c).countP id) = 12 := by decide

def q3Selector : List Nat :=
  [79,271,527,87,151,535,167,295,551,583,647,775,107,171,299,587,395,651,115,307,563,
   339,403,659,355,419,803,835,157,285,541,205,589,397,117,181,309,213,405,661,229,
   613,805,901,121,185,569,345,601,409,617,425,809,457,713,841,905,241,369,625,721,
   481,961,94,158,286,110,174,558,206,334,590,342,662,790,230,358,806,710,186,314,
   570,346,602,666,234,426,682,458,242,370,690,466,722,850,914,930,962,124,316,572,
   348,412,796,236,428,812,844,244,692,820,468,484,740,868,932,964,632,696,824,920,
   744,968,880,976,992]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem q3_cover :
    q3Selector.length = 126 ∧
    ((masks 10 5).all fun b =>
      q3Selector.contains b != q3Selector.contains (1023-b)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem q3_sharp_star_profile :
    ((masks 10 4).countP fun b => hit b q3Selector == 0) = 15 ∧
    ((masks 10 4).countP fun b => hit b q3Selector == 3) = 180 ∧
    ((masks 10 4).countP fun b => hit b q3Selector == 6) = 15 := by decide

theorem at_least_one_mono_through_triple (r0 r3 r6 doubleCount : Nat)
    (hSize : r0+r3+r6=7) (hCount : 3*r3+6*r6=2*doubleCount) :
    0 < r0+r6 := by omega

theorem k36_exclusion_arithmetic :
    36=5*7+1 ∧ 6<7 ∧ 6=2*3 ∧ 2^2<6 ∧ 6<2^3 ∧
    (List.range 37).all (fun n => !(n > 1 && n < 37 && 37 % n == 0)) = true := by
  decide

#print axioms q5_design_count
#print axioms q7_design_count
#print axioms q3_cover
#print axioms q3_sharp_star_profile
#print axioms at_least_one_mono_through_triple
#print axioms k36_exclusion_arithmetic
end JohnsonOrbitQuotients
