import Std

/-! Executable finite certificates for the independent arithmetic and small-cube
models. The paper checkpoint proves their bridge to rank runs and to faces. -/
namespace WiderFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def factorial : Nat → Nat
  | 0 => 1
  | m+1 => (m+1)*factorial m

def weight (n a b : Nat) : Nat :=
  factorial n / (factorial a * factorial (b-a) * factorial (n-b))

def s (n : Nat) : Nat :=
  let memo := (List.range (n+1)).foldl (fun m r =>
    m ++ [(List.range (r+1)).foldl (fun best a =>
      max best (m[a-1]?.getD 0 + weight n a r)) (m[r]?.getD 0)]) [0]
  memo.getLastD 0

theorem symmetric_prefix :
    (List.range 11).map (fun i => s (i+1)) =
      [1,2,6,13,32,92,218,576,1698,4300,11770] := by decide

def growthOkay (a b : Nat) : Bool :=
  decide (s b * (a+b) * (a+b+1) < 3^(b-1)*(a+1)*(a+2))

theorem growth_thresholds :
    [(8,3),(6,4),(6,5),(7,6),(7,7),(8,8),(9,9)].all
      (fun (a,b) => growthOkay a b) = true := by decide

def productOkay (a b : Nat) : Bool :=
  decide (s a * s b < s (a+b-1))

theorem direct_products :
    [(4,3),(5,3),(6,3),(7,3),(4,4),(5,4),(5,5),(6,6)].all
      (fun (a,b) => productOkay a b) = true := by decide

theorem cutoff_10 : 12 * s 10 < 3^10 := by decide
theorem exceptional_three : s 3 * s 3 = 36 ∧ s 5 = 32 := by decide
theorem doubling_short_bases :
    2*s 1 = s 2 ∧ 2*s 2 < s 3 ∧ 2*s 3 < s 4 := by decide

inductive Ternary
  | zero | one | free
  deriving DecidableEq
open Ternary

def allFaces : Nat → List (List Ternary)
  | 0 => [[]]
  | k+1 => (allFaces k).flatMap (fun p => [zero::p, one::p, free::p])

def hitsNum (v : Nat) : List Ternary → Bool
  | [] => true
  | t::p => (match t with
    | zero => !v.testBit 0
    | one => v.testBit 0
    | free => true) && hitsNum (v/2) p

def parentFaces : List Ternary → List (List Ternary)
  | [] => []
  | t::p =>
    let others := (parentFaces p).map (t::·)
    if t = free then others else (free::p)::others

def vertexMask (n : Nat) (p : List Ternary) : Nat :=
  (List.range (2^n)).foldl (fun z j => if hitsNum j p then z+2^j else z) 0

def model (n : Nat) : List (Nat × List Nat) :=
  (allFaces n).map (fun p => (vertexMask n p, (parentFaces p).map (vertexMask n)))

def contained (m truth : Nat) : Bool := (m &&& truth) == m

def countPrime (mdl : List (Nat × List Nat)) (truth : Nat) : Nat :=
  (mdl.filter (fun (m,parents) =>
    contained m truth && parents.all (fun v => !(contained v truth)))).length

def maxCount (n : Nat) : Nat :=
  let md := model n
  (List.range (2^(2^n))).foldl (fun k t => max k (countPrime md t)) 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem small_cubes : maxCount 1 = 1 ∧ maxCount 2 = 2 ∧ maxCount 3 = 6 := by decide

private def subModel (p : Ternary) : List (Nat × List Nat) :=
  ((allFaces 3).filter (fun q => q.head? = some p)).map
    (fun q => (vertexMask 3 q, (parentFaces q).map (vertexMask 3)))

def innerProfiles : List (Nat × Nat) :=
  let m := model 3
  ((List.range 254).map (fun i => (countPrime m (254-i), countPrime m (i+1)))).eraseDups

def outerProfiles : List (Nat × Nat × Nat) :=
  let f := subModel free
  let z := subModel zero
  let o := subModel one
  ((List.range 256).map (fun t => (countPrime f t, countPrime z t, countPrime o t))).eraseDups

def maxThreeBlock : Nat :=
  outerProfiles.foldl (fun old (numFree,numZero,numOne) =>
    innerProfiles.foldl (fun seen (pZero,pOne) =>
      max seen (numFree + numZero*pZero + numOne*pOne)) old) 0

theorem exceptional_sharp_model : maxThreeBlock = 18 := by decide
#print axioms exceptional_sharp_model

#print axioms symmetric_prefix
#print axioms growth_thresholds
#print axioms direct_products
#print axioms cutoff_10
#print axioms exceptional_three
#print axioms doubling_short_bases
#print axioms small_cubes

end WiderFinite
