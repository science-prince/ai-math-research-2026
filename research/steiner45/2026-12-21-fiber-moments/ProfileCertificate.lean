import Std
namespace Steiner45Profile

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
def binom (n k : Nat) : Nat := if k ≤ n then fact n / (fact k * fact (n-k)) else 0
def count : List Nat → List Nat → Nat
  | [], h => if h.isEmpty then 1 else 0
  | p::ps, h => count ps h +
      (h.eraseDups.map fun t => binom p t * count ps (h.erase t)).sum

def types : List (List Nat) :=
  [[2,1,1],[5],[2,2,1],[4,2],[4,1,1],[3,3],[3,2,1],[3,1,1,1],[2,2,2]]
def weights : List Int := [-40,42720,320,7476,-1464,-7830,15,90,-2520]
def profiles : List (List Nat) :=
  [[5,1,1,1,1],[4,3,2],[4,3,1,1],[4,2,2,1],[4,2,1,1,1],[4,1,1,1,1,1],
   [3,3,3],[3,3,2,1],[3,3,1,1,1],[3,2,2,2],[3,2,2,1,1],[3,2,1,1,1,1],
   [3,1,1,1,1,1,1],[2,2,2,2,1],[2,2,2,1,1,1],[2,2,1,1,1,1,1],
   [2,1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,1]]
def primary (p : List Nat) : Int := if p=[3,2,1,1,1,1] then 1 else 0
def score (p : List Nat) : Int :=
  ((List.zip types weights).map fun (h,w) => w * (Int.ofNat (count p h))).sum
def costs : List Int := [0,87,20,0,0,32,162,38,0,27,0,0,0,8,0,0,2,0]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem scaled_dual_identity :
  profiles.map (fun p => 2940*primary p - score p) =
    costs.map (fun c => 420*c) := by decide

def lamb (t : Nat) : Nat := binom (45-t) (6-t) / binom (9-t) (6-t)
def moment (h : List Nat) (shorts : Nat) := 
  (lamb h.sum * count (List.replicate 9 5) h - 5*count (List.replicate 9 1) h -
    shorts*count [2,2,2,1,1,1] h) / 45
def cyclic := [114762,2,27990,80,700,80,5600,14000,1866]
def elementary := [114648,2,27960,80,700,80,5600,14000,1864]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem moment_tables : types.map (moment · 30) = cyclic ∧
    types.map (moment · 120) = elementary := by decide

def dot (a : List Nat) : Int :=
  ((List.zip a weights).map fun (x,w) => w*(Int.ofNat x)).sum
theorem same_constant : dot cyclic = 420*96 ∧ dot elementary = 420*96 := by decide
theorem derived_count : lamb 4 = 82 ∧ lamb 5 = 10 ∧ 
    72*binom 5 2=binom 40 2-10*binom 4 2 ∧
    72*binom 5 3=720 ∧ binom 40 3=5*1976 := by decide
theorem rounded_bound (n r : Nat) (h : 7*n = 96+r) : n ≥ 14 := by omega
end Steiner45Profile
#print axioms Steiner45Profile.scaled_dual_identity
#print axioms Steiner45Profile.moment_tables
#print axioms Steiner45Profile.same_constant
#print axioms Steiner45Profile.derived_count
#print axioms Steiner45Profile.rounded_bound
