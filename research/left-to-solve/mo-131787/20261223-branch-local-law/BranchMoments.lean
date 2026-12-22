import Std

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

namespace LCABranchMoments

structure Weight where
  seeds : Nat
  branching : Nat
  deriving DecidableEq, Repr

def Weight.total (w : Weight) : Nat := w.seeds+w.branching
def Weight.leaf : Weight := ⟨1, 0⟩
def Weight.unary (w : Weight) : Weight := ⟨w.seeds+1, w.branching⟩
def Weight.fork (a b : Weight) : Weight := ⟨a.seeds+b.seeds, a.branching+b.branching+1⟩
def Weight.more (a b : Weight) : Weight := ⟨a.seeds+b.seeds, a.branching+b.branching⟩

theorem support_leaf : Weight.leaf.branching < Weight.leaf.seeds := by decide

theorem support_unary (a : Weight) (ha : a.branching < a.seeds) :
    a.unary.branching < a.unary.seeds := by
  simp [Weight.unary]
  omega

theorem support_fork (a b : Weight) (ha : a.branching < a.seeds)
    (hb : b.branching < b.seeds) : (a.fork b).branching < (a.fork b).seeds := by
  simp [Weight.fork]
  omega

theorem support_more (a b : Weight) (ha : a.branching < a.seeds)
    (hb : b.branching < b.seeds) : (a.more b).branching < (a.more b).seeds := by
  simp [Weight.more]
  omega

theorem rotation_atoms :
    Weight.leaf = ⟨1,0⟩ ∧ Weight.leaf.unary = ⟨2,0⟩
      ∧ Weight.leaf.fork Weight.leaf = ⟨2,1⟩ := by decide

-- Equal phases of the three support monomials force the two phase axes
-- to vanish. This models finite cyclic phases; the argument in R/Z is paper.
theorem phase_axes (a b m : Int) (h1 : a%m = (a+a)%m)
    (h2 : (a+a)%m = (a+a+b)%m) : a%m=0 ∧ b%m=0 := by
  have hA := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1.symm
  have hB := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2.symm
  rw [show a+a-a=a by omega] at hA
  rw [show a+a+b-(a+a)=b by omega] at hB
  exact ⟨hA,hB⟩

def Weight.feasible (w : Weight) (k : Nat) : Prop :=
  w.seeds ≤ k ∧ k ≤ w.total

theorem slack_to_size (w : Weight) (k j : Nat)
    (h : w.feasible k) (hj : j=k-w.seeds) :
    j ≤ w.branching ∧ w.total+j=k+w.branching := by
  unfold Weight.feasible Weight.total at *
  omega

theorem no_overlong_shape (w : Weight) (k : Nat)
    (h : w.feasible k) (hb : w.branching < w.seeds) :
    w.total < 2*k := by
  unfold Weight.feasible Weight.total at *
  omega

def row (xs : List (List Nat)) (n h : Nat) : Nat := (xs.getD n []).getD h 0

def derivativeCoefficient (bs : List (List Nat)) (i h cutoff : Nat) : Nat :=
  ((List.range cutoff).drop 1).foldl (fun acc d =>
    if i%d=0 && h%(i/d)=0 then acc+d*row bs d (h/(i/d)) else acc) 0

def productTerm (bs ms : List (List Nat)) (n h : Nat) : Nat :=
  derivativeCoefficient bs n h n +
    ((List.range n).drop 1).foldl (fun acc i => acc+
      (List.range (h+1)).foldl (fun s j =>
         s+derivativeCoefficient bs i j (i+1)*row ms (n-i) (h-j)) 0) 0

def getRows (N : Nat) : List (List Nat) × List (List Nat) :=
  (List.range N).foldl (fun (bs,ms) k =>
    let n:=k+1
    let ps := (List.range n).map (fun h => productTerm bs ms n h / n)
    let br := (List.range n).map (fun h =>
      (if n=1 ∧ h=0 then 1 else 0) + row bs (n-1) h +
      (if h=0 then 0 else ps.getD (h-1) 0))
    (bs++[br],ms++[(List.zipWith (·+·) br ps)])) ([[]],[[1]])

theorem coefficients_twelve : (getRows 12).1 =
  [[], [1], [1,1], [1,3,1], [1,7,6,2], [1,13,22,14,3],
   [1,23,63,69,32,6], [1,37,155,255,197,74,11], [1,58,344,803,912,555,172,23],
   [1,87,707,2225,3491,3050,1514,405,46],
   [1,128,1371,5632,11639,13745,9706,4095,955,98],
   [1,183,2537,13232,34911,53367,50310,29855,10917,2266,207],
   [1,259,4520,29324,96287,184887,223053,174954,89427,28910,5394,451]] := by decide +kernel

theorem numerator_divisibility_twelve :
    (List.range 12).all (fun k =>
      let (bs,ms):= getRows k
      let n:=k+1
      (List.range n).all (fun h => productTerm bs ms n h % n == 0)) := by decide +kernel

def powerTailFactor (J : Nat) (x : Rat) : Rat :=
  (x^(J+1)) * ((J+1 : Nat) - (J:Rat)*x) / (1-x)^2

-- A check of the explicit positive bound for the omitted i-index tails.
theorem tail_bound_at_endpoint :
    (24:Rat)/5*powerTailFactor 22 (206244550341/1000000000000) < (1:Rat)/10^12 :=
  by decide +kernel

theorem geometric_tail_derivative_bound :
    (8:Rat)*(206244550341/1000000000000)^2 < 1/2 := by decide +kernel

#print axioms support_leaf
#print axioms support_unary
#print axioms support_fork
#print axioms support_more
#print axioms rotation_atoms
#print axioms phase_axes
#print axioms slack_to_size
#print axioms no_overlong_shape
#print axioms coefficients_twelve
#print axioms numerator_divisibility_twelve
#print axioms tail_bound_at_endpoint
#print axioms geometric_tail_derivative_bound

end LCABranchMoments
