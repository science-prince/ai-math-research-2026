import Std

namespace AdjacentPorts583

def z (r j : Int) : Int := if j % 2 = 0 then r + j / 2 else r - (j + 1) / 2

theorem fiveDistinctRoots (k : Int) (h : 3 ≤ k) :
    0 < k ∧ k < k+1 ∧ k+1 < k+2 ∧ k+2 < 2*k ∧
    2*k < 2*k+1 ∧ 2*k+1 < 4*k := by omega

theorem kTail (k : Int) (h : 3 ≤ k) :
    z k (2*k-3) = 1 ∧ z k (2*k-2) = 2*k-1 ∧
    z k (2*k-1) = 0 ∧ z k (2*k) = 2*k := by unfold z; omega

theorem pTail (k : Int) (h : 3 ≤ k) :
    z (k+1) (2*k-5) = 3 ∧ z (k+1) (2*k-4) = 2*k-1 ∧
    z (k+1) (2*k-3) = 2 ∧ z (k+1) (2*k-2) = 2*k ∧
    z (k+1) (2*k-1) = 1 ∧ z (k+1) (2*k) = 2*k+1 ∧
    z (k+1) (2*k+1) = 0 ∧ z (k+1) (2*k+2) = 2*k+2 := by
  unfold z
  omega

theorem cTail (k : Int) (h : 3 ≤ k) :
    z (k+2) (2*k-4) = 2*k ∧ z (k+2) (2*k-3) = 3 ∧
    z (k+2) (2*k-2) = 2*k+1 ∧ z (k+2) (2*k-1) = 2 ∧
    z (k+2) (2*k) = 2*k+2 ∧ z (k+2) (2*k+1) = 1 := by
  unfold z
  omega

theorem vTail (k : Int) (h : 3 ≤ k) :
    z (2*k) (4*k-3) = 1 ∧ z (2*k) (4*k-2) = 4*k-1 ∧
    z (2*k) (4*k-1) = 0 ∧ z (2*k) (4*k) = 4*k := by unfold z; omega

theorem tEnds (k : Int) (h : 3 ≤ k) :
    z (2*k+1) 0 = 2*k+1 ∧ z (2*k+1) 1 = 2*k ∧
    z (2*k+1) 2 = 2*k+2 ∧
    z (2*k+1) (4*k-2) = 4*k ∧ z (2*k+1) (4*k-1) = 1 := by unfold z; omega

theorem earlyK (k j : Int) (h : 3 ≤ k) (hj : 0 ≤ j ∧ j ≤ 2*k-3) :
    1 ≤ z k j ∧ z k j ≤ 2*k-2 := by unfold z; omega
theorem earlyP (k j : Int) (h : 3 ≤ k) (hj : 0 ≤ j ∧ j ≤ 2*k-5) :
    3 ≤ z (k+1) j ∧ z (k+1) j ≤ 2*k-2 := by unfold z; omega
theorem earlyC (k j : Int) (h : 3 ≤ k) (hj : 0 ≤ j ∧ j ≤ 2*k-4) :
    4 ≤ z (k+2) j ∧ z (k+2) j ≤ 2*k := by unfold z; omega
theorem earlyV (k j : Int) (_h : 3 ≤ k) (hj : 0 ≤ j ∧ j ≤ 4*k-3) :
    1 ≤ z (2*k) j ∧ z (2*k) j ≤ 4*k-2 := by unfold z; omega
theorem middleSupportWindow (k : Int) (h : 3 ≤ k) :
    0 < 1 ∧ 1 < 3 ∧ 3 < 2*k-1 ∧ 2*k-1 < 2*k+1 ∧
    2*k+1 < 4*k-1 ∧ 4*k-1 < 4*k := by omega

def zz (r : Int) (n : Nat) : List Int := (List.range n).map fun i => z r (Int.ofNat i)
def ed (x y : Int) : Int × Int := (min x y, max x y)
def edges (p : List Int) : List (Int × Int) := (p.zip (p.drop 1)).map (fun (x,y) => ed x y)
def swapped (x : Int) : Int := if x = 0 then 1 else if x = 1 then 0 else x

def wanted (k : Nat) : List Int :=
  let t : Int := Int.ofNat (2*k+1)
  ([t,0] ++ (zz t (4*k)).drop 2 ++ [t-1,t]).map swapped

abbrev Spec := List (List Int × List Int)
def nine : Spec :=
  [([1,0,2], [2]),
   ([2,1,3,0,4], [1,3,0,2,4]),
   ([3,2,4,1,5,0,6], [4,3,5,2,1,0,6]),
   ([4,3,5,2,6,1,7,0,8], [5,0,7,1,4,6,8]),
   ([5,4,6,3,7,2,8,1], [3,2,6,5,8,1]),
   ([6,5,7,4,8,3], [6,7,4,8,3]),
   ([7,6,8,5], [8,7,5]),
   ([8,7], [7])]

def template (k : Nat) : Spec :=
  let a := Int.ofNat k
  let t := 2*a+1
  let M := 4*a
  [(zz a (2*k+1), zz a (2*k-2) ++ [t-1]),
   (zz (a+1) (2*k+3), zz (a+2) (2*k-3) ++ [2,t,0,t+1]),
   (zz (a+2) (2*k+2), zz (a+1) (2*k-4) ++ [t-1,t+1,2,t-2,1]),
   (zz (2*a) (4*k+1), [t,3,t-2,0,M-1,1,M]),
   (zz t (4*k), zz (2*a) (4*k-2))]

def audit (n : Int) (s : Spec) (w : List Int) : Bool :=
  let old := s.flatMap (fun (p,_) => edges p)
  let new := s.flatMap (fun (_,q) => edges q)
  let lost := old.filter fun e => !new.contains e
  (s.all fun (p,q) => decide (p.Nodup ∧ q.Nodup ∧ p.length > 1 ∧ q.length ≥ 1)
      && p == zz p.head! p.length && p.getLast? == q.getLast?
      && p.all (fun x => decide (0 ≤ x ∧ x < n)) && q.all (fun x => p.contains x))
  && decide (old.Nodup ∧ new.Nodup ∧ (w.take (w.length-1)).Nodup)
  && new.all (fun e => old.contains e) && lost.contains (ed 0 (n-1))
  && lost.length == n.toNat && w.head? == w.getLast?
  && lost.all (fun e => (edges w).contains e)
  && (edges w).all (fun e => lost.contains e)

theorem nine_exact : audit 9 nine (wanted 2) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem unbounded_template_exact_controls :
    ([3,4,5,6,7,8] : List Nat).all (fun k =>
      audit (Int.ofNat (4*k+1)) (template k) (wanted k)) = true := by decide +kernel

#print axioms fiveDistinctRoots
#print axioms kTail
#print axioms pTail
#print axioms cTail
#print axioms vTail
#print axioms tEnds
#print axioms earlyK
#print axioms earlyP
#print axioms earlyC
#print axioms earlyV
#print axioms middleSupportWindow
#print axioms nine_exact
#print axioms unbounded_template_exact_controls

end AdjacentPorts583
