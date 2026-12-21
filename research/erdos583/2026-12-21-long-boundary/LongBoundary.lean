import Std

namespace Erdos583LongBoundary
def zig (r j : Int) : Int := if j % 2 = 0 then r+j/2 else r-(j+1)/2

theorem centralTail (k : Int) (hk : 1 ≤ k) :
    zig (2*k) (4*k-3) = 1 ∧ zig (2*k) (4*k-2) = 4*k-1 ∧
      zig (2*k) (4*k-1) = 0 := by
  unfold zig
  omega

theorem donorTail (k : Int) (hk : 1 ≤ k) :
    zig (3*k) (2*k-2) = 4*k-1 ∧ zig (3*k) (2*k-1) = 2*k := by
  unfold zig
  omega

theorem centralSpan (k j : Int) (hk : 1 ≤ k) (hj : 0 ≤ j ∧ j < 4*k) :
    0 ≤ zig (2*k) j ∧ zig (2*k) j < 4*k := by
  unfold zig
  omega

theorem donorSpan (k j : Int) (hk : 1 ≤ k) (hj : 0 ≤ j ∧ j < 2*k) :
    2*k ≤ zig (3*k) j ∧ zig (3*k) j < 4*k := by
  unfold zig
  omega

theorem zigSumClass (r j : Int) :
    zig r j + zig r (j+1) = 2*r-1 ∨ zig r j + zig r (j+1) = 2*r := by
  unfold zig
  omega

theorem threeRoots (k : Int) (hk : 1 ≤ k) : 0 < 1 ∧ 1 < 2*k ∧ 2*k < 3*k ∧ 3*k < 4*k := by omega

theorem overlapOnly (b x y : Int) (hxy : x < y)
    (hleft : y ≤ b) (hright : b-1 ≤ x) :
    (x,y)=(b-1,b) := by
  apply Prod.ext <;> dsimp <;> omega

theorem oldBoundaryPrefix (b : Int) :
    zig b 0=b ∧ zig b 1=b-1 ∧ zig b 2=b+1 := by simp [zig]

theorem exactSlack (t : Nat) :
    ∃ q h : Nat, q ≤ 3 ∧ q+h=t ∧ (h=0 ∨ ∃ k : Nat, 1≤k ∧ h+2=4*k) := by
  if hs : t ≤ 3 then
    exact ⟨t,0,hs,by omega,Or.inl rfl⟩
  else
    refine ⟨(t-2)%4, t-(t-2)%4, by omega, by omega, Or.inr ?_⟩
    refine ⟨(t-2)/4+1,by omega,by omega⟩

theorem capsKeepDistance (d q h : Nat) : min (d+q+h) d = d := by omega

theorem boundedStepArcs (a b j : Nat) (hab : a ≤ b) (hj : 1 ≤ j) :
    min (a+1) (b+j) = a+1 := by omega

def nz (r j : Nat) : Nat := if j%2=0 then r+j/2 else r-(j+1)/2
def Z (r len : Nat) : List Nat := (List.range len).map (nz r)
def clip (n r : Nat) : List Nat := Z r (1+min (2*r) (2*(n-r)-1))
def edge (n a b : Nat) : Nat := min a b*n+max a b
def edges (n : Nat) (p : List Nat) : List Nat :=
  (p.zip p.tail).map (fun e => edge n e.1 e.2)

abbrev Repairs := List (List Nat × List Nat)
def nd (p : List Nat) : Bool := p.eraseDups.length == p.length

def valid (n : Nat) (I : Repairs) (F : List Nat) : Bool :=
  let a := I.flatMap (fun r => edges n r.1)
  let b := I.flatMap (fun r => edges n r.2)
  I.all (fun (p,q) => p.length>1 && p == Z (p.headD 0) p.length &&
      p.all (· < n) && nd p && nd q && q.getLast? == p.getLast? && q.all p.contains) &&
  nd a && nd (b++F) && (b++F).length == a.length && (b++F).all a.contains

def full (n : Nat) (Q : List (Nat × List Nat)) : Repairs :=
  (List.range n).tail.map (fun r =>
     let p := clip n r
     let q := ((Q.find? (fun a => a.1==r)).map Prod.snd).getD [p.getLastD 0]
     (p,q))

def base : List (List Nat × List (Nat × List Nat)) := [
 ([0,2,3,1,0],[(1,[1,2]),(2,[3,0])]),
 ([0,3,4,1,2,0],[(2,[1,0,4]),(3,[4,2,3,1])]),
 ([0,4,5,1,2,3,0],[(1,[1,0,2]),(2,[3,1,4]),(3,[2,5,0]),(4,[5,3,4,2])]),
 ([0,5,6,1,2,3,4,0],[(2,[1,3,0,2,4]),(3,[4,1,0,6]),(4,[3,6,2,5,1]),(5,[6,4,5,3])])]

def small : List (List Nat × List (Nat × List Nat)) := [
 ([0,2,3,1],[(1,[0,1,2]),(2,[3,0])]),
 ([0,3,4,2,1],[(1,[0,2]),(2,[2,3,1,0,4]),(3,[4,1])]),
 ([0,4,5,2,3,1],[(1,[0,2]),(2,[3,0,1,4]),(3,[2,1,5,0]),(4,[5,3,4,2])]),
 ([0,5,6,2,3,4,1],[(1,[0,2]),(2,[2,1,3,0,4]),(3,[4,5,1,0,6]),(4,[3,5,2,4,6,1]),(5,[6,3])])]

def containsComplete (n : Nat) (I : Repairs) : Bool :=
  let old := I.flatMap (fun r => edges n r.1)
  let all := (List.range n).flatMap (fun x => (List.range n).filterMap
     (fun y => if x<y then some (edge n x y) else none))
  nd old && old.length==all.length && all.all old.contains

def validSeed : List Nat × List (Nat × List Nat) → Bool
  | (p,Q) => let n := p.length-1; let I:=full n Q
             p.take 3 == [0,n-2,n-1] && p.getLast? == some 0 &&
             nd p.dropLast && p.all (· < n) && containsComplete n I && valid n I (edges n p)

def validSmall : List Nat × List (Nat × List Nat) → Bool
  | (p,Q) => let n := p.length; let I:=full n Q
             p.take 3 == [0,n-2,n-1] && p.getLast? == some 1 &&
             nd p && p.all (· < n) && containsComplete n I && valid n I (edges n p)

theorem allFourSeeds : base.all validSeed = true := by decide
theorem allFourOldSmall : small.all validSmall = true := by decide

def longRows (k : Nat) : Repairs :=
  let s:=2*k; let t:=3*k
  let p:=Z s (4*k); let q:=Z t (2*k)
  [([1,0],[0]),(p,q.dropLast++[1,0]),(q,[s])]
def longPath (k : Nat) : List Nat :=
   [0,4*k-1] ++ (Z (2*k) (4*k-2))

def longControl (k : Nat) : Bool :=
  let n:=4*k; let p:=longPath k; let I:=longRows k
  p.length==n && nd p && p.all (· < n) && p.take 2 == [0,n-1] &&
  p.getLast? == some 1 && valid n I (edges n p)

theorem largeGraftControls : ([1,2,3,4,5,6,7,8] : List Nat).all longControl = true := by decide

#print axioms centralTail
#print axioms donorTail
#print axioms centralSpan
#print axioms donorSpan
#print axioms zigSumClass
#print axioms threeRoots
#print axioms overlapOnly
#print axioms oldBoundaryPrefix
#print axioms exactSlack
#print axioms capsKeepDistance
#print axioms boundedStepArcs
#print axioms allFourSeeds
#print axioms allFourOldSmall
#print axioms largeGraftControls
end Erdos583LongBoundary
