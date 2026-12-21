
import Std

namespace OverlapPorts

theorem portFour (a b k : Int) (hab : a < b)
    (lo : 2*k-1 ≤ a+b) (hi : a+b ≤ 4*k) :
    ¬ (0 ≤ a ∧ b < k) ∧ ¬ (2*k ≤ a ∧ b < 4*k) := by omega

theorem portOne (a b k : Int) (hab : a < b)
    (lo : 2*k+1 ≤ a+b) (hi : a+b ≤ 4*k+2) :
    ¬ (0 ≤ a ∧ b < k+1) ∧ ¬ (2*k+1 ≤ a ∧ b < 4*k+1) := by omega

theorem portTwo (a b k : Int) (hab : a < b)
    (lo : 4*k-1 ≤ a+b) (hi : a+b ≤ 4*k+2) :
    ¬ (0 ≤ a ∧ b < 2*k) ∧ ¬ (2*k+1 ≤ a ∧ b < 4*k+2) := by omega

theorem portThree (a b k : Int) (hab : a < b)
    (lo : 4*k+1 ≤ a+b) (hi : a+b ≤ 6*k+4) :
    ¬ (0 ≤ a ∧ b < 2*k+1) ∧ ¬ (3*k+2 ≤ a ∧ b < 4*k+3) := by omega

theorem windowMonotone (r i j : Int) (h : i ≤ j) :
    r-(j+1)/2 ≤ r-(i+1)/2 ∧ r+i/2 ≤ r+j/2 := by omega

theorem exactWindow (x y : Int) :
    let r := (x+y+1)/2
    let d := y-x
    r-(d+1)/2=x ∧ r+d/2=y := by
  simp only
  omega

def clip (n r : Nat) : List Nat :=
  (List.range (min (2*r) (2*(n-r)-1) + 1)).map
    (fun j => if j%2=0 then r + j/2 else r - (j+1)/2)

def edge (n : Nat) (e : Nat × Nat) : Nat :=
  min e.1 e.2 * n + max e.1 e.2

def pathEdges (n : Nat) (v : List Nat) : List Nat :=
  (v.zip v.tail).map (edge n)

def cycleEdges (n : Nat) (v : List Nat) : List Nat :=
  (v.zip (v.tail ++ [v.headD 0])).map (edge n)

def ndup (v : List Nat) : Bool := v.eraseDups.length == v.length

abbrev Cert := Nat × Nat × List Nat × List (Nat × List Nat)

def valid (cert : Cert) : Bool := Id.run do
  let (n,d,c,nonempty) := cert
  let roots := List.range n
  let get := fun r : Nat =>
    match nonempty.find? (fun x => x.1 == r) with
    | some x => x.2
    | none => [(clip n r).getLastD 0]
  let old := roots.flatMap (fun r => pathEdges n (clip n r))
  let actual := roots.flatMap (fun r => pathEdges n (get r))
  let missing := cycleEdges n c
  let all := roots.flatMap (fun x => roots.filterMap (fun y =>
    if x < y then some (edge n (x,y)) else none))
  let a := c.findIdx (· == n-1)
  return c.length == n && c.head? == some 0 && ndup c &&
    c.all (· < n) && min a (n-a) == d &&
    ndup (nonempty.map Prod.fst) &&
    nonempty.all (fun p => p.1 < n && !p.2.isEmpty) &&
    roots.all (fun r =>
      (get r).getLast? == (clip n r).getLast? &&
      ndup (get r) && (get r).all (clip n r).contains) &&
    ndup old && old.length == all.length && all.all old.contains &&
    ndup (actual ++ missing) &&
    actual.length + missing.length == all.length &&
    all.all (actual ++ missing).contains

def cases : List Cert := [
  (3, 1, [0,2,1], []),
  (4, 1, [0,3,1,2], [(2, [1,0]), (3, [3,2])]),
  (4, 2, [0,1,3,2], [(1, [1,2]), (2, [3,0])]),
  (5, 1, [0,4,1,2,3], [(1, [1,0,2]), (3, [2,4,3,1])]),
  (5, 2, [0,1,4,2,3], [(2, [1,2,0,4]), (3, [4,3,1])]),
  (6, 1, [0,5,1,2,3,4], [(2, [3,1,0,2,4]), (3, [1,4,5,3,0]), (4, [5,2])]),
  (6, 2, [0,1,5,2,3,4], [(2, [3,0,2,1,4]), (3, [1,3,5,0]), (4, [5,4,2])]),
  (6, 3, [0,1,2,5,3,4], [(2, [1,3,0,2,4]), (3, [4,1,5,0]), (4, [3,2]), (5, [5,4])]),
  (7, 1, [0,6,1,2,3,4,5], [(2, [1,0,4]), (3, [5,2,0,3,1,4,6]), (4, [4,2,6,3,5,1]), (6, [6,5])]),
  (7, 2, [0,1,6,2,3,4,5], [(2, [3,0,2,1,4]), (3, [1,3,5,2,4,0,6]), (4, [4,6,5,1]), (5, [6,3])]),
  (7, 3, [0,1,2,6,3,4,5], [(2, [1,3,0,2,4]), (3, [3,2,5,1,4,0,6]), (4, [6,1]), (5, [4,6,5,3])]),
  (8, 1, [0,7,1,5,2,6,4,3], [(2, [3,1,2,0,4]), (3, [1,4,5,0,6]), (4, [4,2,7,3,5,6,1,0]), (5, [5,7,6,3,2]), (6, [7,4])]),
  (8, 2, [0,1,7,2,3,4,5,6], [(2, [3,0,2,1,4]), (3, [1,3,5,0,4,6]), (4, [4,2,5,1,6,7,0]), (5, [7,3,6,2]), (6, [5,7,4])]),
  (8, 3, [0,1,2,7,3,4,5,6], [(2, [1,3,0,4]), (3, [4,2,0,5,1,6]), (4, [3,5,2,6,4,1,7,0]), (5, [7,6,3,2]), (6, [5,7,4])]),
  (8, 4, [0,1,2,3,7,4,5,6], [(2, [1,3,0,2,4]), (3, [3,5,0,4,1,6]), (4, [4,3,6,2,5,1,7,0]), (5, [7,2]), (6, [5,7,6,4])])
]

theorem allJunctionCertificates : cases.all valid = true := by decide

#print axioms portFour
#print axioms portOne
#print axioms portTwo
#print axioms portThree
#print axioms windowMonotone
#print axioms exactWindow
#print axioms allJunctionCertificates

end OverlapPorts
