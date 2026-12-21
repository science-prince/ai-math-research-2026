import Std.Tactic

namespace BranchBouquet583

def izig (r j : Int) : Int :=
  if j % 2 = 0 then r + j/2 else r - (j+1)/2

theorem hubTail (j : Int) (h : 1 ≤ j) :
    izig j (2*j-2) = 2*j-1 ∧ izig j (2*j-1) = 0 ∧ izig j (2*j) = 2*j := by
  unfold izig
  omega

theorem hubIndex (r i : Int) (hr : 1 ≤ r) (hi : 0 ≤ i) :
    izig r i = 0 ↔ i = 2*r-1 := by
  unfold izig
  omega

theorem positionFits (L r i : Int) (hi : 0 ≤ i ∧ i ≤ 2*r ∧ i ≤ 2*(L-r)-1) :
    0 ≤ izig r i ∧ izig r i < L := by
  unfold izig
  omega

theorem spokeSlot (m j : Int) (_hj : 1 ≤ j) (hm : j ≤ m) :
    min (2*j) (2*((2*m+1)-j)-1) = 2*j := by omega

theorem donorStartAndEvenPetal (r : Int) :
    izig r 0 = r ∧ izig r 1 = r-1 ∧ izig r 2 = r+1 ∧ izig r 3 = r-2 := by
  simp [izig]

theorem cropOddBank (a ell : Int) (ha : 2 ≤ a) (he : 3 ≤ ell)
    (aEven : a%2 = 0) (ellOdd : ell%2 = 1) :
    1 ≤ a ∧ a < a+ell-2 ∧ (a+ell-2)%2 = 1 ∧ (a+ell-1)%2 = 0 ∧
    ((a+ell-2)-a)+2 = ell := by omega

theorem squareLocal (off : Int) :
    izig (off+3) 0 = off+3 ∧ izig (off+3) 1 = off+2 ∧
      izig (off+3) 2 = off+4 := by simp [izig] <;> omega

theorem evenReceiverFits (a ell L : Int) (ha : 0 ≤ a) (he : 6 ≤ ell)
    (hL : a+ell+2 < L) :
    1 ≤ (a+ell)-2 ∧ (a+ell)+1 < L ∧ 3 ≤ 2*(a+ell) ∧
      3 ≤ 2*(L-(a+ell))-1 := by omega

theorem evenCorridorKeepsPairs (a ell r : Int) (aEven : a%2 = 0)
    (ellEven : ell%2 = 0) (hr : a+3 ≤ r ∧ r ≤ a+ell-2) :
    r ≠ a+2 ∧ r ≠ a+ell ∧ r-1 ≥ a+2 := by omega

theorem evenPetalCount (a ell : Int) :
    ((a+ell-2)-(a+2))+4 = ell := by omega

theorem armEvenPad (a ell : Int) (h : a%2=0) (_he : 2 ≤ ell) :
    (a+ell+1+(if ell%2=0 then 1 else 0))%2=0 ∧
      a+ell+1 ≤ a+ell+1+(if ell%2=0 then 1 else 0) := by split <;> omega

theorem intervalPrefixRoot (a r b : Int) (ha : a<r) (_hb : r≤b) :
    r≠a ∧ (r=b → a<b) := by omega

theorem hubEven (oddBank highEven longArms extraPairs petals : Nat) :
    (2*petals + longArms + (2*oddBank+2*highEven+longArms+2*extraPairs))%2=0 := by omega

theorem twoCopyDegreeGuard (n d b : Nat) (hn : 5≤n) (hd : d≤n-1)
    (_hb : b+d+1=2*n) : 6<2*n ∧ 3≤b ∧ b≥n := by omega

def zig (r i : Nat) : Nat :=
  if i%2=0 then r+i/2 else r-(i+1)/2
def slot (n r : Nat) : List Nat :=
  (List.range (1+min (2*r) (2*(n-r)-1))).map (zig r)
abbrev Edge := Nat × Nat
def ed (x y : Nat) : Edge := (min x y,max x y)
def edges (p : List Nat) : List Edge := p.zipWith ed (p.drop 1)
def rep (n r : Nat) (act : List Nat) (cuts : List (Nat × Nat)) : List Nat :=
  let dropFirst := if act.contains r then 1 else 0
  let q := (slot n r).drop dropFirst
  let q := if act.contains (2*r) then q.filter (· != 0) else q
  match cuts.find? (fun u => u.1 == r) with
  | none => q
  | some ri => q.drop (ri.2-dropFirst)
def literal (n : Nat) (act : List Nat) (cuts : List (Nat × Nat)) (F : List Edge) : Bool :=
  let R := List.range n
  let old := R.flatMap (fun r => edges (slot n r))
  let new := R.flatMap (fun r => edges (rep n r act cuts))
  R.all (fun r =>
    let p := slot n r
    let q := rep n r act cuts
    q.getLast? == p.getLast? && decide q.Nodup && q.all p.contains) &&
  decide old.Nodup && decide new.Nodup && old.length == n*(n-1)/2 &&
  new.all old.contains &&
  (old.filter (fun e => !new.contains e)).length == F.length &&
  F.all (fun e => old.contains e && !new.contains e) && decide F.Nodup

-- Odd C5 and C7 bouquet bank with two preserved extra missing stubs.
set_option maxRecDepth 8192 in
theorem oddMixedExact :
    literal 13 [2,6,12] [(3,1),(4,1),(5,1),(7,1),(8,1),(9,1),(10,1),(11,1)]
      (edges [0,2,3,4,5,0] ++ edges [0,6,7,8,9,10,11,0] ++ [(0,1),(0,12)]) =
        true := by decide +kernel

-- A C8 and a C4 at the same hub; one isolate per even cycle.
set_option maxRecDepth 8192 in
theorem evenMixedExact :
    literal 15 [2,8,14] [(3,1),(4,1),(5,1),(6,1),(8,3),(13,2)]
      (edges [0,7,9,6,5,4,3,2,0] ++ edges [0,13,12,14,0] ++ [(0,1),(0,8)]) =
        true := by decide +kernel

-- Two distinct branch lengths, 3 and 4, plus an additional pair of short arms.
set_option maxRecDepth 8192 in
theorem mixedArmExact :
    literal 13 [2,6,12] [(3,1),(4,1),(7,1),(8,1),(9,1)]
      (edges [0,2,3,4] ++ edges [0,6,7,8,9] ++ [(0,1),(0,5),(0,11),(0,12)]) =
        true := by decide +kernel

#print axioms hubTail
#print axioms hubIndex
#print axioms positionFits
#print axioms spokeSlot
#print axioms donorStartAndEvenPetal
#print axioms cropOddBank
#print axioms squareLocal
#print axioms evenReceiverFits
#print axioms evenCorridorKeepsPairs
#print axioms evenPetalCount
#print axioms armEvenPad
#print axioms intervalPrefixRoot
#print axioms hubEven
#print axioms twoCopyDegreeGuard
#print axioms oddMixedExact
#print axioms evenMixedExact
#print axioms mixedArmExact

end BranchBouquet583
