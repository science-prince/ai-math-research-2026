import Std.Tactic

namespace UnpaddedBouquet583

def zig (r j : Int) : Int :=
  if j % 2 = 0 then r+j/2 else r-(j+1)/2

theorem edgePosition (x y : Int) (h : x<y) :
    let r := (x+y+1)/2
    let k := y-x
    (zig r (k-1), zig r k) = (x,y) ∨
    (zig r (k-1), zig r k) = (y,x) := by
  dsimp
  unfold zig
  by_cases hm : (y-x)%2=0
  · left
    apply Prod.ext <;> dsimp <;> omega
  · right
    apply Prod.ext <;> dsimp <;> omega

theorem edgePrefixSupport (x y i : Int) (hi : 0≤i) (hj : i≤y-x) :
    x≤zig ((x+y+1)/2) i ∧ zig ((x+y+1)/2) i≤y := by
  unfold zig
  omega

theorem pairedShortcut (r M : Int) (hr : 1≤r) (hM : 2*r≤M) :
    min (2*r) (2*(M+1-r)-1)=2*r ∧
    zig r (2*r-2)=2*r-1 ∧ zig r (2*r-1)=0 ∧ zig r (2*r)=2*r := by
  unfold zig
  omega

theorem baseDonorIsPositive (r : Int) (hr : 2≤r) :
    zig r 0=r ∧ zig r 1=r-1 ∧ 0<zig r 1 := by
  simp [zig]
  omega

theorem anchorOddPrefix (L : Int) (hL : 1≤L) (ho : L%2=1) :
    zig ((L+1)/2) L=0 ∧ zig ((L+1)/2) (L-1)=L := by
  unfold zig
  omega

theorem anchorSupport (L i : Int) (ho : L%2=1) (hi : 0≤i) (hL : i≤L) :
    0≤zig ((L+1)/2) i ∧ zig ((L+1)/2) i≤L := by
  unfold zig
  omega

theorem anchorRootDisjoint (L r : Int) (hr : L<2*r-1) :
    (L+1)/2 < r := by omega

theorem oddBankExtension (r ell : Int) (rEven : r%2=0)
    (hell : 3≤ell) (ellOdd : ell%2=1) :
    r<r+ell-2 ∧ (r+ell-2)%2=1 ∧ (r+ell-1)%2=0 ∧
      r+(ell-1) = r+ell-1 := by omega

theorem armPairParities (a l r : Int) (h : (a+l)%2=1) (hp : l%2=r%2) :
    (a+l+1)%2=0 ∧ (a+l+r)%2=a%2 := by omega

theorem bankTerminalParity (a l r z : Int) (h : (a+l)%2=1) (hp : l%2=r%2)
    (hz : z%2=0) :
    (a+l+1+z)%2=0 ∧ (a+l+z+r)%2=a%2 := by omega

theorem seedEvenPadding (a l r : Int) (ha : a%2=0) (hl : 2≤l)
    (hr : 4≤r) (lp : l%2=0) (rp : r%2=0) :
    let b:=a+l-2
    a≤b ∧ (b+4)%2=0 ∧ b+6≤a+l+r ∧ (a+l+r)%2=0 ∧
      b+6+(r-4)=a+l+r := by omega

theorem twoCopyGuard (L g : Nat) (hL : 4≤L) (hg : L≤g) : 6<2*L ∧ 3≤g := by omega

abbrev Edge := Nat × Nat
def e (x y : Nat) : Edge := (min x y,max x y)
def es (p : List Nat) : List Edge := p.zipWith e (p.drop 1)
def exactInv (P Q : List (List Nat)) (expected : List Edge) : Bool :=
  let old := P.flatMap es
  let new := Q.flatMap es
  P.length == Q.length &&
  (P.zip Q).all (fun (p,q) => p.getLast? == q.getLast? && q.all p.contains && decide q.Nodup) &&
  decide old.Nodup && decide new.Nodup && new.all old.contains &&
  decide expected.Nodup &&
  (old.filter (fun k => !new.contains k)).length == expected.length &&
  expected.all (fun k => old.contains k && !new.contains k)

private def seedP : List (List Nat) :=
  [[1],[2,1,3],[3,2,4,1,5],[3,5,2,6,1],[5,4,6,3],[6,5]]
private def seedQ : List (List Nat) :=
  [[1],[1,2,3],[2,4,1,5],[3,6,1],[4,6,5,3],[5]]

theorem sixthreeSeed : exactInv seedP seedQ (es [3,1] ++ es [4,5,2,6]) = true := by
  decide +kernel

def zNat (r i : Nat) : Nat := if i % 2 = 0 then r+i/2 else r-(i+1)/2
def slot (n r : Nat) : List Nat := (List.range (1+min (2*r) (2*(n-r)-1))).map (zNat r)
def pencil (n r : Nat) (act : List Nat) (cuts : List (Nat × Nat)) : List Nat :=
  let k := if act.contains r then 1 else 0
  let row := (slot n r).drop k
  let row := if act.contains (2*r) then row.filter (· != 0) else row
  match cuts.find? (fun u=>u.1==r) with
  | none => row
  | some c => row.drop c.2

set_option maxRecDepth 4096 in
theorem ordinaryBankExact :
    exactInv ((List.range 15).map (slot 15))
      ((List.range 15).map (fun r => pencil 15 r [4,6,10]
        [(2,1),(3,1),(5,1),(7,1),(8,1),(9,1),(11,1),(12,1),(13,1),(14,1)]))
      (es [0,3,2,1] ++ es [0,4,5,0] ++ es [0,6,7,8,9,0] ++ es [0,10,11,12,13,14]) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem shiftedModeExact :
    exactInv ((List.range 14).map (slot 14))
      ((List.range 14).map (fun r => pencil 14 r [6,8,12]
        [(2,3),(5,1),(7,1),(9,1),(11,1),(13,1)]))
      (es [2,1,3,0] ++ es [0,5,4] ++ es [0,6,7,0] ++ es [0,8,9] ++ es [0,11,10] ++ es [0,12,13]) = true := by
  decide +kernel

#print axioms edgePosition
#print axioms edgePrefixSupport
#print axioms pairedShortcut
#print axioms baseDonorIsPositive
#print axioms anchorOddPrefix
#print axioms anchorSupport
#print axioms anchorRootDisjoint
#print axioms oddBankExtension
#print axioms armPairParities
#print axioms bankTerminalParity
#print axioms seedEvenPadding
#print axioms twoCopyGuard
#print axioms sixthreeSeed
#print axioms ordinaryBankExact
#print axioms shiftedModeExact

end UnpaddedBouquet583
