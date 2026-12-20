import Std

namespace EdgeLinkTen

abbrev V := Fin 9

def vtx : List V := List.finRange 9

/-- Complement graph, after choosing a degree-two vertex x=0.
The neighbors are y=1 and z=2; the two triangles are 3,4,5 and 6,7,8.
The first k entries of the triangles are matched; the remaining entries take
an attachment to y or z from the mask. -/
def adj (k mask : Nat) (v w : V) : Bool :=
  let i := min v.val w.val
  let j := max v.val w.val
  if i == j then false
  else if i == 0 then j == 1 || j == 2
  else if i <= 2 then
    if j < 3 then false
    else
      let t := (j - 3) % 3
      t >= k && (i == if mask.testBit (t - k + (if j <= 5 then 0 else 3 - k)) then 2 else 1)
  else if j <= 5 || i >= 6 then true
  else (i - 3 == j - 6) && i - 3 < k

def closed (k m : Nat) (v w : V) : Bool :=
  v == w || adj k m v w

def noContain (k m : Nat) : Bool :=
  vtx.all fun i => vtx.all fun j => i == j ||
    vtx.any fun w => closed k m i w && !(closed k m j w)

def hasTri (k m : Nat) (s : List V) : Bool :=
  s.any fun a => s.any fun b => s.any fun c =>
    adj k m a b && adj k m b c && adj k m a c

def isInd (k m : Nat) (s : List V) : Bool :=
  s.all fun a => s.all fun b => !(adj k m a b)

def choose : Nat → List V → List (List V)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a::t => (choose k t).map (a::·) ++ choose (k+1) t

def anyFourInd (k m : Nat) : Bool :=
  (choose 4 vtx).any (isInd k m)

def dOkay (k m : Nat) : Bool :=
  vtx.all fun v =>
    let d := (vtx.filter (adj k m v)).length
    (2 <= d) && (d <= 3)

def neighH (k m : Nat) (i : V) : List V :=
  vtx.filter fun x => !(closed k m i x)

/-- Necessary tests: degree range; incomparable closed neighborhoods;
no independent four-set in the complement; a triangle in the complement of
each H-neighborhood of size at least five (two cliques must cover it). -/
def survives (k m : Nat) : Bool :=
  dOkay k m && noContain k m && !(anyFourInd k m) &&
    vtx.all (fun v =>
      let n := neighH k m v
      n.length < 5 || hasTri k m n)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem no_completion :
    ([1,2,3] : List Nat).all (fun k =>
      (List.range (2^(6-2*k))).all fun m => !(survives k m)) = true := by decide

#print axioms no_completion

end EdgeLinkTen
