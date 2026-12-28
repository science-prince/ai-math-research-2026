import Lean

namespace Wider70EarlyCropFinite

abbrev Point := Int × Int
abbrev Edge := Point × Point

def put (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def sum (p : Point) : Int := p.1+p.2
def mk (p q : Point) : Edge :=
  if p.1<q.1 ∨ p.1=q.1 ∧ p.2≤q.2 then (p,q) else (q,p)
def diag (e : Edge) : Bool := e.1.1!=e.2.1 && e.1.2!=e.2.2
def opposite (e : Edge) : Edge := mk (e.1.1,e.2.2) (e.2.1,e.1.2)
def clear (S : List Edge) (e : Edge) : Bool := !(diag e && S.contains (opposite e))

def rear (h : Nat) : List Edge :=
  (List.range h).flatMap fun (i : Nat) =>
    let y : Int := 2*Int.ofNat i
    [mk (0,y+1) (1,y),mk (0,y+1) (1,y+2)]

def lowerLip (i : Nat) : Point := ((i:Int)+1,(i:Int)/2)
def lowerRoof (h : Nat) : List Edge :=
  (List.range (2*h)).map (fun i=>mk (lowerLip i) (lowerLip (i+1)))

def jet (h n : Nat) (c : Int) : List Edge :=
  let a : Point := ((n:Int)-1,(n:Int)/2-1)
  if 4≤n ∧ n≤2*h ∧ n%2=0 ∧ sum a<c then [mk a (put a (0,1))] else []

def children (p u : Point) : List Edge :=
  let dx:=p.1-u.1; let dy:=p.2-u.2
  let dirs : List Point :=
    if dx=0 then [(1,dy),(-1,dy)]
    else if dy=0 then [(dx,1),(dx,-1)]
    else [(dx,0),(0,dy)]
  dirs.map (fun d=>mk p (put p d))

def endpoints (S : List Edge) : List Point :=
  (S.flatMap (fun e=>[e.1,e.2])).eraseDups

def neighbors (S : List Edge) (p : Point) : List Point :=
  (S.filterMap (fun e=>if e.1=p then some e.2 else if e.2=p then some e.1 else none)).eraseDups

def step (h n : Nat) (c : Int) (old : List Edge × List Edge) : List Edge × List Edge :=
  let raw := ((old.2.flatMap (fun e=>children e.1 e.2)) ++ jet h n c).eraseDups
  let candidates := raw.filter (fun e=>!old.1.contains e && clear old.1 e)
  let add := candidates.filter (clear candidates)
  let occupied := endpoints old.1
  let live := (endpoints add).filterMap (fun p=>
    if !occupied.contains p && decide (sum p<c) then
      match neighbors add p with
      | [u] => some (p,u)
      | _ => none
    else none)
  (old.1 ++ add,live)

def run (h : Nat) (c : Int) : Nat → List Edge × List Edge
  | 0=>((rear h ++ lowerRoof h).eraseDups,[])
  | n+1=>step h (n+1) c (run h c n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem power_two_four_eight :
    (run 2 3 0).2=[] ∧ (run 4 5 1).2=[] ∧ (run 8 9 9).2=[] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem eight_last_nonempty :
    (run 8 9 7).2=[((1,5),(2,4))] ∧ (run 8 9 8).2=[] := by
  decide +kernel

#print axioms power_two_four_eight
#print axioms eight_last_nonempty
end Wider70EarlyCropFinite
