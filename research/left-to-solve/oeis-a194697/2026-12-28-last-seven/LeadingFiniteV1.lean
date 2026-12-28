import Std

namespace Wider70LeadingFinite

abbrev P := Int × Int
abbrev E := P × P

structure State where
  edges : List E
  heads : List E
  deriving BEq, DecidableEq, Repr

def add (p q : P) : P := (p.1+q.1,p.2+q.2)
def sub (p q : P) : P := (p.1-q.1,p.2-q.2)
def sum (p : P) : Int := p.1+p.2
def diff (p : P) : Int := p.1-p.2
def leP (p q : P) : Bool := decide (p.1<q.1 ∨ (p.1=q.1 ∧ p.2≤q.2))
def leE (a b : E) : Bool := if a.1==b.1 then leP a.2 b.2 else leP a.1 b.1
def edge (p q : P) : E := if leP p q then (p,q) else (q,p)
def opposite (e : E) : E := edge (e.1.1,e.2.2) (e.2.1,e.1.2)
def isDiagonal (e : E) : Bool := e.1.1!=e.2.1 && e.1.2!=e.2.2

def branches (p u : P) : List P :=
  let (x,y) := sub p u
  if x==0 then [add p (1,y),add p (-1,y)]
  else if y==0 then [add p (x,1),add p (x,-1)]
  else [add p (x,0),add p (0,y)]

def stepClock (n : Int) : Int := 3*(n/2)+2*(n%2)
def headWindow (n : Int) (p : P) : Bool :=
  decide (n-p.1≤0 ∧ stepClock n-sum p≤2)
def edgeWindow (n : Int) (e : E) : Bool :=
  decide (2*n-e.1.1-e.2.1≤1 ∧ 2*(stepClock n)-sum e.1-sum e.2≤6)

def cap (width : Option Int) (p : P) : Bool := width.all (fun h=>decide (diff p≤h))
def core (width : Option Int) (p : P) : Bool := width.all (fun h=>decide (diff p<h))

def infiniteRoof (e : E) : Bool :=
  let ((x,y),(a,b)) := e
  a==x+1 && y==(x+1)/2 && b==(a+1)/2

def absoluteRear (e : E) : Bool :=
  let ((x,y),(a,b)) := e
  y==(-1-x) && ((a==x+1 && b==y) || (a==x && b==y+1))

def wall (relative : Bool) (width : Option Int) (e : E) : Bool :=
  cap width e.1 && cap width e.2 && (core width e.1 || core width e.2) &&
    (if relative then infiniteRoof e
     else decide (0≤e.1.1) && (infiniteRoof e || absoluteRear e))

def inc8 (p : P) : List P :=
  [(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)].map (add p)

def rmDupsSorted (es : List E) : List E := es.eraseDups

def absoluteJet (n : Int) (relative : Bool) : List E :=
  if n%2==0 && (relative || decide (2≤n)) then
    [((n,n/2),(n+1,n/2-1))]
  else []

def step (n : Int) (relative : Bool) (width : Option Int) (s : State) :
    State × List E :=
  let old := fun e=>s.edges.contains e || wall relative width e
  let touched := fun p=> (inc8 p).any (fun q=>old (edge p q))
  let fromTips := s.heads.flatMap (fun (p,u)=>(branches p u).map (fun q=>(p,q)))
  let offers := ((fromTips ++ absoluteJet n relative)
    |>.filter (fun (p,q)=> cap width p && cap width q)
    |>.map (fun (p,q)=>edge p q))
    |>.filter (edgeWindow (n+1))
  let avail := offers.filter (fun e=> !old e && (!isDiagonal e || !old (opposite e)))
  let fresh := rmDupsSorted (avail.filter (fun e=> !isDiagonal e || !avail.contains (opposite e)))
  let ends := fresh ++ fresh.map (fun e=>(e.2,e.1))
  let faces := ends.filter (fun (p,u)=>
    core width p && headWindow (n+1) p && !touched p &&
      ends.all (fun (a,b)=>if a==p then b==u else true))
  let state := ⟨rmDupsSorted ((s.edges.filter (edgeWindow (n+1))) ++ fresh), rmDupsSorted faces⟩
  (state,fresh)

def slide (d : P) (r : State) : State :=
  let tr := fun (e : E) => (add e.1 d,add e.2 d)
  ⟨r.edges.map tr,r.heads.map tr⟩

def absoluteState (n : Nat) (w : Option Int) : State :=
  (List.range n).foldl (fun st (i : Nat)=>(step (i:Int) false w st).1) ⟨[],[]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exact_anchor_states :
    absoluteState 3 (some 17) = ⟨[((2,1),(3,0))],[((3,0),(2,1))]⟩ ∧
    absoluteState 7 (some 17) = ⟨[((6,3),(7,2))],[((7,2),(6,3))]⟩ := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem minimal_basis_heads :
    (absoluteState 1 (some 4)).heads=[] ∧
    (absoluteState 9 (some 8)).heads=[] ∧
    (absoluteState 25 (some 16)).heads=[] ∧
    (absoluteState 29 (some 18)).heads=[] := by
  decide +kernel

#print axioms exact_anchor_states
#print axioms minimal_basis_heads
end Wider70LeadingFinite
