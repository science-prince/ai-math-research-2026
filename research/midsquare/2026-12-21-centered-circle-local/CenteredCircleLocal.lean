import Std

namespace CenteredCircleLocal

def sq (p x : Nat) : Bool :=
  (List.range p).any fun a => a*a%p == x%p

def qvals (p x y : Nat) : List Nat :=
  [((x+1)^2+(y+1)^2)%p, ((x+1)^2+(y+p-1)^2)%p,
   ((x+p-1)^2+(y+1)^2)%p, ((x+p-1)^2+(y+p-1)^2)%p]

def row (p s : Nat) : List Nat :=
  (List.range p).flatMap fun x =>
    (List.range p).filterMap fun y =>
      let qs := qvals p x y
      if ((x*x+y*y)%p == 4*s%p) && qs.all (sq p)
      then some ((qs.filter (· == 0)).length) else none

def table (p : Nat) : List (Nat × Nat × Nat × Nat) :=
  ((List.range p).filter (sq p)).map fun s =>
    let r := row p s
    (s, (r.filter (· == 0)).length, (r.filter (· == 1)).length,
     (r.filter (· == 2)).length)

def smallSide (m l x y : Nat) : Bool :=
  ((x%2 != 0) || (y%2 != 0) || (l%2 != 0)) &&
   (sq m (x^2+y^2)) && (sq m ((x+m-l)^2+y^2)) &&
   (sq m (x^2+(y+m-l)^2)) && (sq m ((x+m-l)^2+(y+m-l)^2))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem mod5 : table 5 = [(0,0,0,0),(1,0,0,0),(4,0,0,4)] := by decide
theorem mod7 : table 7 = [(0,1,0,0),(1,0,0,0),(2,0,0,0),(4,0,4,0)] := by decide
theorem mod11 : table 11 =
  [(0,0,0,0),(1,0,0,0),(3,4,0,0),(4,0,0,0),(5,0,0,0),(9,0,0,0)] := by decide
theorem mod13 : table 13 =
  [(0,0,0,0),(1,0,8,0),(3,0,0,0),(4,0,0,4),(9,0,0,0),(10,0,0,0),(12,0,0,0)] := by decide

theorem roots25 : (List.range 25).filter (fun r => r^2%25 == 9) = [3,22] := by decide
theorem roots169 : (List.range 169).filter (fun r => r^2%169 == 134) = [50,119] := by decide
theorem selectedHalf5 : 18^2%25=24 ∧ (2*9)%25=18 ∧ sq 5 19 = true := by decide
theorem selectedHalf13 : 99^2%169=168 ∧ (2*134)%169=99 ∧ sq 13 100 = true := by decide
theorem oddSquare16:
    (List.range 16).all (fun a =>
      (a%2 == 0) || ((a^2+4)%16 != 0 && (a^2+4)%16 != 1 &&
                     (a^2+4)%16 != 4 && (a^2+4)%16 != 9)) = true := by decide

#print axioms mod5
#print axioms mod7
#print axioms mod11
#print axioms mod13
#print axioms roots25
#print axioms roots169
#print axioms selectedHalf5
#print axioms selectedHalf13
#print axioms oddSquare16

end CenteredCircleLocal
