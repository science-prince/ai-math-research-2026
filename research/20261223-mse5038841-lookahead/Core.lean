import Lean

namespace OptionalFivePolicy

abbrev State := Nat × Nat × Nat
abbrev Edge := State × Nat × Nat × Nat

/-- Ordinary odd steps are combined with the subsequent legal halving. -/
def branch (p : Nat → Bool) (r H S b : Nat) : List Edge :=
  if S % 2 = 0 then [((H-1,S/2,3*r%5),b,2,0)]
  else if r ≠ 0 then [((H-1,((3*S+1)/2)%(2^(H-1)),(9*r+3)%5),b,2,1)]
  else
    (List.range 8).flatMap (fun T =>
      if T % 2^H ≠ S then []
      else
        let q := b * 2^(3-H)
        if p T then [((2,((3*T+1)/2)%4,3),q,2,1)]
        else (List.range 5).map (fun v => ((3,(5*T)%8,v),5*q,5,0)))

def edges (p : Nat → Bool) : State → List Edge
  | (0,_,r) => branch p r 1 0 2 ++ branch p r 1 1 2
  | (h+1,s,r) => branch p r (h+1) s 1

def choice (s : Nat) : Bool := s == 3

def weightType (f j : Nat) : Nat := if f = 5 then 2 else j

def rootStates : List State := (List.range 5).map (fun r => (0,0,r))

def stateOK (S : State) : Bool :=
  decide (S.1 ≤ 3 ∧ S.2.1 < 2^S.1 ∧ S.2.2 < 5)

def indexed (L : List State) (p : State) : Nat :=
  (L.idxOf p)

def denomOK (e : Edge) : Bool :=
  decide (0 < e.2.1 ∧ 40 % e.2.1 = 0 ∧
    ((e.2.2.1 = 2 ∧ e.2.2.2 ≤ 1) ∨ (e.2.2.1 = 5 ∧ e.2.2.2 = 0)))

def scaledLaw (p : Nat → Bool) (s : State) : Nat :=
  ((edges p s).map (fun e => 40/e.2.1)).sum

def outgoing (L : List State) (u V : List Nat) (s : State) : Nat :=
  ((edges choice s).map (fun e =>
    (40/e.2.1) * u[weightType e.2.2.1 e.2.2.2]! * V[indexed L e.1]!)).sum

def incoming (L : List State) (V : List Nat) (s : State) : Nat :=
  (L.map (fun x => V[indexed L x]! *
    (((edges choice x).filter (fun e => e.1 == s)).map (fun e => 40/e.2.1)).sum)).sum

def reward (L : List State) (V : List Nat) (D : Bool) : Nat :=
  (L.map (fun x => V[indexed L x]! *
    ((edges choice x).map (fun e =>
      (40/e.2.1) * (if D then (if e.2.2.1 = 5 then 1 else 0) else e.2.2.2))).sum)).sum

theorem evenNextFive (x : Nat) (h : x%2=0) : (x/2)%5 = (3*(x%5))%5 := by omega

theorem oddNextFive (x : Nat) (h : x%2=1) :
    ((3*x+1)/2)%5 = (9*(x%5)+3)%5 := by omega

theorem divideNextEight (x : Nat) (h : x%5=0) : (x/5)%8 = (5*(x%8))%8 := by omega

theorem divideOdd (x : Nat) (h : x%5=0) (h' : x%2=1) : x/5%2=1 := by omega

theorem evenDouble (x : Nat) (h : x%2=0) : 2*(x/2)=x := by omega

theorem oddDouble (x : Nat) (h : x%2=1) : 2*((3*x+1)/2)=3*x+1 := by omega

theorem divideFive (x : Nat) (h : x%5=0) : 5*(x/5)=x := by omega

theorem conserve {A B C n x y f a b : Nat}
    (hx : C*x = A*n+B) (hy : f*y = a*x+b) :
    (C*f)*y = (a*A)*n + (a*B+b*C) := by
  calc
    (C*f)*y = C*(f*y) := Nat.mul_assoc .. 
    _ = C*(a*x+b) := by rw [hy]
    _ = a*(C*x)+b*C := by
      simp [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    _ = (a*A)*n+(a*B+b*C) := by rw [hx, Nat.mul_add, Nat.mul_assoc]; omega

theorem growthStep {C f N : Nat} (hc : C<N) (hf : f≤5) : f*C<5*N := by
  have h1 := Nat.mul_le_mul_right C hf
  have h2 := Nat.mul_lt_mul_of_pos_left hc (by decide : 0<5)
  omega

theorem modulusBound {C N h : Nat} (hh : 2^h≤8) (hc : C<5*N) :
    5*C*2^h<200*N := by
  have a := Nat.mul_le_mul_left (5*C) hh
  have b := Nat.mul_lt_mul_of_pos_right hc (by decide : 0<40)
  omega

theorem lengthBound {C : Nat} {fs : List Nat} (h : ∀ f ∈ fs, 2≤f) :
    2^fs.length * C ≤ fs.foldl (· * ·) C := by
  induction fs generalizing C with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx : ∀ f ∈ xs, 2 ≤ f := fun f hf => h f (by simp [hf])
    have h1 := ih (C := C*a) hx
    have h2 : 2*C ≤ C*a := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right C ha
    have h3 := Nat.mul_le_mul_left (2^xs.length) h2
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.le_trans h3 h1

theorem twoLiteralUnits (t j : Nat) (h : j ≤ t) : t+j ≤ 2*t := by omega

theorem challengePolicy : (List.range 40).filter
    (fun x => x % 2 == 1 && x % 5 == 0 && choice (x % 8)) = [35] := by decide
def catalogue : List State := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (3, 5, 0), (3, 5, 1), (3, 5, 2), (3, 5, 3), (3, 5, 4), (2, 1, 3), (3, 1, 0), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 1, 4), (3, 3, 0), (3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 3, 4), (2, 0, 2), (2, 0, 1), (2, 0, 0), (2, 0, 4), (1, 0, 0), (2, 2, 2), (2, 2, 1), (2, 2, 0), (2, 2, 4), (2, 1, 2), (2, 1, 1), (2, 1, 0), (2, 1, 4), (1, 0, 1), (1, 0, 3), (1, 0, 2), (1, 1, 1), (1, 1, 3), (1, 1, 0), (1, 1, 2), (1, 0, 4)]
def weight61 : List Nat := [1004229348, 1011342084, 1011989639, 1009393117, 1013289984, 1005554086, 1008548021, 1012441626, 1003388575, 1010495356, 1005508176, 1003156756, 1016711919, 1008915416, 1007627777, 1016061343, 1008915416, 1014103281, 1016061343, 1007758755, 1016711919, 1005142022, 1009022477, 1000000000, 1007082781, 1002112443, 1013278349, 1005508176, 1004224886, 1012629970, 1010678521, 1012629970, 1004355421, 1013278349, 1007265327, 1011153980, 1009210186, 1015418842, 1007632254, 1006346253, 1014769093, 1009856375]
def weight625 : List Nat := [1034769795, 1096014704, 1101645234, 1078676065, 1113280854, 1045914226, 1070804723, 1105156992, 1027218846, 1088016837, 1044924351, 1025853376, 1142735833, 1073365986, 1062629856, 1136895288, 1073365986, 1118909930, 1136895288, 1064079363, 1142735833, 1042430955, 1075872972, 1000000000, 1059186990, 1017236351, 1112456062, 1044924351, 1034472703, 1106770278, 1089261489, 1106770278, 1035883801, 1112456062, 1060398661, 1094417096, 1077443509, 1131630746, 1062935034, 1052303238, 1125846959, 1082978634]
def upper61 : List Nat := [997890901, 1003387460, 995109650]
def upper625 : List Nat := [983024992, 1027186752, 961026672]
def mass : List Nat := [298, 278, 248, 158, 180, 11, 11, 11, 11, 11, 48, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 11, 11, 11, 11, 59, 11, 11, 11, 11, 8, 8, 8, 8, 19, 11, 19, 11, 11, 11, 11, 8]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem fortyTwo : catalogue.length = 42 := by decide

theorem goodStates : catalogue.all stateOK = true := by decide

theorem rootsFirst : catalogue.take 5 = rootStates := by decide

theorem distinctStates : catalogue.Nodup := by decide

theorem closedEdges : catalogue.all (fun s =>
    (edges choice s).all (fun e => catalogue.contains e.1 && denomOK e)) = true := by decide

theorem lawful : catalogue.all (fun s => scaledLaw choice s == 40) = true := by decide

theorem massTotal : mass.sum = 1640 := by decide

theorem stationaryMass : catalogue.all
    (fun s => incoming catalogue mass s == 40*mass[indexed catalogue s]!) = true := by decide

theorem ordinaryMass : reward catalogue mass false = 40*705 := by decide

theorem divisionMass : reward catalogue mass true = 40*150 := by decide

theorem enough61 : catalogue.all (fun s =>
  outgoing catalogue upper61 weight61 s < 40 * 10^9 * weight61[indexed catalogue s]!) = true := by decide

theorem enough625 : catalogue.all (fun s =>
  outgoing catalogue upper625 weight625 s < 40 * 10^9 * weight625[indexed catalogue s]!) = true := by decide

theorem bounds61 : (weight61.all (fun w => decide (10^9≤w))) = true ∧
    (weight61.take 5).sum < 5055000000 := by decide

theorem bounds625 : (weight625.all (fun w => decide (10^9≤w))) = true ∧
    (weight625.take 5).sum < 5425000000 := by decide

#print axioms evenNextFive
#print axioms oddNextFive
#print axioms divideNextEight
#print axioms divideOdd
#print axioms evenDouble
#print axioms oddDouble
#print axioms divideFive
#print axioms conserve
#print axioms growthStep
#print axioms modulusBound
#print axioms lengthBound
#print axioms twoLiteralUnits
#print axioms challengePolicy
#print axioms fortyTwo
#print axioms goodStates
#print axioms rootsFirst
#print axioms distinctStates
#print axioms closedEdges
#print axioms lawful
#print axioms massTotal
#print axioms stationaryMass
#print axioms ordinaryMass
#print axioms divisionMass
#print axioms enough61
#print axioms enough625
#print axioms bounds61
#print axioms bounds625
end OptionalFivePolicy
