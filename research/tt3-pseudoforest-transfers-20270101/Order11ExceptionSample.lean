import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 450000

namespace Order11Audit

def arcIndex (a b : Nat) : Nat :=
  8*a - a*(a-1)/2 + (b-a-1)

def forward (base x y : Nat) (xy : Bool) (a b : Nat) : Bool :=
  if b == 10 then
    if a == 9 then xy else !(y.testBit a)
  else if b == 9 then !(x.testBit a)
  else base.testBit (arcIndex a b)

def arc (base x y : Nat) (xy : Bool) (a b : Nat) : Bool :=
  if a < b then forward base x y xy a b else !(forward base x y xy b a)

abbrev Triple := Nat × Nat × Nat

def legal (base x y : Nat) (xy : Bool) : Triple → Bool
  | (a,b,c) =>
    a < 11 && b < 11 && c < 11 && a != b && a != c && b != c &&
    let u := arc base x y xy a b
    let v := arc base x y xy b c
    let w := arc base x y xy c a
    !(u == v && v == w)

def edgeKey (a b : Nat) : Nat := 11*min a b + max a b

def edges : Triple → List Nat
  | (a,b,c) => [edgeKey a b, edgeKey a c, edgeKey b c]

def isOld : Triple → Bool
  | (a,b,c) => a < 9 && b < 9 && c < 9

def glueAB (glue : Nat) : Triple → Bool
  | (a,b,c) => ([a,b,c].contains 9 && [a,b,c].contains 10) &&
                 [a,b,c].contains glue

def audit (base x y pivot : Nat) (cycle : List Nat) (pack : List Triple) : Bool :=
  let cyclicPairs := cycle.zip (cycle.drop 1 ++ cycle.take 1)
  let cycleKeys := cyclicPairs.map (fun (a,b) => edgeKey a b)
  let oldPack := pack.filter isOld
  let allKeys := pack.flatMap edges
  let oldKeys := oldPack.flatMap edges
  pack.length == 15 && allKeys.eraseDups.length == 45 &&
  pack.all (legal base x y false) && pack.all (legal base x y true) &&
  cycle.length == 9 && cycle.eraseDups.length == 9 && cycle.all (fun v => v < 9) &&
  oldPack.length == 9 && !(cycleKeys.any (fun k => oldKeys.contains k)) &&
  pivot < 9 && x.testBit pivot == y.testBit pivot && pack.any (glueAB pivot)

theorem exception_001 : audit 127959556 464 464 4 [0,1,2,4,5,6,3,7,8] [(0,4,6),(1,4,7),(1,6,8),(1,5,3),(0,2,3),(0,5,7),(2,5,8),(2,6,7),(4,3,8),(0,1,9),(6,3,9),(7,8,9),(1,2,10),(3,7,10),(9,10,4)] = true := by decide
#print axioms exception_001
theorem exception_002 : audit 127959556 464 472 4 [0,1,2,4,5,6,3,7,8] [(0,4,6),(1,4,7),(1,6,8),(1,5,3),(0,2,3),(0,5,7),(2,5,8),(2,6,7),(4,3,8),(0,1,9),(6,3,9),(7,8,9),(1,2,10),(3,7,10),(9,10,4)] = true := by decide
#print axioms exception_002
theorem exception_003 : audit 127959556 472 472 4 [0,1,2,4,5,6,3,7,8] [(0,4,6),(1,4,7),(1,6,8),(1,5,3),(0,2,3),(0,5,7),(2,5,8),(2,6,7),(4,3,8),(0,1,9),(6,3,9),(7,8,9),(1,2,10),(3,7,10),(9,10,4)] = true := by decide
#print axioms exception_003
theorem exception_004 : audit 127959813 464 464 4 [0,1,2,4,5,6,3,7,8] [(0,4,6),(1,4,7),(1,6,8),(1,5,3),(0,2,3),(0,5,7),(2,5,8),(2,6,7),(4,3,8),(0,1,9),(6,3,9),(7,8,9),(1,2,10),(3,7,10),(9,10,4)] = true := by decide
#print axioms exception_004
theorem exception_005 : audit 127959813 464 472 4 [0,1,2,4,5,6,3,7,8] [(0,4,6),(1,4,7),(1,6,8),(1,5,3),(0,2,3),(0,5,7),(2,5,8),(2,6,7),(4,3,8),(0,1,9),(6,3,9),(7,8,9),(1,2,10),(3,7,10),(9,10,4)] = true := by decide
#print axioms exception_005
theorem exception_006 : audit 127959813 472 472 4 [0,1,2,4,5,6,3,7,8] [(0,4,6),(1,4,7),(1,6,8),(1,5,3),(0,2,3),(0,5,7),(2,5,8),(2,6,7),(4,3,8),(0,1,9),(6,3,9),(7,8,9),(1,2,10),(3,7,10),(9,10,4)] = true := by decide
#print axioms exception_006

end Order11Audit
