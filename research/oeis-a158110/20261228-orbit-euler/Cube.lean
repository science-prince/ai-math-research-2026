import Lean

namespace WiderA158110Cube

set_option maxRecDepth 10000

def masks : List Nat := List.range 256
def shifts : List Nat := [0,1,2,3,4,5,6,7]

/-- Translation by a vector in (Z/2)^3, encoded as three bits. -/
def translate (b t : Nat) : Nat :=
  let x := if t.testBit 0 then ((b &&& 0x55) <<< 1) ||| ((b &&& 0xaa) >>> 1) else b
  let y := if t.testBit 1 then ((x &&& 0x33) <<< 2) ||| ((x &&& 0xcc) >>> 2) else x
  if t.testBit 2 then ((y &&& 0x0f) <<< 4) ||| ((y &&& 0xf0) >>> 4) else y

def act {m : Nat} (f : Fin (2^m) → Bool) (t : Fin (2^m)) : Fin (2^m) → Bool :=
  fun i => f ⟨i.val ^^^ t.val, Nat.xor_lt_two_pow i.isLt t.isLt⟩

theorem act_comp {m : Nat} (f : Fin (2^m) → Bool) (s t : Fin (2^m)) :
    act (act f s) t = act f ⟨t.val ^^^ s.val, Nat.xor_lt_two_pow t.isLt s.isLt⟩ := by
  funext i
  exact congrArg f (Fin.ext (Nat.xor_assoc i.val t.val s.val))

theorem packingAgrees :
    masks.all (fun b => (shifts.all (fun t => shifts.all (fun i =>
      (translate b t).testBit i == b.testBit (i ^^^ t))))) = true := by decide +kernel

def orbit (b : Nat) : List Nat := (shifts.map (translate b)).eraseDups

def orbitSize (b : Nat) : Nat := (orbit b).length

def periodTwo (b : Nat) : Bool := !(b == 0 || b == 255)

def representative (b : Nat) : Nat := (orbit b).foldl Nat.min b

def representatives (k : Nat) : List Nat :=
  ((masks.filter (fun b => orbitSize b == k)).map representative).eraseDups

theorem identityAndClosure :
    masks.all (fun b => (translate b 0 == b) &&
      shifts.all (fun t => translate b t < 256)) = true := by decide +kernel

theorem primitiveNonconstant :
    masks.all (fun b => periodTwo b == decide (1 < orbitSize b)) = true := by decide +kernel

theorem maskCounts :
    (masks.map orbitSize).count 1 = 2 ∧
    (masks.map orbitSize).count 2 = 14 ∧
    (masks.map orbitSize).count 4 = 56 ∧
    (masks.map orbitSize).count 8 = 184 := by decide +kernel

theorem orbitCounts :
    (representatives 1).length = 2 ∧ (representatives 2).length = 7 ∧
    (representatives 4).length = 14 ∧ (representatives 8).length = 23 := by decide +kernel

theorem primitiveCount : (masks.filter periodTwo).length = 254 := by decide +kernel

theorem eulerWeights :
    (2^((1:Nat)^3) : Nat) = 2 ∧
    ((2^((2:Nat)^3) - 2) / 2 : Nat) = 127 ∧
    ((2^((3:Nat)^3) - 2) / 3 : Nat) = 44739242 := by decide +kernel

theorem weightedOrbits :
    (representatives 2).length + 2*(representatives 4).length +
      4*(representatives 8).length = 127 := by decide +kernel

theorem rationalCoefficientTwo :
    (256 : Rat) / 2 + ((2 : Rat) * 2) / 2 = 130 := by decide +kernel

theorem eulerCoefficients :
    (3 : Nat) + 127 = 130 ∧ 4 + 2*127 + 44739242 = 44739500 := by decide +kernel

end WiderA158110Cube

#print axioms WiderA158110Cube.identityAndClosure
#print axioms WiderA158110Cube.act_comp
#print axioms WiderA158110Cube.packingAgrees
#print axioms WiderA158110Cube.primitiveNonconstant
#print axioms WiderA158110Cube.maskCounts
#print axioms WiderA158110Cube.orbitCounts
#print axioms WiderA158110Cube.primitiveCount
#print axioms WiderA158110Cube.eulerWeights
#print axioms WiderA158110Cube.weightedOrbits
#print axioms WiderA158110Cube.rationalCoefficientTwo
#print axioms WiderA158110Cube.eulerCoefficients
