import Std
namespace CycleSixRank

def labels : List Nat := List.range 6
def next (j : Nat) : Nat := (j+1)%6
def edgeOn (m j : Nat) : Bool := (m &&& (2^j)) != 0
def vertexOn (j v : Nat) : Bool := j == v || next j == v
def dis (i j : Nat) : Bool := !(vertexOn i j || vertexOn i (next j))
def chosen (m : Nat) : List Nat := labels.filter (edgeOn m)
def wedges (m : Nat) : List Nat :=
  labels.filter fun i => edgeOn m i && edgeOn m (next i)
def matching2 (m : Nat) : Nat :=
  ((chosen m).flatMap fun i => (chosen m).filter fun j => i<j && dis i j).length
def matching3 (m : Nat) : Nat :=
  ((chosen m).flatMap fun i => ((chosen m).filter fun j => i<j && dis i j)
    |>.flatMap fun j => (chosen m).filter fun k => j<k && dis i k && dis j k).length
def clear (m : Nat) : Nat :=
  (labels.filter fun v => (chosen m).all fun i => vertexOn i v).length
def residue (m : Nat) : Int :=
  (if m == 0 then 36 else 0) - (clear m : Int) - 30 + 32*(chosen m).length
    -34*matching2 m+36*matching3 m
def wedgeRhs (m i : Nat) : Int :=
  let present :=  fun a => edgeOn m ((i+a)%6)
  48 - (if present 2 && present 5 then 52 else 0) -
    (if present 3 then 54 else 0) - (if present 4 then 54 else 0)
def checkMask (m : Nat) : Bool :=
  if (wedges m).isEmpty then decide (residue m = 0)
  else (wedges m).all fun i => decide (3*residue m ≥ ((wedges m).length : Int)*wedgeRhs m i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem allMasks : (List.range 64).all checkMask = true := by decide +kernel

def rot (m t : Nat) : Nat :=
  ((labels.filter (edgeOn m)).map fun j => 2^((j+t)%6)).sum
def missingCover (m : Nat) : Bool :=
  labels.all fun i => !(edgeOn m i && edgeOn m (next i))
def prototypes : List Nat := [0,1,5,9,21]
def coverCheck (m : Nat) : Bool :=
  !missingCover m || prototypes.any fun v => labels.any fun t => m == rot v t
set_option maxRecDepth 10000 in
theorem everyTightShape : (List.range 64).all coverCheck = true := by decide +kernel

def f (a b c d e f : Rat) : Rat :=
  480-128*(a+b+c+d+e+f)+34*(a*c+a*d+a*e+b*d+b*e+b*f+c*e+c*f+d*f)
    -9*(a*c*e+b*d*f)
def slope (u v w : Rat) : Rat := -128+34*(u+v+w)-9*u*w

theorem increaseIdentity (a a' b c d e z : Rat) :
    f a' b c d e z-f a b c d e z=(a'-a)*slope c d e := by
  unfold f slope
  grind

theorem slopeComparison (u v w : Rat)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (hw : w ≤ 2)
    (huv : u+v ≤ 2) (hwv : w+v ≤ 2) :
    slope u v w ≤ -24 := by
  have h1 := Rat.mul_nonneg (show 0 ≤ 2-v-u by grind)
    (show 0 ≤ 34-9*w by grind)
  have h2 := Rat.mul_nonneg (show 0 ≤ 2-v-w by grind)
    (show 0 ≤ 34-9*(2-v) by grind)
  have h3 := Rat.mul_nonneg hv hv
  unfold slope
  grind

theorem twoBlocksIdentity (a b : Rat) :
    let z := 2-a-b
    let y := a-b
    4*f a (2-a) a b (2-b) b =
      140*z + 52*z^2 - 9*z^3 + (48+9*z)*y^2 := by
  dsimp [f]
  grind

theorem blocksPositive (z y : Rat) (h : 0 ≤ z) (h' : z ≤ 2) :
    0 ≤ 140*z+52*z^2-9*z^3+(48+9*z)*y^2 ∧
    (140*z+52*z^2-9*z^3+(48+9*z)*y^2=0 → z=0 ∧ y=0) := by
  have h1 := Rat.mul_nonneg h h
  have hy : 0 ≤ y^2 := by
    by_cases hp : 0 ≤ y
    · have hh := Rat.mul_nonneg hp hp
      grind
    · have hh := Rat.mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ -y by grind)
      grind
  have hy' := Rat.mul_nonneg (show 0 ≤ 48+9*z by grind) hy
  have h3 := Rat.mul_nonneg h1 (show 0 ≤ 52-9*z by grind)
  have h4 := Rat.mul_nonneg h hy
  constructor
  · grind
  · intro he
    have hz : z = 0 := by grind
    subst z
    grind

theorem wedgeConditional (x y c : Rat)
    (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ 1/2) (hya : y ≤ 1/2) (hc : c ≤ 1/2) :
    8/3 ≤ 16-(52/3)*x*y-18*c := by
  have h1 := Rat.mul_nonneg (show 0 ≤ (1/2:Rat)-x by grind) hy
  grind

theorem cubeBound (x : Rat) (h : 0 ≤ x) :
    x^2*(1-x) ≤ 4/27 := by
  have hn : 0 ≤ (x-2/3)^2 := by
    by_cases hp : 0 ≤ x-2/3
    · have hh := Rat.mul_nonneg hp hp
      grind
    · have hh := Rat.mul_nonneg (show 0 ≤ 2/3-x by grind) (show 0 ≤ 2/3-x by grind)
      grind
  have eq : 4/27-x^2*(1-x) = (x-2/3)^2*(x+1/3) := by grind
  have q := Rat.mul_nonneg hn (show 0 ≤ x+1/3 by grind)
  grind

theorem perPair (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    a*b*(1-a-b) ≤ 1/27 := by
  have hn : 0 ≤ (a-b)^2 := by
    by_cases hp : 0 ≤ a-b
    · have hh := Rat.mul_nonneg hp hp
      grind
    · have hh := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b-a by grind)
      grind
  have p := Rat.mul_nonneg hn (show 0 ≤ 1-a-b by grind)
  have bound := cubeBound (a+b) (show 0 ≤ a+b by grind)
  grind

theorem triangleMargin : (0:Rat) < 5/8-6*(5/54) ∧ 5/8-6*(5/54) = 5/72 := by decide +kernel

def compositions : List (List Nat) :=
  [ [1,1,1,1,1,1], [2,1,1,1,1], [2,2,1,1], [2,2,2],
    [3,1,1,1], [3,2,1], [3,3], [4,1,1], [4,2] ]
theorem disconnectedMargins :
  compositions.all (fun a => decide ((a.map fun x => x*x).sum ≤ 20)) = true := by decide

#print axioms allMasks
#print axioms everyTightShape
#print axioms increaseIdentity
#print axioms slopeComparison
#print axioms twoBlocksIdentity
#print axioms blocksPositive
#print axioms wedgeConditional
#print axioms cubeBound
#print axioms perPair
#print axioms triangleMargin
#print axioms disconnectedMargins
end CycleSixRank
