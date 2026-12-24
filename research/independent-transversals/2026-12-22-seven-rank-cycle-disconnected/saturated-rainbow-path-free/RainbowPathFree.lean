import Std

namespace RainbowPathFree

def intercept (a : Rat) : Rat := 7/8+(41/8)*a
def cutoff (a : Rat) : Rat := 15/4-(3/4)*a
def r (m : Nat) : Rat := 1/((m : Rat)-1)
def a (m : Nat) : Rat := ((m : Rat)-3)*r m
def cap (m : Nat) : Rat := r m / (3*((m : Rat)-3))
def check (m : Nat) : Bool := decide
  (0 ≤ cap m ∧ 0 < cutoff (a m) ∧ intercept (a m) ≤ (4/3)*cutoff (a m) ∧
     cap m*intercept (a m)^2 ≤ 4*cutoff (a m)*(1/16))
theorem finiteGates : ([4,5,6,7] : List Nat).all check = true := by decide +kernel
theorem quadraticGate (z C D w : Rat) (hD : 0<D)
    (h : w*C^2 ≤ 4*D*(1/16)) (hw : 0≤w) :
    w*z*(C-D*z)≤1/16 := by
  let x := C-2*D*z
  have hx : 0≤x^2 := by
    by_cases p : 0≤x
    · have hs := Rat.mul_nonneg p p
      grind
    · have q : 0≤-x := by grind
      have hs := Rat.mul_nonneg q q
      grind
  have h1 := Rat.mul_nonneg hw hx
  by_cases hf : w*z*(C-D*z)≤1/16
  · exact hf
  · have h2 := Rat.mul_pos (show 0<4*D by grind) (show 0<w*z*(C-D*z)-1/16 by grind)
    dsimp [x] at h1
    grind
theorem smallCutGuard (z : Rat) (h : 0≤z) (hz : z≤7/30) :
    7/16+(1/16) < (1-z/2)^2*(1+z/2) := by
  have h1:=Rat.mul_nonneg (show 0≤1-z/2-53/60 by grind) (show 0≤1-z/2+53/60 by grind)
  have h2:=Rat.mul_nonneg (show 0≤z/2 by grind) (show 0≤(1-z/2)^2 by grind)
  grind
theorem mediumCutGuard (z : Rat) (h : 0≤z) (hz : z≤4/3) :
    1/16 < (1-z/2)^2*(1+z/2) := by
  have h1:=Rat.mul_nonneg (show 0≤1-z/2-1/3 by grind) (show 0≤1-z/2+1/3 by grind)
  have h2:=Rat.mul_nonneg (show 0≤z/2 by grind) (show 0≤(1-z/2)^2 by grind)
  grind
theorem chargeAssembly (z x : Rat) :
    26*2-(61/12)*(9/2-(3/2)*x)-(15/4)*2*(4-z/2)-(3/2)*x*(17/2+z/2)
    = -intercept x + cutoff x*z := by unfold intercept cutoff; grind
#print axioms finiteGates
#print axioms quadraticGate
#print axioms smallCutGuard
#print axioms mediumCutGuard
#print axioms chargeAssembly
end RainbowPathFree
