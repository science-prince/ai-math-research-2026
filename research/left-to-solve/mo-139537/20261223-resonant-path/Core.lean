import Init

namespace Path3Crossover

def poly (v x : Rat) : Rat :=
  x^3 - 96*x^2 + 1728*x - (1152*x - 41472)*v

def det3 (a b c d e f g h i : Rat) : Rat :=
  a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

theorem characteristic (u x : Rat) :
    det3 x (-24*u) 0 (-24*u) (x-24) (-24*u) 0 (-24*u) (x-72) =
      poly (u^2) x := by
  unfold det3 poly
  grind

theorem residual0 (v : Rat) :
    poly v (-24*v + 16*v^2) =
      v^3 * (41472 + 3072*v - 18432*v^2 + 4096*v^3) := by
  unfold poly
  grind

theorem residual1 (v : Rat) :
    poly v (24 + 12*v - 15*v^2) =
      v^3 * (27648 - 11880*v + 8100*v^2 - 3375*v^3) := by
  unfold poly
  grind

theorem residual3 (v : Rat) :
    poly v (72 + 12*v - v^2) =
      v^4 * (-312 + 36*v - v^2) := by
  unfold poly
  grind

theorem differenceFactor (v x y : Rat) :
    poly v x - poly v y =
      (x-y)*(x^2 + x*y + y^2 - 96*(x+y) + 1728 - 1152*v) := by
  unfold poly
  grind

theorem contrastPolynomial (v : Rat) :
    (24 + 12*v - 15*v^2 - 24) - (72 + 12*v - v^2 - 72) =
      -14*v^2 := by
  grind

theorem traceCoeffs (v : Rat) :
    (-24*v + 16*v^2) + (24 + 12*v - 15*v^2) + (72 + 12*v - v^2) = 96 := by
  grind

def B (k0 k1 k3 : Int) : Int := -24*k0 + 12*k1 + 12*k3
def G (k0 k1 k3 : Int) : Int := 16*k0 - 15*k1 - k3

theorem quadraticKernel (k0 k1 k3 : Int) :
    B k0 k1 k3 = 0 ↔ -2*k0 + k1 + k3 = 0 := by
  unfold B
  omega

theorem characterQuotient {k0 k1 k3 : Int} (h : B k0 k1 k3 = 0) :
    G k0 k1 k3 = -14*(k1-k0) ∧ k3 = 2*k0-k1 := by
  unfold B at h
  unfold G
  omega

theorem noExtraAnnihilator (k0 k1 k3 : Int) :
    B k0 k1 k3 = 0 ∧ G k0 k1 k3 = 0 ↔ k0 = k1 ∧ k1 = k3 := by
  unfold B G
  omega

def projDen (a x y : Rat) : Rat := (a-x)*(a-y)

theorem endpointDenominators :
    projDen 0 1 3 = 3 ∧ projDen 1 0 3 = -2 ∧
    projDen 3 0 1 = 6 := by
  unfold projDen
  grind

theorem adjacentNumerators :
    (0-3 : Rat) = -projDen 0 1 3 ∧
    (1-3 : Rat) = projDen 1 0 3 ∧
    (3-3 : Rat) = 0 ∧
    (0-0 : Rat) = 0 ∧
    2*(1-0 : Rat) = -projDen 1 0 3 ∧
    2*(3-0 : Rat) = projDen 3 0 1 := by
  unfold projDen
  grind

theorem contrastCoeffScaled : ((-15 : Int) - (-1))*12 = -7*24 := by
  decide

def familyP0 (a b z : Rat) : Rat := z*(z-a)*(z-a-b)
def familyS (a b q z : Rat) : Rat := q*((2*a+b)*z-2*a*(a+b))
def familyD (a b z : Rat) : Rat := 3*z^2-2*(2*a+b)*z+a*(a+b)
def familyE (a b z : Rat) : Rat := 3*z-(2*a+b)

theorem familyCharacteristic (a b q v z : Rat) :
    det3 z (-2*a*q*v) 0 (-1) (z-a) (-b*q*v) 0 (-1) (z-a-b) =
      familyP0 a b z - v*(familyS a b q z) := by
  unfold det3 familyP0 familyS
  grind

theorem analyticExpansion (a b q v z w : Rat) :
    familyP0 a b (z+w) - v*familyS a b q (z+w) =
      familyP0 a b z + familyD a b z*w + familyE a b z*w^2 + w^3 -
        v*(familyS a b q z + q*(2*a+b)*w) := by
  unfold familyP0 familyD familyE familyS
  grind

theorem familyRootDerivatives (a b : Rat) :
    familyD a b 0 = a*(a+b) ∧
    familyD a b a = -(a*b) ∧
    familyD a b (a+b) = b*(a+b) := by
  unfold familyD
  grind

theorem familyFirstOrder (a b q : Rat) :
    familyD a b 0*(-2*q) = familyS a b q 0 ∧
    familyD a b a*q = familyS a b q a ∧
    familyD a b (a+b)*q = familyS a b q (a+b) := by
  unfold familyD familyS
  grind

theorem familySecondNumerators (a b q : Rat) :
    q*(2*a+b)*(-2*q) - familyE a b 0*(-2*q)^2 = 2*q^2*(2*a+b) ∧
    q*(2*a+b)*q - familyE a b a*q^2 = q^2*(a+2*b) ∧
    q*(2*a+b)*q - familyE a b (a+b)*q^2 = q^2*(a-b) := by
  unfold familyE
  grind

theorem familyTraceNumerator (a b q : Rat) :
    2*q^2*(2*a+b)*b - q^2*(a+2*b)*(a+b) + q^2*(a-b)*a = 0 := by
  grind

theorem familyGapNumerator (a b q : Rat) :
    -q^2*(a+2*b)*(a+b) - q^2*(a-b)*a =
      -2*q^2*(a^2+a*b+b^2) := by
  grind

end Path3Crossover

#print axioms Path3Crossover.characteristic
#print axioms Path3Crossover.residual0
#print axioms Path3Crossover.residual1
#print axioms Path3Crossover.residual3
#print axioms Path3Crossover.differenceFactor
#print axioms Path3Crossover.contrastPolynomial
#print axioms Path3Crossover.traceCoeffs
#print axioms Path3Crossover.quadraticKernel
#print axioms Path3Crossover.characterQuotient
#print axioms Path3Crossover.noExtraAnnihilator
#print axioms Path3Crossover.endpointDenominators
#print axioms Path3Crossover.adjacentNumerators
#print axioms Path3Crossover.contrastCoeffScaled
#print axioms Path3Crossover.familyCharacteristic
#print axioms Path3Crossover.analyticExpansion
#print axioms Path3Crossover.familyRootDerivatives
#print axioms Path3Crossover.familyFirstOrder
#print axioms Path3Crossover.familySecondNumerators
#print axioms Path3Crossover.familyTraceNumerator
#print axioms Path3Crossover.familyGapNumerator
