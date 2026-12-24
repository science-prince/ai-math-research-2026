import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-! Exact auxiliary integer/rational algebra for A081053.
No assertion about PNT, probability limits, or the original existential target. -/
namespace PrimeSquareLaw

def fnum (p roots : Int) : Int := (p - 1) - p * roots
def denom (p : Int) : Int := (p - 1)^2
def dnum (p roots : Int) : Int := p * (p - 1 - roots)

theorem incrementIdentity (p roots : Int) :
    dnum p roots = denom p + fnum p roots := by
  unfold dnum denom fnum
  grind

theorem nonsquareNumerator (p : Int) :
    fnum p 0 = p-1 ∧ dnum p 0 = p*(p-1) := by
  simp [fnum,dnum]

theorem squareNumerator (p : Int) :
    fnum p 2 = -(p+1) ∧ dnum p 2 = p*(p-3) := by
  unfold fnum dnum
  grind

theorem meanZeroCleared (p : Int) :
    (p+1)*(p-1)+(p-1)*(-(p+1)) = 0 := by grind

theorem varianceCleared (p : Int) :
    (p+1)*(p-1)^2+(p-1)*(p+1)^2 = 2*p*(p+1)*(p-1) := by grind

theorem characterRootBridge (p chi z : Int) :
    fnum p (1+chi-z) = -1 + p*(z-chi) := by
  unfold fnum
  grind

theorem covarianceCleared (p a b u : Int) :
    p - p*a - p*b + p^2*u =
      p*(1-a-b+p*u) := by grind

theorem shiftedCovarianceCleared (p a b : Int) :
    1-1-1+p*(-1-a-b) = -(p+1+p*a+p*b) := by grind

theorem negativeOneSameSquare (p : Int) :
    -(p+1+p+p) = -(3*p+1) := by grind

theorem negativeOneOpposite (p : Int) :
    -(p+1+p-p) = -(p+1) := by grind

theorem negativeOneNonsquare (p : Int) :
    -(p+1-p-p) = p-1 := by grind

theorem extremaProduct (p : Int) :
    p^2*(p-3) = (p-1)^3-(3*p-1) := by grind

theorem oddSquareOne (q : Nat) (h : q % 2 = 1) : (q*q)%2 = 1 := by
  rw [Nat.mul_mod, h]

theorem nonmultipleSquareThree (q : Nat) (h : q % 3 ≠ 0) : (q*q)%3 = 1 := by
  have hh : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hh with hh|hh <;> rw [hh] <;> decide

theorem oddPairEven (p q : Nat) (hp : p%2=1) (hq : q%2=1) :
    (p+q*q)%2 = 0 := by
  rw [Nat.add_mod, hp, oddSquareOne q hq]

theorem exceptionalClassThree (p q : Nat) (hp : p%3≠0) (hq : q%3≠0) :
    (p+q*q)%3 ≠ 1 := by
  rw [Nat.add_mod, nonmultipleSquareThree q hq]
  omega

def sm (xs : List Int) : Int := xs.sum
def productRows (xs ys : List Int) : List Int :=
  xs.flatMap (fun x => ys.map (fun y => x*y))

theorem sumScaled (a : Int) (ys : List Int) :
    sm (ys.map (fun y => a*y)) = a*sm ys := by
  induction ys with
  | nil => simp [sm]
  | cons y ys ih =>
    simp only [List.map_cons, sm, List.sum_cons] at ih ⊢
    rw [ih]
    grind

theorem sumAppended (xs ys : List Int) :
    sm (xs++ys) = sm xs + sm ys := by simp [sm, List.sum_append]

theorem independentGrid (xs ys : List Int) :
    sm (productRows xs ys) = sm xs * sm ys := by
  induction xs with
  | nil => simp [productRows, sm]
  | cons x xs ih =>
    rw [show productRows (x::xs) ys = ys.map (fun y => x*y) ++ productRows xs ys by rfl]
    rw [sumAppended, sumScaled, ih]
    simp only [sm, List.sum_cons]
    grind

theorem singletonCenterCancels (xs ys : List Int) (h : sm xs = 0) :
    sm (productRows xs ys) = 0 := by rw [independentGrid, h, Int.zero_mul]

def roots (p n : Nat) : Int :=
  Int.ofNat (((List.range p).filter (fun q => q != 0 && (q*q)%p == n%p)).length)

def char (p n : Nat) : Int :=
  if n%p = 0 then 0 else if roots p n = 2 then 1 else -1

def lc (p n : Nat) : Int := fnum (Int.ofNat p) (roots p n)
def natDnum (p n : Nat) : Int := dnum (Int.ofNat p) (roots p n)

def shiftSum (p h : Nat) : Int :=
  ((List.range p).map (fun n => lc p n * lc p (n+h))).sum

def shiftFormula (p h : Nat) : Int :=
  let z : Int := Int.ofNat p
  if h%p = 0 then z*(z+1)*(z-1) else -z*(z+1+z*char p h+z*char p (p-h%p))

def allShifts (p : Nat) : Bool :=
  (List.range p).all (fun h => shiftSum p h == shiftFormula p h)

theorem exactShift5 : allShifts 5 = true := by decide
theorem exactShift7 : allShifts 7 = true := by decide
theorem exactShift11 : allShifts 11 = true := by decide
theorem exactShift13 : allShifts 13 = true := by decide
theorem exactShift17 : allShifts 17 = true := by decide
theorem exactShift19 : allShifts 19 = true := by decide
theorem exactShift23 : allShifts 23 = true := by decide

theorem obstructionsExactlyModSix :
    ((List.range 6).filter (fun n => natDnum 2 n > 0 && natDnum 3 n > 0)) = [0,2] := by decide

theorem lagSixFiveFactor : (5*256 + shiftSum 5 6)*16 = (5*256)*15 := by decide
theorem lagThirtyFiveFactor : (5*256 + shiftSum 5 30)*32 = (5*256)*35 := by decide

theorem tailUpperProof : (15:Int)*54 < 16*53 := by decide
theorem tailLowerProof : (35:Int)*101 > 32*108 := by decide
theorem integrationComparison : (3:Int)*(6+18)+4*(1+2)=7*12 := by decide
theorem positiveTailBound : (1:Int)+3 = 4 := by decide

end PrimeSquareLaw

#print axioms PrimeSquareLaw.incrementIdentity
#print axioms PrimeSquareLaw.nonsquareNumerator
#print axioms PrimeSquareLaw.squareNumerator
#print axioms PrimeSquareLaw.meanZeroCleared
#print axioms PrimeSquareLaw.varianceCleared
#print axioms PrimeSquareLaw.characterRootBridge
#print axioms PrimeSquareLaw.covarianceCleared
#print axioms PrimeSquareLaw.shiftedCovarianceCleared
#print axioms PrimeSquareLaw.negativeOneSameSquare
#print axioms PrimeSquareLaw.negativeOneOpposite
#print axioms PrimeSquareLaw.negativeOneNonsquare
#print axioms PrimeSquareLaw.extremaProduct
#print axioms PrimeSquareLaw.oddSquareOne
#print axioms PrimeSquareLaw.nonmultipleSquareThree
#print axioms PrimeSquareLaw.oddPairEven
#print axioms PrimeSquareLaw.exceptionalClassThree
#print axioms PrimeSquareLaw.sumScaled
#print axioms PrimeSquareLaw.sumAppended
#print axioms PrimeSquareLaw.independentGrid
#print axioms PrimeSquareLaw.singletonCenterCancels
#print axioms PrimeSquareLaw.exactShift5
#print axioms PrimeSquareLaw.exactShift7
#print axioms PrimeSquareLaw.exactShift11
#print axioms PrimeSquareLaw.exactShift13
#print axioms PrimeSquareLaw.exactShift17
#print axioms PrimeSquareLaw.exactShift19
#print axioms PrimeSquareLaw.exactShift23
#print axioms PrimeSquareLaw.obstructionsExactlyModSix
#print axioms PrimeSquareLaw.lagSixFiveFactor
#print axioms PrimeSquareLaw.lagThirtyFiveFactor
#print axioms PrimeSquareLaw.tailUpperProof
#print axioms PrimeSquareLaw.tailLowerProof
#print axioms PrimeSquareLaw.integrationComparison
#print axioms PrimeSquareLaw.positiveTailBound
