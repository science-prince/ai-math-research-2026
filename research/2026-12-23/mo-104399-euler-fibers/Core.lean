import Lean
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace EulerFibers

def coeff (a : Int) : Nat → Int
  | 0 => -1
  | n + 1 => -(a + (↑n + 1)) * coeff a n

def poly (a x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => poly a x n + coeff a n * x ^ (n + 1)

def deriv1 (a x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => deriv1 a x n + (↑n + 1) * coeff a n * x ^ n

def deriv2Scaled (a x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => deriv2Scaled a x n + ↑n * (↑n + 1) * coeff a n * x ^ n

theorem seriesODE (a x : Int) (n : Nat) :
    x^2 * deriv1 a x n + (1 + a*x)*poly a x n + x =
      -(coeff a n) * x^(n+1) := by
  induction n with
  | zero => simp [poly, deriv1, coeff, Int.pow_one]
  | succ n ih =>
    simp only [deriv1, poly, coeff, Int.pow_succ]
    rw [Int.pow_succ] at ih
    grind

theorem derivativeODE (a x : Int) (n : Nat) :
    x * deriv2Scaled a x n + (1 + (a+2)*x)*deriv1 a x n + a*poly a x n + 1 =
      -(↑n+1) * coeff a n * x^n := by
  induction n with
  | zero => simp [poly, deriv1, deriv2Scaled, coeff]
  | succ n ih =>
    rw [deriv2Scaled, deriv1, poly, coeff]
    simp only [Int.natCast_succ, Int.pow_succ] at *
    generalize hx : x^n = z at *
    grind (splits := 0)


def stretch (a : Int) (s : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => stretch a s k * -(a + (↑(s+k) + 1))

theorem coeffAppend (a : Int) (s k : Nat) :
    coeff a (s+k) = coeff a s * stretch a s k := by
  induction k with
  | zero => simp [stretch]
  | succ k ih =>
    rw [Nat.add_succ, coeff, ih, stretch]
    grind (splits := 0)

theorem stretchFactor (a : Int) (s j k : Nat) (hj : j < k) :
    -(a + (↑(s+j) + 1)) ∣ stretch a s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [stretch]
    by_cases h : j < k
    · obtain ⟨u, hu⟩ := ih h
      refine ⟨u * -(a + (↑(s+k) + 1)), ?_⟩
      rw [hu, Int.mul_assoc]
    · have he : j=k := by omega
      subst j
      exact Int.dvd_mul_left _ _

theorem stretchBlock (a : Int) (s p : Nat) (hp : 0 < p) :
    (↑p : Int) ∣ stretch a s p := by
  let b : Int := a + ↑s
  let r : Int := b % ↑p
  let i : Nat := (↑p - r - 1).toNat
  have hr0 : 0 ≤ r := Int.emod_nonneg b (by omega)
  have hrp : r < (↑p : Int) := Int.emod_lt_of_pos b (by omega)
  have hi : i < p := by dsimp [i]; omega
  have hr : ↑i = (↑p : Int)-r-1 := by dsimp [i]; omega
  have hdiv : (↑p : Int) ∣ -(a + (↑(s+i) + 1)) := by
    refine ⟨-(b / ↑p + 1), ?_⟩
    have h : r + (↑p : Int) * (b / ↑p) = b := Int.emod_add_mul_ediv b ↑p
    rw [Int.natCast_add, hr]
    have hb : b = a + ↑s := rfl
    grind (splits := 0)
  exact Int.dvd_trans hdiv (stretchFactor a s i p hi)

theorem coefficientBlockPow (a : Int) (p k : Nat) (hp : 0 < p) :
    (↑p : Int)^k ∣ coeff a (p*k) := by
  induction k with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, coeffAppend, Int.pow_succ]
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := stretchBlock a (p*k) p hp
    exact ⟨u*v, by rw [hu, hv]; grind (splits := 0)⟩

theorem coefficientTailPow (a : Int) (p k n : Nat) (hp : 0 < p) (hn : p*k ≤ n) :
    (↑p : Int)^k ∣ coeff a n := by
  have h : p*k + (n-p*k) = n := by omega
  rw [← h, coeffAppend]
  obtain ⟨u, hu⟩ := coefficientBlockPow a p k hp
  exact ⟨u * stretch a (p*k) (n-p*k), by rw [hu, Int.mul_assoc]⟩

theorem polyStable (a x : Int) (p k t : Nat) (hp : 0 < p) :
    (↑p : Int)^k ∣ poly a x (p*k+t) - poly a x (p*k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, poly]
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := coefficientTailPow a p k (p*k+t) hp (by omega)
    refine ⟨u + v * x^(p*k+t+1), ?_⟩
    rw [hv]
    grind (splits := 0)

theorem derivStable (a x : Int) (p k t : Nat) (hp : 0 < p) :
    (↑p : Int)^k ∣ deriv1 a x (p*k+t) - deriv1 a x (p*k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, deriv1]
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := coefficientTailPow a p k (p*k+t) hp (by omega)
    refine ⟨u + (↑(p*k+t) + 1) * v * x^(p*k+t), ?_⟩
    rw [hv]
    grind (splits := 0)

theorem powTaylor (x y : Int) (n : Nat) : ∃ u : Int,
    (x+y)^(n+1)=x^(n+1)+(↑n+1)*x^n*y+y^2*u := by
  induction n with
  | zero => exact ⟨0, by simp [Int.pow_one, Int.pow_zero]⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨(↑n+1)*x^n+(x+y)*u, ?_⟩
    rw [Int.pow_succ (x+y) (n+1), hu]
    simp only [Int.natCast_succ, Int.pow_succ]
    generalize hx : x^n = z at *
    grind (splits := 0)

theorem polyTaylor (a x y : Int) (n : Nat) : ∃ u : Int,
    poly a (x+y) n = poly a x n + y*deriv1 a x n + y^2*u := by
  induction n with
  | zero => exact ⟨0, by simp [poly, deriv1]⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := powTaylor x y n
    refine ⟨u + coeff a n*v, ?_⟩
    simp only [poly, deriv1]
    rw [hu, hv]
    simp only [Int.pow_succ]
    generalize hx : x^n = z at *
    grind (splits := 0)

theorem digitTaylor (a x m t : Int) (n : Nat) :
    m^2 ∣ poly a (x+m*t) n - poly a x n - m*t*deriv1 a x n := by
  obtain ⟨u, hu⟩ := polyTaylor a x (m*t) n
  refine ⟨t^2*u, ?_⟩
  rw [hu]
  grind (splits := 0)


theorem firstODERemainder (a x : Int) (p k : Nat) (hp : 0 < p) :
    (↑p : Int)^k ∣ x^2 * deriv1 a x (p*k) +
      (1+a*x) * poly a x (p*k) + x := by
  rw [seriesODE]
  obtain ⟨u, hu⟩ := coefficientBlockPow a p k hp
  refine ⟨-u * x^(p*k+1), ?_⟩
  rw [hu]
  grind (splits := 0)

theorem secondODERemainder (a x : Int) (p k : Nat) (hp : 0 < p) :
    (↑p : Int)^k ∣ x * deriv2Scaled a x (p*k) +
      (1+(a+2)*x) * deriv1 a x (p*k) + a*poly a x (p*k) + 1 := by
  rw [derivativeODE]
  obtain ⟨u, hu⟩ := coefficientBlockPow a p k hp
  refine ⟨-(↑(p*k)+1)*u*x^(p*k), ?_⟩
  rw [hu]
  grind (splits := 0)

theorem criticalSecondUnit (m a x v d e : Int) (hd : m ∣ d)
    (h1 : m ∣ x^2*d+(1+a*x)*v+x)
    (h2 : m ∣ x*e+(1+(a+2)*x)*d+a*v+1) :
    m ∣ (1+a*x)*x*e+1 := by
  obtain ⟨w, hw⟩ := hd
  obtain ⟨u, hu⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨(1+a*x)*t - a*u + (a*x^2-(1+a*x)*(1+(a+2)*x))*w, ?_⟩
  rw [hw] at hu ht
  grind (splits := 0)

theorem criticalValueSeparated (m a x y u v : Int)
    (hx : m ∣ (1+a*x)*u+x) (hy : m ∣ (1+a*y)*v+y)
    (huv : m ∣ u-v) : m ∣ x-y := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  obtain ⟨t, ht⟩ := huv
  refine ⟨(1+a*y)*r-(1+a*x)*s-(1+a*x)*(1+a*y)*t, ?_⟩
  grind (splits := 0)

theorem criticalInputUnit (m a x u : Int)
    (hx : m ∣ (1+a*x)*u+x) : m ∣ (1+a*x)*(1+a*u)-1 := by
  obtain ⟨t, ht⟩ := hx
  exact ⟨a*t, by grind (splits := 0)⟩

theorem evenDerivativeNeverCritical (a x : Int) (t : Nat) :
    (2 : Int) ∣ deriv1 a x (2+t)+1 := by
  have h := derivStable a x 2 1 t (by decide)
  change (2 : Int) ∣ deriv1 a x (2+t) - deriv1 a x 2 at h
  obtain ⟨u, hu⟩ := h
  have hs : deriv1 a x 2 = -1+2*(a+1)*x := by
    simp [deriv1, coeff, Int.pow_one]
  rw [hs] at hu
  exact ⟨u+(a+1)*x, by grind (splits := 0)⟩

theorem integerSquareParity (x : Int) : (2:Int) ∣ x*x-x := by
  let q := x/2
  let r := x%2
  have he : r+2*q=x := Int.emod_add_mul_ediv x 2
  have hr : r=0 ∨ r=1 := by dsimp [r]; omega
  refine ⟨2*q*q+2*q*r-q, ?_⟩
  rcases hr with hh|hh
  · rw [←he,hh]; grind (splits := 0)
  · rw [←he,hh]; grind (splits := 0)

theorem evenPolynomialValue (a x : Int) (t : Nat) :
    (2 : Int) ∣ poly a x (2+t)-a*x := by
  have h := polyStable a x 2 1 t (by decide)
  change (2 : Int) ∣ poly a x (2+t) - poly a x 2 at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := integerSquareParity x
  have hs : poly a x 2 = -x+(a+1)*x*x := by
    simp [poly, coeff, Int.pow_succ]; grind (splits := 0)
  rw [hs] at hu
  exact ⟨u+(a+1)*v, by grind (splits := 0)⟩

theorem squareDifference (x y : Int) : x^2-y^2 = (x-y)*(x+y) := by
  grind (splits := 0)

theorem sumDiffLinear (x y : Int) :
    (x-y)+(x+y)=2*x ∧ (x+y)-(x-y)=2*y := by
  omega

-- Integer recurrence resulting from counting the two independent valuations.
def collisionProducts (p : Int) : Nat → Int
  | 0 => 1
  | m+1 => p * collisionProducts p m + (p-1)*p^m

theorem collisionClosed (p : Int) (m : Nat) :
    collisionProducts p (m+1)=p^m*(p+(↑m+1)*(p-1)) := by
  induction m with
  | zero => simp [collisionProducts, Int.pow_zero]
  | succ m ih =>
    rw [collisionProducts, ih]
    simp only [Int.natCast_succ, Int.pow_succ]
    generalize hy : p^m = z at *
    grind (splits := 0)


def eval (x : Int) : List Int → Int
  | [] => 0
  | a :: as => a+x*eval x as

def evalD (x : Int) : List Int → Int
  | [] => 0
  | _ :: as => eval x as + x*evalD x as

theorem evalTaylor (x h : Int) (a : List Int) :
    ∃ q : Int, eval (x+h) a = eval x a + h*evalD x a + h^2*q := by
  induction a with
  | nil => exact ⟨0, by simp [eval, evalD]⟩
  | cons b bs ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨evalD x bs+(x+h)*q, ?_⟩
    simp only [eval, evalD]
    rw [hq]
    grind (splits := 0)

theorem normalDigitCorrection (a v : List Int) (x m u : Int) :
    m^2 ∣ eval (x+m*u) a + m*eval (x+m*u) v -
      eval x a - m*(u*evalD x a+eval x v) := by
  obtain ⟨q,hq⟩ := evalTaylor x (m*u) a
  obtain ⟨r,hr⟩ := evalTaylor x (m*u) v
  refine ⟨u^2*q+u*evalD x v+m*u^2*r, ?_⟩
  rw [hq,hr]
  grind (splits := 0)

theorem squareMorseAbsorb (b c h u : Int) :
    b+c*(h*u)^2=b+c*h^2*u^2 := by
  grind (splits := 0)

theorem shiftQuadratic (x b : Int) :
    4*(b-x-x^2)=4*b+1-(2*x+1)^2 := by
  grind (splits := 0)

theorem binaryPaired (x : Int) :
    (1-x)^2-(1-x)=x^2-x := by
  grind (splits := 0)

theorem fixedEulerTwo : (1+poly 1 1 6) % 8 = 4 := by decide
theorem fixedEulerFive : (1+poly 1 1 10) % 25 = 20 := by decide

end EulerFibers




#print axioms EulerFibers.seriesODE
#print axioms EulerFibers.derivativeODE
#print axioms EulerFibers.coeffAppend
#print axioms EulerFibers.stretchFactor
#print axioms EulerFibers.stretchBlock
#print axioms EulerFibers.coefficientBlockPow
#print axioms EulerFibers.coefficientTailPow
#print axioms EulerFibers.polyStable
#print axioms EulerFibers.derivStable
#print axioms EulerFibers.powTaylor
#print axioms EulerFibers.polyTaylor
#print axioms EulerFibers.digitTaylor
#print axioms EulerFibers.firstODERemainder
#print axioms EulerFibers.secondODERemainder
#print axioms EulerFibers.criticalSecondUnit
#print axioms EulerFibers.criticalValueSeparated
#print axioms EulerFibers.criticalInputUnit
#print axioms EulerFibers.evenDerivativeNeverCritical
#print axioms EulerFibers.integerSquareParity
#print axioms EulerFibers.evenPolynomialValue
#print axioms EulerFibers.squareDifference
#print axioms EulerFibers.sumDiffLinear
#print axioms EulerFibers.collisionClosed
#print axioms EulerFibers.evalTaylor
#print axioms EulerFibers.normalDigitCorrection
#print axioms EulerFibers.squareMorseAbsorb
#print axioms EulerFibers.shiftQuadratic
#print axioms EulerFibers.binaryPaired
#print axioms EulerFibers.fixedEulerTwo
#print axioms EulerFibers.fixedEulerFive
