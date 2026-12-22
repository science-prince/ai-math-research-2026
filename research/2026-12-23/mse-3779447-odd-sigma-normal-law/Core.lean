import Lean

/-!
Exact algebra for the odd divisor-sum support obstruction and reciprocal
CRT densities. The prime-distribution and probability theorems remain on
paper; this file does not state the original existential problem as solved.
-/
namespace OddSigmaSquare

def geom (p : Int) : Nat → Int
  | 0 => 0
  | n+1 => 1 + p * geom p n

theorem geomIdentity (p : Int) (n : Nat) :
    (p-1) * geom p n = p^n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom, Int.pow_succ]
    grind

theorem geomLe (p : Int) (hp : 1 ≤ p) (n : Nat) :
    (n : Int) ≤ geom p n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have hn : 0 ≤ geom p n := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hp hn
    simp only [Int.natCast_succ, geom]
    omega

theorem geomStrict (p : Int) (hp : 2 ≤ p) (n : Nat) :
    (n+2 : Nat) < geom p (n+2) := by
  have ih := geomLe p (by omega) (n+1)
  have hn : 0 ≤ geom p (n+1) := by omega
  have hm := Int.mul_le_mul_of_nonneg_right hp hn
  rw [Int.natCast_add]
  change (n : Int)+2 < 1+p*geom p (n+1)
  omega

theorem geomOdd (p : Int) (h : p % 2 = 1) (n : Nat) :
    (geom p n) % 2 = (n : Int) % 2 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom, Int.natCast_succ]
    rw [Int.add_emod 1, Int.mul_emod, h, ih, Int.one_mul, ← Int.add_emod]
    omega

theorem cubeSplit (p : Int) :
    (p-1)*geom p 3=p^3-1 :=
  geomIdentity p 3

theorem ratioNumerator (p t : Rat) :
    (p*t*t-1)-t*(p*t-1)=t-1 := by grind

theorem ratioSlack (p t : Rat) :
    t*(p*t-1)-p*(p+1)*(t-1)=(t-p)*(p*t-(p+1)) := by grind

theorem eulerCapSlack (p : Rat) :
    p^3-(p-1)*(p^2+p+1)=1 := by grind

theorem missingSubsetCrtSlack (q : Rat) :
    (q-1)*q*q-(q-3)*(q+1)*(q+1)=5*q+3 := by grind

theorem localCapAtThree :
    (13 : Rat)/12 * ((3:Rat)^2-1)/(3:Rat)^2=26/27 := by decide +kernel

theorem oddGlobalCap : (10 : Rat)/8*(26/27)=65/54 := by decide +kernel

theorem threeFreeCap : (10 : Rat)/8*(8/9)=10/9 := by decide +kernel

theorem onePrimeViolation : (3:Rat)/2 < 108/65 := by decide +kernel

theorem twoPrimeNoThreeViolation : ((5:Rat)/4)*(7/6) < 108/65 := by decide +kernel

theorem twoPrimeLargeSecondViolation : ((3:Rat)/2)*(11/10) < 108/65 := by decide +kernel

theorem threePrimeNoThreeViolation : ((5:Rat)/4)*(7/6)*(11/10) < 108/65 := by decide +kernel

theorem twoThreeSevenWithoutInputThree : ((3:Rat)/2)*(7/6) < 9/5 := by decide +kernel

theorem atomNineRatio :
    ((1:Rat)-1/3) / 3^2 / (1-1/3^2)=1/12 := by decide +kernel

theorem exactNineContribution : geom 3 5 = 121 ∧ geom 11 3 = 133 := by decide +kernel

theorem exponentOneThree (p : Nat) (h : p % 3 = 1) :
    (p*p+p+1) % 3 = 0 := by
  rw [Nat.add_mod (p*p+p) 1 3, Nat.add_mod (p*p) p 3, Nat.mul_mod p p 3, h]

theorem exponentOneNotThree (p : Nat) (h : p % 3 ≠ 1) :
    (p*p+p+1) % 3 = 1 := by
  have h₂ : p % 3 = 0 ∨ p % 3 = 2 := by omega
  rw [Nat.add_mod (p*p+p) 1 3, Nat.add_mod (p*p) p 3, Nat.mul_mod p p 3]
  rcases h₂ with h₂ | h₂ <;> rw [h₂] <;> decide

theorem diffOfDensities (a b c d : Rat) :
    (a-b)*(c-d)=a*c-a*d-b*c+b*d := by grind

theorem exactOneIndependenceNumerator (p q : Rat) :
    (p-1)*(q-1)=p*q-p-q+1 := by grind



theorem geomAdd (p : Int) (n k : Nat) :
    geom p (n+k) = geom p k + p^k * geom p n := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    simp only [Nat.add_succ, geom, Int.pow_succ]
    grind

theorem baseThreeNotThree (n : Nat) :
    geom 3 (n+1) % 3 = 1 := by
  change (1+3*geom 3 n) % 3 = 1
  omega

theorem baseThreePeriodSix (n : Nat) :
    geom 3 (n+6) % 7 = geom 3 n % 7 := by
  have ha : geom 3 6 = 364 := by decide
  have hb : (3:Int)^6 = 729 := by decide
  rw [geomAdd, ha, hb]
  omega

theorem baseThreeReduced (r k : Nat) :
    geom 3 (r+6*k) % 7 = geom 3 r % 7 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, baseThreePeriodSix, ih]

theorem baseThreeOddNotSeven (n : Nat) (h : n % 2 = 1) :
    geom 3 n % 7 ≠ 0 := by
  have hn : n = n%6 + 6*(n/6) := by omega
  have hv := baseThreeReduced (n%6) (n/6)
  have he : geom 3 n % 7 = geom 3 (n%6) % 7 := by
    rwa [← hn] at hv
  have hr : n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 := by omega
  rw [he]
  rcases hr with hr | hr | hr <;> rw [hr] <;> decide


#print axioms geomAdd
#print axioms baseThreeNotThree
#print axioms baseThreePeriodSix
#print axioms baseThreeReduced
#print axioms baseThreeOddNotSeven
#print axioms geomIdentity
#print axioms geomLe
#print axioms geomStrict
#print axioms geomOdd
#print axioms cubeSplit
#print axioms ratioNumerator
#print axioms ratioSlack
#print axioms eulerCapSlack
#print axioms missingSubsetCrtSlack
#print axioms localCapAtThree
#print axioms oddGlobalCap
#print axioms threeFreeCap
#print axioms onePrimeViolation
#print axioms twoPrimeNoThreeViolation
#print axioms twoPrimeLargeSecondViolation
#print axioms threePrimeNoThreeViolation
#print axioms twoThreeSevenWithoutInputThree
#print axioms atomNineRatio
#print axioms exactNineContribution
#print axioms exponentOneThree
#print axioms exponentOneNotThree
#print axioms diffOfDensities
#print axioms exactOneIndependenceNumerator

end OddSigmaSquare
