import Std
set_option autoImplicit false

namespace PartialRankFive

def edge (m i : Nat) : Int := Int.ofNat ((m / 2^i) % 2)

def wedge3 (a b c : Int) : Int := a*b+a*c+b*c

def fourthBound (m : Nat) : Bool :=
  let a := edge m 0; let b := edge m 1; let c := edge m 2
  let d := edge m 3; let e := edge m 4; let f := edge m 5
  let r := a+b+c+d+e+f
  let w := wedge3 a b d + wedge3 a c e + wedge3 b c f + wedge3 d e f
  let t := a*b*d + a*c*e + b*c*f + d*e*f
  decide ((if r=0 then 1 else 0)-1+r-w+t ≤ a*f+b*e+c*d)

theorem allSixtyFour : (List.range 64).all fourthBound = true := by decide

theorem cycle4Ratio (n : Int) :
    (2*n-5)*(2*n-12)+12 = (2*n-8)*(2*n-9) := by grind

theorem wedgeCoefficient (n : Int) (hn : 7 ≤ n) :
    24*(n-3) < (2*n-5)*2*(n-3)*(2*n-11) := by
  have h1 : 9 ≤ 2*n-5 := by omega
  have h2 : 3 ≤ 2*n-11 := by omega
  have h3 : 27 ≤ (2*n-5)*(2*n-11) := calc
    27 ≤ (2*n-5)*3 := by omega
    _ ≤ (2*n-5)*(2*n-11) := Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have h4 := Int.mul_le_mul_of_nonneg_right h3 (show 0 ≤ n-3 by omega)
  grind

theorem coarseDeficit (n : Int) (hn : 7 ≤ n) :
    30*(n-3) ≤ (n-3)*(4*n*n-30*n+47)-12 := by
  have hi : 4*n*n-30*n+47-33=(n-7)*(4*n-2) := by grind
  have hz : 0 ≤ (n-7)*(4*n-2) := Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_left (show 33 ≤ 4*n*n-30*n+47 by omega)
    (show 0 ≤ n-3 by omega)
  grind

theorem deficitSufficient (n : Int) (hn : 7 ≤ n) :
    12*(n-2) < 10*(2*n-5) := by omega

theorem heavyGate (n : Int) (hn : 6 ≤ n) :
    6 < 2*(2*n-8)*(2*n-5) := by
  have hn1 : 1 ≤ 2*n-8 := by omega
  have hn2 : 7 ≤ 2*n-5 := by omega
  have h := Int.mul_le_mul_of_nonneg_left hn1 (show 0 ≤ 2*n-5 by omega)
  grind

theorem covariancePoint (d a b : Int) (h : a+b ≤ d) :
    0 ≤ (a-b)*(a*(d-a)-b*(d-b)) := by
  have hid : (a-b)*(a*(d-a)-b*(d-b)) = ((a-b)*(a-b))*(d-a-b) := by grind
  rw [hid]
  have hh : 0 ≤ (a-b)*(a-b) := by
    by_cases H : 0 ≤ a-b
    · exact Int.mul_nonneg H H
    · have h' : 0 ≤ b-a := by omega
      have hh' := Int.mul_nonneg h' h'
      have hm : (a-b)*(a-b)=(b-a)*(b-a) := by grind
      rwa [hm]
  exact Int.mul_nonneg hh (by omega)

theorem n6Numerator (s u : Int) :
    7*(176*u*s+12*u*u)-12*(86*u*s+u*u) = 8*(25*u*s+9*u*u) := by grind

theorem n6Gap (s u w : Int) (hs : 0 < s) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hw' : 5*w ≤ 24*s) :
    0 ≤ u*(25*s+9*u)+(12*s-7*u)*w := by
  by_cases ha : 7*u ≤ 12*s
  · exact Int.add_nonneg (Int.mul_nonneg hu (by omega)) (Int.mul_nonneg (by omega) hw)
  · have hb : 0 ≤ 25*s+9*u-7*w := by omega
    have h : u*(25*s+9*u)+(12*s-7*u)*w =
        u*(25*s+9*u-7*w)+12*s*w := by grind
    rw [h]
    exact Int.add_nonneg (Int.mul_nonneg hu hb) (Int.mul_nonneg (by omega) hw)

end PartialRankFive
#print axioms PartialRankFive.allSixtyFour
#print axioms PartialRankFive.cycle4Ratio
#print axioms PartialRankFive.wedgeCoefficient
#print axioms PartialRankFive.coarseDeficit
#print axioms PartialRankFive.deficitSufficient
#print axioms PartialRankFive.heavyGate
#print axioms PartialRankFive.covariancePoint
#print axioms PartialRankFive.n6Numerator
#print axioms PartialRankFive.n6Gap
