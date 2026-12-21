import Std
namespace BilateralSpreading
set_option maxHeartbeats 0
set_option linter.unusedVariables false

theorem sqNonneg (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have J := Rat.mul_nonneg (show 0≤ -a by grind) (show 0≤ -a by grind)
    grind

theorem polyChord (p s q k b l c M : Rat)
    (hp : 0 ≤ p) (hps : p ≤ s) (hsq : s ≤ q) (hpq : p < q)
    (hk : 0 ≤ k) (hb : 0 ≤ b)
    (dl : k*p^2+b*p^3+l*p+c ≤ M) (dr : k*q^2+b*q^3+l*q+c ≤ M) :
    k*s^2+b*s^3+l*s+c ≤ M := by
  have L := Rat.mul_le_mul_of_nonneg_left dl (show 0 ≤ q-s by grind)
  have R := Rat.mul_le_mul_of_nonneg_left dr (show 0 ≤ s-p by grind)
  have B := Rat.mul_nonneg hb (show 0 ≤ p+s+q by grind)
  have P := Rat.mul_nonneg (show 0 ≤ q-p by grind)
      (Rat.mul_nonneg (show 0 ≤ s-p by grind)
        (Rat.mul_nonneg (show 0 ≤ q-s by grind) (show 0 ≤ k+b*(p+s+q) by grind)))
  have eq : (q-s)*(k*p^2+b*p^3+l*p+c)+(s-p)*(k*q^2+b*q^3+l*q+c)-
      (q-p)*(k*s^2+b*s^3+l*s+c) = (q-p)*((s-p)*((q-s)*(k+b*(p+s+q)))) := by grind
  have J : (q-p)*(k*s^2+b*s^3+l*s+c) ≤ (q-p)*M := by grind
  exact (Rat.le_of_mul_le_mul_left J (show 0 < q-p by grind))

theorem cappedMassExtreme (k x y z m a b c : Rat)
    (hm : m ≤ a ∧ m ≤ b ∧ m ≤ c) (hk : 0 ≤ k) (h : 0 ≤ x ∧ x ≤ k)
    (hs : y=0 ∨ z=0) (ht : x=k) (hy : 0 ≤ y ∧ 0 ≤ z) :
    (1+m)*k*(x+y+z-k) ≤ (1+a)*y*z+(1+b)*x*z+(1+c)*x*y-x*y*z := by
  subst x
  rcases hs with H|H
  · subst y
    have P := Rat.mul_nonneg (Rat.mul_nonneg hk hy.2) (show 0 ≤ b-m by grind)
    grind
  · subst z
    have P := Rat.mul_nonneg (Rat.mul_nonneg hk hy.1) (show 0 ≤ c-m by grind)
    grind

theorem massTransfer (x y z a b c t : Rat)
    (hc : 0 ≤ 1+c-z) :
    0 ≤ (1+c-z)*t*t ∧
      ((1+a)*(y-t)*z+(1+b)*(x+t)*z+(1+c)*(x+t)*(y-t)-(x+t)*(y-t)*z)
       = ((1+a)*y*z+(1+b)*x*z+(1+c)*x*y-x*y*z) +
      t*((b-a)*z+(1+c-z)*(y-x))-(1+c-z)*t*t := by
  constructor
  · have J := Rat.mul_nonneg hc (sqNonneg t)
    grind
  · grind

theorem meanProducts (r s : Rat) (hr : 0≤r) (hr' : r≤1/3) (hs : 0≤s) :
    s^2*(r*(1-r)+(1-r)^2/4)+s^3*r*(1-r)^2/2 ≤ s^2/3+2*s^3/27 := by
  have A := Rat.mul_nonneg (sqNonneg s) (sqNonneg (1-3*r))
  have B := Rat.mul_nonneg (Rat.mul_nonneg hs (sqNonneg s))
      (Rat.mul_nonneg (sqNonneg (1-3*r)) (show 0≤4-3*r by grind))
  have E : s^2/3+2*s^3/27-(s^2*(r*(1-r)+(1-r)^2/4)+s^3*r*(1-r)^2/2)
      = s*s*(1-3*r)*(1-3*r)/12 + s*s*s*(1-3*r)*(1-3*r)*(4-3*r)/54 := by grind
  grind

theorem shape (r : Rat) (hr : 0≤r) (hu : r≤1/3) :
    0≤r*(1-r)+(1-r)^2/4-(17/20)*r ∧ 0≤r*(1-r)^2/2 := by
  constructor
  · have J := Rat.mul_nonneg (show 0≤1-r-2*r by grind) (show 0≤1-r+2*r by grind)
    have K := Rat.mul_nonneg hr (show 0≤1-(17/20 : Rat) by grind)
    grind
  · have K := Rat.mul_nonneg hr (sqNonneg (1-r))
    grind

theorem topEndpoint (r : Rat) (hr : 0≤r) (hu : r≤1/3) :
    r*(1-r)+(1-r)^2/4+r*(1-r)^2/2-(1+r)*51/400 ≤ 3349/13500 := by
  have J := Rat.mul_nonneg (sqNonneg r) (show 0≤1/6-r/2 by grind)
  have P := sqNonneg (r-(1047/3800))
  grind


def A (r : Rat) : Rat := r*(1-r)+(1-r)^2/4
def B (r : Rat) : Rat := r*(1-r)^2/2
def boundSmall (s r : Rat) : Rat := A r*s^2+B r*s^3-(51/200)*(1-s)
def boundLarge (s r : Rat) : Rat :=
  boundSmall s r-(1+r*s)*(17/20)*(s-17/20)

theorem lowEndpoint (r : Rat) (hr:0≤r) (hu:r≤1/3) :
    boundSmall (17/20) r ≤ 3349/13500 := by
  have H := meanProducts r (17/20) hr hu (by grind)
  unfold boundSmall A B
  grind

theorem capSeventeenTwentieth (s r : Rat) (hs:0≤s) (ht:s≤1) (hr:0≤r) (hu:r≤1/3) :
    (if s ≤ 17/20 then boundSmall s r else boundLarge s r) ≤ 3349/13500 := by
  have hA0 := (shape r hr hu).1
  have hB0 := (shape r hr hu).2
  have A0 : 0≤A r := by
    unfold A
    have J := Rat.mul_nonneg hr (show 0≤(17/20 : Rat) by grind)
    grind
  have A1 : 0≤A r-(17/20)*r := hA0
  have B0 : 0≤B r := hB0
  have ML := lowEndpoint r hr hu
  by_cases h : s ≤ (17/20 : Rat)
  · rw [if_pos h]
    have J := polyChord 0 s (17/20) (A r) (B r) (51/200) (-51/200) (3349/13500)
      (by grind) hs h (by grind) A0 B0 (by grind) (by unfold boundSmall at ML; grind)
    unfold boundSmall
    grind
  · rw [if_neg h]
    let a := A r-(17/20)*r
    let l := (51/200)-(17/20)+(17/20)^2*r
    let c : Rat := (17/20)^2-(51/200)
    let P (q : Rat) : Rat := a*q^2+B r*q^3+l*q+c
    have E (q : Rat) : boundLarge q r = P q := by unfold boundLarge boundSmall P a l c; grind
    have lo : P (17/20) ≤ 3349/13500 := by
      rw [← E]
      unfold boundLarge
      grind
    have hi : P 1 ≤ 3349/13500 := by
      rw [← E]
      unfold boundLarge boundSmall A B
      have J := topEndpoint r hr hu
      grind
    have J := polyChord (17/20) s 1 a (B r) l c (3349/13500)
      (by grind) (by grind) ht (by grind) A1 B0 lo hi
    rw [E]
    exact J

theorem countScale (x y z : Rat)
    (hx:x≤3349/13500) (hy:y≤3349/13500) (hz:z≤3349/13500):
    2302/1125 ≤ 8*(1-x-y-z) := by grind

#print axioms polyChord
#print axioms cappedMassExtreme
#print axioms massTransfer
#print axioms meanProducts
#print axioms shape
#print axioms topEndpoint
#print axioms lowEndpoint
#print axioms capSeventeenTwentieth
#print axioms countScale

def crude (s : Rat) : Rat := s^2/3+2*s^3/27
def crudeHigh (s : Rat) : Rat := crude s-(3/4)*(s-3/4)

theorem capThreeQuartersSimple (s : Rat) (hs:0≤s) (ht:s≤1) :
    (if s ≤ 3/4 then crude s else crudeHigh s) ≤ 95/432 := by
  by_cases h : s≤(3/4 : Rat)
  · rw [if_pos h]
    unfold crude
    have J := polyChord 0 s (3/4) (1/3) (2/27) 0 0 (95/432)
      (by grind) hs h (by grind) (by grind) (by grind) (by grind) (by grind)
    grind
  · rw [if_neg h]
    unfold crudeHigh crude
    have J := polyChord (3/4) s 1 (1/3) (2/27) (-3/4) (9/16) (95/432)
      (by grind) (by grind) ht (by grind) (by grind) (by grind) (by grind) (by grind)
    grind

theorem countScaleThreeQuarters (x y z : Rat)
    (hx:x≤95/432) (hy:y≤95/432) (hz:z≤95/432) :
    49/18 ≤ 8*(1-x-y-z) := by grind

#print axioms capThreeQuartersSimple
#print axioms countScaleThreeQuarters

theorem rowSquares (x y z : Rat) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hm : y≤x ∧ z≤x) (h : x+y+z≤1) (hcap : x≤17/20) :
    x*x+y*y+z*z ≤ 149/200 := by
  by_cases H : x ≤ 1/2
  · have I := Rat.mul_nonneg hx (show 0≤1/2-x by grind)
    have J := Rat.mul_nonneg hy (show 0≤1/2-y by grind)
    have K := Rat.mul_nonneg hz (show 0≤1/2-z by grind)
    grind
  · have I := Rat.mul_nonneg (show 0≤1-x-y-z by grind) (show 0≤1-x+y+z by grind)
    have J := Rat.mul_nonneg hy hz
    have K := Rat.mul_nonneg (show 0≤17/20-x by grind) (show 0≤17/20+x-1 by grind)
    grind

theorem meanSplit (m y z : Rat) (hm:0≤m) :
    m*y+m*z+y*z+2*m*y*z ≤ m*(y+z)+(1+2*m)*(y+z)^2/4 := by
  have H := Rat.mul_nonneg (show 0≤1+2*m by grind) (sqNonneg (y-z))
  grind

theorem centeredSlack (u v w b c e U V W : Rat)
    (hu:0≤u) (hv:0≤v) (hw:0≤w)
    (hb:b≤149/200) (hc:c≤149/200) (he:e≤149/200) :
    1-(U+V+W)+51/200*(u+v+w) ≤ (1+u)*(1+v)*(1+w)-(U+V+W)-(u*b+v*c+w*e) := by
  have B := Rat.mul_nonneg hu (show 0≤149/200-b by grind)
  have C := Rat.mul_nonneg hv (show 0≤149/200-c by grind)
  have E := Rat.mul_nonneg hw (show 0≤149/200-e by grind)
  have U1 := Rat.mul_nonneg hu hv
  have V1 := Rat.mul_nonneg hu hw
  have W1 := Rat.mul_nonneg hv hw
  have J := Rat.mul_nonneg U1 hw
  grind

#print axioms rowSquares
#print axioms meanSplit
#print axioms centeredSlack
end BilateralSpreading
