import Std
namespace OneSidedBipartite
set_option linter.unusedVariables false

theorem mulMono (a b c d : Rat)
    (h1 : a ≤ b) (h2 : c ≤ d) (h3 : 0 ≤ a) (h4 : 0 ≤ d) :
    a*c ≤ b*d := by
  have A := Rat.mul_le_mul_of_nonneg_left h2 h3
  have B := Rat.mul_le_mul_of_nonneg_right h1 h4
  grind

def column (x y z : Rat) : Rat := x*y+x*z+y*z+x*y*z

theorem oppBound (P N q : Rat)
    (hp : 0 ≤ P) (hn : 0 ≤ N) (h : P+N ≤ q) :
    P*N ≤ q*q/4 := by
  have H := Rat.mul_nonneg (show 0 ≤ q-P-N by grind)
    (show 0 ≤ q+P+N by grind)
  have S : 0 ≤ (P-N)*(P-N) := by
    by_cases a : 0 ≤ P-N
    · exact Rat.mul_nonneg a a
    · have B := Rat.mul_nonneg (show 0 ≤ N-P by grind) (show 0 ≤ N-P by grind)
      grind
  grind

theorem positiveTwo (a b w q : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (h : a+b+w ≤ q) :
    -(q*q/4) ≤ column a b (-w) := by
  have H := oppBound (a+b) w q (by grind) hw (by grind)
  have J := Rat.mul_nonneg (Rat.mul_nonneg ha hb) (show 0 ≤ 1-w by grind)
  unfold column
  grind

theorem negativeTwo (a b w q : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (h : a+b+w ≤ q) :
    -(q*q/4) ≤ column a (-b) (-w) := by
  have H := oppBound a (b+w) q ha (by grind) (by grind)
  have J := Rat.mul_nonneg (Rat.mul_nonneg hb hw) (show 0 ≤ 1+a by grind)
  unfold column
  grind

theorem mixedCoefficient (a b X x : Rat)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ a+b)
    (hX : X ≤ (1-a)*(1-b)) :
    x-x*x/4 ≤ 1-X := by
  have H := oppBound a b (a+b) ha hb (by grind)
  have J := Rat.mul_nonneg (show 0 ≤ a+b-x by grind)
    (show 0 ≤ 1-(a+b+x)/4 by grind)
  grind

theorem oneOverloaded (x y z : Rat)
    (hx : 0 ≤ x) (hx' : x ≤ 2)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y+z=x) :
    (x*x+y*y+z*z)/4 ≤ x*x*(1-x/4) := by
  have A := Rat.mul_nonneg hy hz
  have B := Rat.mul_nonneg (Rat.mul_nonneg hx hx) (show 0 ≤ 1/2-x/4 by grind)
  have S : x*x = y*y+z*z+2*y*z := by grind
  grind

theorem twoOverloaded (x y z : Rat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ 1) (h : x+y=z) :
    (x*x+y*y+z*z)/4 ≤ x*x*(1-x/4)+y*y*(1-y/4) := by
  have A := Rat.mul_nonneg (Rat.mul_nonneg hx hx) (show 0 ≤ (1-x)/4 by grind)
  have B := Rat.mul_nonneg (Rat.mul_nonneg hy hy) (show 0 ≤ (1-y)/4 by grind)
  have C : 0 ≤ (x-y)*(x-y) := by
    by_cases he : 0 ≤ x-y
    · exact Rat.mul_nonneg he he
    · have N := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y-x by grind)
      grind
  have S : z*z = x*x+y*y+2*x*y := by grind
  grind

theorem overloadContribution (x c T : Rat)
    (hx : 0 ≤ x) (hx' : x ≤ 2) (hT : x ≤ T)
    (hc : x-x*x/4 ≤ c) :
    x*x*(1-x/4) ≤ c*T := by
  have H := Rat.mul_nonneg hx (show 0 ≤ 1-x/4 by grind)
  have J := mulMono (x-x*x/4) c x T hc hT (by grind) (by grind)
  grind

theorem saturatedMargin (u v w delta m : Rat)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hu' : u ≤ 1/2)
    (hs : v+w=u) (hv' : w ≤ v) (hd : delta=1/2-u)
    (hm : m ≤ 2*w+4*delta) :
    m/16 ≤ 1/4-u*u+(1-u)*v*w := by
  have hD : 0 ≤ delta := by grind
  have hD' : delta ≤ 1/2 := by grind
  have hW : w ≤ 1/4 := by grind
  have J := mulMono (u/2) v (1-u) (1-u) (by grind) (by grind) (by grind) (by grind)
  have K := Rat.mul_le_mul_of_nonneg_right J hw
  have A := mulMono delta (1/2) w (1/4) hD' hW hD (by grind)
  have B := Rat.mul_nonneg hD (show 0 ≤ 3/4-delta-delta*w/2 by grind)
  have E : u*(1-u)/2 = 1/8-delta*delta/2 := by grind
  have F : 1/4-u*u = delta*(1-delta) := by grind
  have K' : (1/8-delta*delta/2)*w ≤ (1-u)*v*w := by
    rw [← E]
    grind
  have B' : delta/4+w/8 ≤ delta*(1-delta)+(1/8-delta*delta/2)*w := by grind
  grind

theorem strictOneFirst (x y z : Rat)
    (hx : 0 < x) (hx' : x < 2)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y+z=x) :
    (x*x+y*y+z*z)/4 < x*x*(1-x/4) := by
  have A := Rat.mul_nonneg hy hz
  have B := Rat.mul_pos (Rat.mul_pos hx hx) (show 0 < 1/2-x/4 by grind)
  have S : x*x = y*y+z*z+2*y*z := by grind
  grind

theorem strictOneEndpoint (y z : Rat)
    (hy : y ≤ 1) (hz : z ≤ 1) (h : y+z=2) :
    ((2:Rat)*2+y*y+z*z)/4 < 2*2*(1-2/4) := by
  have Y : y = 1 := by grind
  have Z : z = 1 := by grind
  subst y
  subst z
  grind

theorem strictTwo (x y z : Rat)
    (hx : 0 < x) (hy : 0 < y) (hz : z ≤ 1) (h : x+y=z) :
    (x*x+y*y+z*z)/4 < x*x*(1-x/4)+y*y*(1-y/4) := by
  have A := Rat.mul_pos (Rat.mul_pos hx hx) (show 0 < (1-x)/4 by grind)
  have B := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ y) (by grind : 0 ≤ y))
    (show 0 ≤ (1-y)/4 by grind)
  have C : 0 ≤ (x-y)*(x-y) := by
    by_cases he : 0 ≤ x-y
    · exact Rat.mul_nonneg he he
    · have N := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y-x by grind)
      grind
  have S : z*z = x*x+y*y+2*x*y := by grind
  grind

theorem balancedPair (a b : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) :
    a*b ≤ (a+b)/4 := by
  have A := oppBound a b (a+b) ha hb (by grind)
  have B := Rat.mul_nonneg (show 0 ≤ a+b by grind) (show 0 ≤ 1-a-b by grind)
  grind

theorem assemble (a b c R Z : Rat) (h : a+b+c=3)
    (hR : ((a-1)*(a-1)+(b-1)*(b-1)+(c-1)*(c-1))/4 ≤ R)
    (hZ : 1-(a*a+b*b+c*c)/4+R ≤ Z) :
    1/4 ≤ Z := by grind

end OneSidedBipartite

#print axioms OneSidedBipartite.positiveTwo
#print axioms OneSidedBipartite.negativeTwo
#print axioms OneSidedBipartite.mixedCoefficient
#print axioms OneSidedBipartite.oneOverloaded
#print axioms OneSidedBipartite.twoOverloaded
#print axioms OneSidedBipartite.overloadContribution
#print axioms OneSidedBipartite.saturatedMargin

#print axioms OneSidedBipartite.strictOneFirst
#print axioms OneSidedBipartite.strictOneEndpoint
#print axioms OneSidedBipartite.strictTwo
#print axioms OneSidedBipartite.balancedPair
#print axioms OneSidedBipartite.assemble
