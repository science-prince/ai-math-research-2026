import Std

namespace TwoDedicatedRows

def loss (u v : Rat) : Rat := u^2+v^2+u*v-u*v*(u+v)

theorem secant (z s c : Rat) (hl : -s ≤ z) (hr : z ≤ c) :
    z^2 ≤ s*c+(c-s)*z := by
  have h := Rat.mul_nonneg (show 0 ≤ z+s by grind) (show 0 ≤ c-z by grind)
  have he : (z+s)*(c-z) = s*c+(c-s)*z-z^2 := by grind
  rw [he] at h
  grind

theorem symmetricAffine (a b u v : Rat) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hA : a ≤ 1/2) (hB : b ≤ 1/2)
    (hul : -a ≤ u) (hur : u ≤ a) (hvl : -b ≤ v) (hvr : v ≤ b) :
    loss u v ≤ (a^2+b^2)/2+(u+v)^2/2-a^2*v-b^2*u := by
  have h1 : 0 ≤ a^2-u^2 := by
    have h := Rat.mul_nonneg (show 0 ≤ a-u by grind) (show 0 ≤ a+u by grind)
    have he : (a-u)*(a+u)=a^2-u^2 := by grind
    rwa [he] at h
  have h2 : 0 ≤ b^2-v^2 := by
    have h := Rat.mul_nonneg (show 0 ≤ b-v by grind) (show 0 ≤ b+v by grind)
    have he : (b-v)*(b+v)=b^2-v^2 := by grind
    rwa [he] at h
  have q1 := Rat.mul_nonneg (show 0 ≤ 1/2-v by grind) h1
  have q2 := Rat.mul_nonneg (show 0 ≤ 1/2-u by grind) h2
  have hs := Rat.add_nonneg q1 q2
  have he : (1/2-v)*(a^2-u^2)+(1/2-u)*(b^2-v^2) =
     (a^2+b^2)/2+(u+v)^2/2-a^2*v-b^2*u-loss u v := by
    unfold loss
    grind
  rw [he] at hs
  grind

theorem asymmetricAffine (a b u v : Rat) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hsum : a+b ≤ 1)
    (hul : -a ≤ u) (hur : u ≤ 1-a) (hvl : -b ≤ v) (hvr : v ≤ b) :
    loss u v ≤ (1-a)*(a*(1-a)+b^2)+a*(u+v)^2+
      (1-a)*(1-2*a)*u-a*(1-a)*v-b^2*u := by
  have q0 : 0 ≤ a*(1-a)+(1-2*a)*u-u^2 := by
    have h := Rat.mul_nonneg (show 0 ≤ a+u by grind) (show 0 ≤ 1-a-u by grind)
    have he : (a+u)*(1-a-u)=a*(1-a)+(1-2*a)*u-u^2 := by grind
    rwa [he] at h
  have q1 : 0 ≤ b^2-v^2 := by
    have h := Rat.mul_nonneg (show 0 ≤ b-v by grind) (show 0 ≤ b+v by grind)
    have he : (b-v)*(b+v)=b^2-v^2 := by grind
    rwa [he] at h
  have r1 := Rat.mul_nonneg (show 0 ≤ 1-a-v by grind) q0
  have r2 := Rat.mul_nonneg (show 0 ≤ 1-a-u by grind) q1
  have hr := Rat.add_nonneg r1 r2
  have he : (1-a-v)*(a*(1-a)+(1-2*a)*u-u^2)+(1-a-u)*(b^2-v^2) =
       (1-a)*(a*(1-a)+b^2)+a*(u+v)^2+
          (1-a)*(1-2*a)*u-a*(1-a)*v-b^2*u-loss u v := by
    unfold loss
    grind
  rw [he] at hr
  grind

theorem symmetricConstant (a b : Rat) (ha : a ≤ 1/2) (hb : b ≤ 1/2) :
    (a^2+b^2+(a+b)*(1-a-b))/2 ≤ 1/4 := by
  have h := Rat.mul_nonneg (show 0 ≤ 1/2-a by grind) (show 0 ≤ 1/2-b by grind)
  have he : (1/2-a)*(1/2-b) =
       1/4-(a^2+b^2+(a+b)*(1-a-b))/2 := by grind
  rw [he] at h
  grind

theorem asymmetricConstant (a b : Rat) (ha : 1/2 ≤ a) (hb : 0 ≤ b) :
    (1-a)*(a*(1-a)+b^2)+a*(a+b)*(1-a-b) ≤ 1/4 := by
  have h0 := Rat.mul_nonneg (show 0 ≤ 2*a-1 by grind)
      (Rat.mul_nonneg hb (show 0 ≤ a+b by grind))
  have h1 := Rat.mul_nonneg (show 0 ≤ a-1/2 by grind) (show 0 ≤ a-1/2 by grind)
  have he : (2*a-1)*(b*(a+b))+(a-1/2)*(a-1/2) =
      1/4-((1-a)*(a*(1-a)+b^2)+a*(a+b)*(1-a-b)) := by grind
  have h := Rat.add_nonneg h0 h1
  rw [he] at h
  grind

#print axioms secant
#print axioms symmetricAffine
#print axioms asymmetricAffine
#print axioms symmetricConstant
#print axioms asymmetricConstant

end TwoDedicatedRows
