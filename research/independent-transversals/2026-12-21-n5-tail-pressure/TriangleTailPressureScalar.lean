import Std
namespace TriangleTailPressureScalar

theorem baseP (p u : Rat) (hu : 2/3 ≤ u) :
    3/2 ≤ 6*p+(56/3)*u*(max 0 (1/4-p)) := by
  by_cases h : p ≤ 1/4
  · have h0 : max (0 : Rat) (1/4-p) = 1/4-p := by grind
    rw [h0]
    have v := Rat.mul_nonneg (show 0 ≤ (56/3)*u-6 by grind)
        (show 0 ≤ 1/4-p by grind)
    grind
  · have h0 : max (0 : Rat) (1/4-p) = 0 := by grind
    rw [h0]
    grind

theorem tiltedP (p u x : Rat) (hu : 2/3 ≤ u) (hu' : u ≤ 3/2)
    (hx : 1/2 ≤ x) :
    3-(14/3)*u+((28/3)*u-3)*x ≤
      6*p+(56/3)*u*(max 0 (1/4-p))+22*(max 0 (p-(1-x)/2)) := by
  let p0 : Rat := (1-x)/2
  have hp0 : p0 ≤ 1/4 := by dsimp [p0]; grind
  have hu0 : 0 ≤ (56/3)*u := by grind
  have b : 1/4-p ≤ max (0 : Rat) (1/4-p) := by grind
  have e : p-p0 ≤ max (0 : Rat) (p-p0) := by grind
  have productB := Rat.mul_nonneg hu0
    (show 0 ≤ max (0 : Rat) (1/4-p) - (1/4-p) by grind)
  have productE := Rat.mul_nonneg (show 0 ≤ (22 : Rat) by decide)
    (show 0 ≤ max (0 : Rat) (p-p0) - (p-p0) by grind)
  have E0 : 0 ≤ 22 * max (0 : Rat) (p-p0) :=
    Rat.mul_nonneg (by decide) (by grind)
  change _ ≤ 6*p+(56/3)*u*(max 0 (1/4-p))+22*(max 0 (p-p0))
  by_cases h : p ≤ p0
  · have prod := Rat.mul_nonneg (show 0 ≤ (56/3)*u-6 by grind)
        (show 0 ≤ p0-p by grind)
    dsimp [p0] at *
    grind
  · have prod := Rat.mul_nonneg (show 0 ≤ 28-(56/3)*u by grind)
        (show 0 ≤ p-p0 by grind)
    dsimp [p0] at *
    grind

def plane (x y : Rat) : Rat := 37-37*x-66*y+69*x*y

theorem planeBound (x y : Rat) (hx : 1/2 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ x) (hxys : x+y ≤ 7/6) :
    0 ≤ plane x y ∧ (plane x y = 0 → x = 1 ∧ y = 0) := by
  unfold plane
  by_cases hi : (22/23 : Rat) ≤ x
  · have prod := Rat.mul_nonneg (show 0 ≤ 69*x-66 by grind) hy
    constructor
    · grind
    · intro eq
      have one : x = 1 := by grind
      subst x
      grind
  · by_cases low : x ≤ 7/12
    · have prod := Rat.mul_nonneg (show 0 ≤ 66-69*x by grind)
          (show 0 ≤ x-y by grind)
      have f := Rat.mul_nonneg (show 0 ≤ 7/12-x by grind)
          (show 0 ≤ 103-69*(x+7/12) by grind)
      have strict : (19/48 : Rat) ≤ 37-37*x-66*y+69*x*y := by grind
      grind
    · have prod := Rat.mul_nonneg (show 0 ≤ 66-69*x by grind)
          (show 0 ≤ 7/6-x-y by grind)
      have f := Rat.mul_nonneg (show 0 ≤ x-7/12 by grind)
          (show 0 ≤ 219/2-69*(x+7/12) by grind)
      have strict : (19/48 : Rat) ≤ 37-37*x-66*y+69*x*y := by grind
      grind

def core (p u x y : Rat) : Rat :=
    4+u/3-(22/3)*(x+y)+(23/3)*x*y
      +6*p+(56/3)*u*max 0 (1/4-p)+22*max 0 (p-(1-x)/2)

theorem conditional (p u x y : Rat) (hu : 2/3 ≤ u) (hu' : u ≤ 3/2)
    (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ x) (hsum : x+y ≤ (3-u)/2) :
    0 ≤ core p u x y ∧ (core p u x y = 0 → u = 2/3 ∧ x = 1 ∧ y = 0) := by
  unfold core
  by_cases h : x ≤ 1/2
  · have yhalf : y ≤ 1/2 := by grind
    have pB := baseP p u hu
    have ex : 0 ≤ 22*max 0 (p-(1-x)/2) := Rat.mul_nonneg (by decide) (by grind)
    have f := Rat.mul_nonneg (show 0 ≤ 1/2-x by grind)
      (show 0 ≤ 22/3-(23/3)*y by grind)
    have g := Rat.mul_nonneg (show 0 ≤ 1/2-y by grind)
      (show 0 ≤ (22/3 : Rat)-(23/3)*(1/2) by grind)
    have lhs : 0 < 4+u/3-(22/3)*(x+y)+(23/3)*x*y
      +6*p+(56/3)*u*max 0 (1/4-p)+22*max 0 (p-(1-x)/2) := by grind
    grind
  · have hx0 : 1/2 ≤ x := by grind
    have hxy : x+y ≤ 7/6 := by grind
    obtain ⟨hp, he⟩ := planeBound x y hx0 hx hy hy' hxy
    have pp := tiltedP p u x hu hu' hx0
    have coeff : 0 < (28*x-13)/3 := by grind
    have nonnegU := Rat.mul_nonneg (show 0 ≤ u-2/3 by grind) (show 0 ≤ (28*x-13)/3 by grind)
    unfold plane at hp he
    constructor
    · grind
    · intro eq
      have hu2 : u = 2/3 := by
        by_cases hn : u = 2/3
        · exact hn
        · have posU := Rat.mul_pos (show 0 < u-2/3 by grind) coeff
          grind
      have eqP : 37-37*x-66*y+69*x*y = 0 := by grind
      exact ⟨hu2,he eqP⟩

#print axioms baseP
#print axioms tiltedP
#print axioms planeBound
#print axioms conditional
end TriangleTailPressureScalar
