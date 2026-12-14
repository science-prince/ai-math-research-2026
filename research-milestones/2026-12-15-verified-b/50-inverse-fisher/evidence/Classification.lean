import Init
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace ThreeMass

/-- The two margins for an affine law over the closed interval,
    after division by the positive common scale A+B. -/
def interior (A B T : Nat) := B+T<3*A ∧ T<4*B

def den (A B T : Nat) := B*(A+B)+T*T

theorem informationNumerator (A B t : Int) :
    B*((A+B-t)^2+(A+B+t)^2)+2*A*t^2 =
    2*(A+B)*(B*(A+B)+t^2) := by
  grind

theorem gap (A B T : Nat) :
    56*A*B+(17*B*(B+T)+(3*B+5*T)*T) =
    5*den A B T+(17*B*(3*A)+(3*B+5*T)*(4*B)) := by
  unfold den
  grind

theorem inversePositive (A B T : Nat) (ok : interior A B T) :
    0 < A*B ∧ A*B < den A B T := by
  obtain ⟨h,j⟩ := ok
  have p : 0<A := by omega
  have q : 0<B := by omega
  have := Nat.mul_lt_mul_of_pos_left (show A<A+B by omega) q
  rw [Nat.mul_comm B A] at this
  exact ⟨Nat.mul_pos p q, Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)⟩

theorem sharpAffineLower (A B T : Nat) (ok : interior A B T) :
    5*den A B T < 56*(A*B) := by
  obtain ⟨h,j⟩ := ok
  have q : 0<B := by omega
  have l := Nat.mul_lt_mul_of_pos_left h (show 0<17*B by omega)
  have r := Nat.mul_lt_mul_of_pos_left j (show 0<3*B+5*T by omega)
  have e := gap A B T
  rw [Nat.mul_assoc 56] at e
  omega


theorem equalityClass {A B T : Nat} (q : 0<B) (l : B+T≤3*A) (r : T≤4*B) :
    5*den A B T = 56*(A*B) ↔ 3*A=5*B ∧ T=4*B := by
  have e := gap A B T
  rw [Nat.mul_assoc 56] at e
  have a := Nat.mul_le_mul_left (17*B) l
  have b := Nat.mul_le_mul_left (3*B+5*T) r
  constructor
  · intro k
    have p : B+T=3*A := by
      by_cases w : B+T<3*A
      · have := Nat.mul_lt_mul_of_pos_left w (show 0<17*B by omega)
        omega
      omega
    have t : T=4*B := by
      by_cases w : T<4*B
      · have := Nat.mul_lt_mul_of_pos_left w (show 0<3*B+5*T by omega)
        omega
      omega
    omega
  · rintro ⟨x,y⟩
    have z : B+T=3*A := by omega
    rw [z,←y] at e
    omega

/-- For m=n+1, choose A=5m, B=3m, T=12m-1. The inverse
    information is strictly between 5/56 and 5/56+1/(56m). -/
theorem witness (n : Nat) :
    let m:=n+1
    let A:=5*m
    let B:=3*m
    let T:=12*n+11
    interior A B T ∧ 5*den A B T < 56*(A*B) ∧ 56*m*(A*B) < (5*m+1)*den A B T := by
  dsimp only
  have inside : interior (5*(n+1)) (3*(n+1)) (12*n+11) := by
    unfold interior
    omega
  refine ⟨inside,sharpAffineLower _ _ _ inside,?_⟩
  unfold den
  have e : (5*(n+1)+1)*(3*(n+1)*(5*(n+1)+3*(n+1))+(12*n+11)*(12*n+11)) =
      56*(n+1)*(5*(n+1)*(3*(n+1))) + 48*n*n+77*n+30 := by grind
  omega

def affineFits (A B T : Nat) :=
  ∀ x y : Nat, 0<y → 4*x≤y → (A+B+T)*x < A*y ∧ T*x < B*y

theorem affineCriterion (A B T : Nat) : affineFits A B T ↔ interior A B T := by
  constructor
  · intro h
    have e := h 1 4 (by decide) (by decide)
    unfold interior
    omega
  · rintro ⟨i,j⟩ x y py r
    by_cases z : x=0
    · subst x
      rw [Nat.mul_zero,Nat.mul_zero]
      exact ⟨Nat.mul_pos (by omega) py,Nat.mul_pos (by omega) py⟩
    have px : 0<x := by omega
    have r1 := Nat.mul_le_mul_left A r
    have r2 := Nat.mul_le_mul_left B r
    have l := Nat.mul_lt_mul_of_pos_right (show A+B+T<A*4 by omega) px
    have k := Nat.mul_lt_mul_of_pos_right (show T<B*4 by omega) px
    rw [Nat.mul_assoc A 4] at l
    rw [Nat.mul_assoc B 4] at k
    exact ⟨Nat.lt_of_lt_of_le l r1,Nat.lt_of_lt_of_le k r2⟩


theorem diagonal (u v : Nat) : 2*u*v ≤ u*u+v*v := by
  cases Nat.le_total u v with
  | inl e =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    have h : u*u+(u+k)*(u+k)=2*u*(u+k)+k*k := by grind
    omega
  | inr e =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    have h : (v+k)*(v+k)+v*v=2*(v+k)*v+k*k := by grind
    omega

theorem curvature (R x y : Nat) (py : 0<y) :
    4*R*x*y < 4*y*y+(R*R+1)*x*x := by
  by_cases u : x=0
  · subst x
    simpa using Nat.mul_pos (Nat.mul_pos (by decide : 0<4) py) py
  have p : 0<x*x := Nat.mul_pos (by omega) (by omega)
  have h := diagonal (R*x) (2*y)
  have a : 2*(R*x)*(2*y)=4*R*x*y := by grind
  have b : 4*y*y+(R*R+1)*x*x=(R*x)*(R*x)+(2*y)*(2*y)+x*x := by grind
  omega

/-- theta=±x/y. For C>0 let
    s(theta)=(A+t*theta+C*theta^2/2)/(A+B+C*theta^2)
    with |t|=T. These cross-products assert |theta|<s(theta)<1
    simultaneously for both choices of sign. -/
def curveFits (A B T C : Nat) :=
  ∀ x y : Nat, 0<y → 4*x≤y →
    let n:=2*A*y*y+C*x*x
    let h:=2*T*x*y
    let d:=2*(A+B)*y*y+2*C*x*x
    h*y+d*x < n*y ∧ n+h<d

theorem fullRange (A B T : Nat) (a : 0<A) (b : 0<B) :
    curveFits A B T ((A+B+T)*(A+B+T)+1) := by
  let C:=(A+B+T)*(A+B+T)+1
  intro x y py h
  have k : 4*(A+B+T)*x*y < 4*y*y+C*x*x := curvature _ _ _ py
  have l := Nat.mul_lt_mul_of_pos_right k py
  have g := Nat.mul_le_mul_left (C*x*x) h
  have aa : 4*y*y*y ≤ 4*A*y*y*y := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 4 ≤ 4*A by omega)))
  have bb : 4*y*y ≤ 4*B*y*y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 4 ≤ 4*B by omega))
  have rel : 2*(2*T*x*y*y + (2*(A+B)*y*y+2*C*x*x)*x) =
      4*(A+B+T)*x*y*y+C*x*x*(4*x) := by grind
  have eq : 2*((2*A*y*y+C*x*x)*y) = 4*A*y*y*y+2*(C*x*x*y) := by grind
  have id : (4*y*y+C*x*x)*y=4*y*y*y+C*x*x*y := by grind
  have u : 4*T*x*y ≤ 4*(A+B+T)*x*y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have z : 2*(2*(A+B)*y*y+2*C*x*x) = 2*(2*A*y*y+C*x*x)+4*B*y*y+2*(C*x*x) := by grind
  have J : 4*T*x*y=2*(2*T*x*y) := by grind
  change 2*T*x*y*y+(2*(A+B)*y*y+2*C*x*x)*x < (2*A*y*y+C*x*x)*y ∧
     2*A*y*y+C*x*x+2*T*x*y<2*(A+B)*y*y+2*C*x*x
  omega


theorem jetIdentity (A B t C z : Int) :
    (A+B)*(2*A+2*t*z+C*z^2) - 2*(A+t*z)*(A+B+C*z^2) =
      C*z^2*(B-A-2*t*z) := by
  grind

/-- Every rational r/s in (0,1) arises from an explicit legal parameter
    choice. This is the algebraic part, with denominators cleared. -/
theorem everyRational {r s : Nat} (hr : 0<r) (rs : r<s) :
    ∃ A B T C, 0<A ∧ 0<B ∧ curveFits A B T C ∧
      0<den A B T ∧ r*den A B T=s*(A*B) := by
  let B:=s-r
  have p : 0<B := by unfold B;omega
  have q : r+B=s := by unfold B;omega
  refine ⟨r,B,0,_,hr,p,fullRange r B 0 hr p,?_,?_⟩
  · unfold den
    rw [q,Nat.zero_mul,Nat.add_zero]
    exact Nat.mul_pos p (by omega)
  · unfold den
    rw [q,Nat.zero_mul,Nat.add_zero]
    grind

end ThreeMass

#print axioms ThreeMass.informationNumerator
#print axioms ThreeMass.affineCriterion
#print axioms ThreeMass.sharpAffineLower
#print axioms ThreeMass.equalityClass
#print axioms ThreeMass.witness
#print axioms ThreeMass.fullRange
#print axioms ThreeMass.jetIdentity
#print axioms ThreeMass.everyRational
