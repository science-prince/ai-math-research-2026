import Lean

namespace HighSNR

structure Mat2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

theorem mat_ext {x y : Mat2} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x
  cases y
  simp_all

def add (x y : Mat2) : Mat2 := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sub (x y : Mat2) : Mat2 := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def mul (x y : Mat2) : Mat2 :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def smul (a : Rat) (x : Mat2) : Mat2 := ⟨a*x.a,a*x.b,a*x.c,a*x.d⟩
def diag (a b : Rat) : Mat2 := ⟨a,0,0,b⟩
def off (q : Rat) : Mat2 := ⟨0,q,q,0⟩
def eye : Mat2 := diag 1 1

theorem scaledAdjugate (a b q : Rat) :
    mul ⟨a,q,q,b⟩ ⟨b,-q,-q,a⟩ = smul (a*b-q*q) eye := by
  apply mat_ext <;> simp [mul, smul, eye, diag] <;> grind

theorem parallelNumerator (a b c x y : Rat) :
    sub (smul ((a+x)*(b+y)-c*c) ⟨a,c,c,b⟩)
      (mul (mul ⟨a,c,c,b⟩ ⟨b+y,-c,-c,a+x⟩) ⟨a,c,c,b⟩)
       = ⟨x*(a*(b+y)-c*c),x*y*c,x*y*c,y*(b*(a+x)-c*c)⟩ := by
  apply mat_ext <;> simp [mul, smul, sub] <;> grind

theorem precisionDenominator (a b q x y : Rat) :
    (b+x*(a*b-q*q))*(a+y*(a*b-q*q))-q*q
      = (a*b-q*q)*((1+a*x)*(1+b*y)-q*q*x*y) := by grind

theorem fourTermResolve (a b q : Rat) :
    let G := diag a b
    let Q := off q
    let T := mul G Q
    let V := mul T G
    let R := sub G V
    let δ := 1-q*q*a*b
    add (smul δ (sub (add R (mul T V)) (mul T (mul T V))))
      (mul (mul T T) (mul R (mul (mul Q G) (mul Q G)))) = R := by
  apply mat_ext <;> simp [add, sub, mul, diag, off, smul] <;> grind

theorem repeatedIndexVariance (m mi2 n q : Rat) :
    mi2*q*n*q = m*q*n*q*m+(mi2-m*m)*(q*n*q) := by grind

theorem twoMomentProducts (a b p c h k L : Rat) :
    (a*(c*L-h)) * p * (b*(c*L-k))
      = a*b*(c*c*L*L*p-c*L*(h*p+p*k)+h*p*k) := by grind

theorem maInterior {q a : Rat} (h : a*(1+q*q)=q) :
    q*q-a*(1+q*q)*q=0 ∧
    q-a*(1+q*q)=0 := by grind

theorem maJump {q a : Rat} (h : a*(1+q*q)=q) :
    (1-2*a*q)*(1+q*q)=1-q*q := by grind

theorem maBoundary {q a δ : Rat}
    (ha : a*(1+q*q)=q) (hd : δ*(1+q*q)=1-q*q) :
    a*(1-q*q)=q*δ := by grind

theorem maNoiseless {q a : Rat} (ha : a*(1+q*q)=q) :
    (1-a*q)*(1+q*q)=1 := by grind

theorem maGeometricNumerator (s : Rat) :
    s*(1-s*s)-s*s*(1-s) = s*(1-s) := by grind

theorem maSquaredLogDenominator {s δ : Rat} (h : δ*(1+s)=1-s) :
    δ*(1-s)*(1-s*s) = (1-s)*(1-s)*(1-s) := by grind

theorem halfSquareBound (u v : Rat) : (u+v)*(u+v) ≤ 2*(u*u+v*v) := by
  rcases (Rat.le_total : 0 ≤ u-v ∨ u-v ≤ 0) with h | h
  · have h' := Rat.mul_nonneg h h
    grind
  · have h' : 0 ≤ v-u := by grind
    have h'' := Rat.mul_nonneg h' h'
    grind

#print axioms scaledAdjugate
#print axioms parallelNumerator
#print axioms precisionDenominator
#print axioms fourTermResolve
#print axioms repeatedIndexVariance
#print axioms twoMomentProducts
#print axioms maInterior
#print axioms maJump
#print axioms maBoundary
#print axioms maNoiseless
#print axioms maGeometricNumerator
#print axioms maSquaredLogDenominator
#print axioms halfSquareBound

end HighSNR
