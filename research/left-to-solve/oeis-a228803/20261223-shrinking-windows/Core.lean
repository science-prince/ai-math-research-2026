import Std

set_option maxRecDepth 2048
set_option maxHeartbeats 3000000

namespace A228803ShortWindows

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def mm (x y : Mat) : Mat :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

def tr (x : Mat) : Int := x.a+x.d
def det (x : Mat) : Int := x.a*x.d-x.b*x.c
def smul (t : Int) (x : Mat) : Mat := ⟨t*x.a,t*x.b,t*x.c,t*x.d⟩
def msub (x y : Mat) : Mat := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def T (x : Int) : Mat := ⟨x,1,1,0⟩
def I : Mat := ⟨1,0,0,1⟩
def invT1 : Mat := ⟨0,1,1,-1⟩
def U (n : Int) : Mat := ⟨1,n,0,1⟩
def L (n : Int) : Mat := ⟨1,0,n,1⟩

theorem inverse_one : mm (T 1) invT1 = I ∧ mm invT1 (T 1) = I := by decide
theorem shear_identities : mm (T 2) invT1 = U 1 ∧ mm invT1 (T 2) = L 1 := by decide

theorem trace_shear (p : Int) : tr (mm (U p) (L 1)) = 2+p := by
  simp [tr,mm,U,L]
  omega

theorem mult_assoc (x y z : Mat) : mm (mm x y) z = mm x (mm y z) := by
  cases x
  cases y
  cases z
  simp only [mm, Mat.mk.injEq]
  constructor
  · grind
  · constructor
    · grind
    · constructor <;> grind

theorem det_mult (x y : Mat) : det (mm x y) = det x * det y := by
  simp only [det, mm]
  grind

theorem trace_cayley (x : Mat) :
    mm x x = msub (smul (tr x) x) (smul (det x) I) := by
  cases x
  simp only [mm,smul,tr,det,I,msub,Mat.mk.injEq]
  constructor
  · grind
  · constructor
    · grind
    · constructor <;> grind

def word : List Int → Mat
  | [] => I
  | x :: xs => mm (T x) (word xs)

theorem det_word (xs : List Int) : det (word xs) = (-1:Int)^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [word, det_mult, ih, List.length_cons, Int.pow_succ]
    simp [det, T]

/-- Cross-multiplied trace identity. TX and TY model x+x⁻¹ and y+y⁻¹. -/
theorem trace_separation_identity (x y tx ty : Rat)
    (hx : tx*x=x*x+1) (hy : ty*y=y*y+1) :
    (tx-ty)*x*y=(x-y)*(x*y-1) := by
  grind

/-- No denominator or division rules assumed: integral traces pin a rational gap. -/
theorem trace_integer_gap (x y : Rat) (tx ty : Int)
    (hx : (tx:Rat)*x=x*x+1) (hy : (ty:Rat)*y=y*y+1)
    (xypos : 0 < x*y) (difference : 0 ≤ x-y)
    (tracediff : 1 ≤ (tx:Rat)-(ty:Rat)) : 1 ≤ x-y := by
  have hEq := trace_separation_identity x y tx ty hx hy
  have hOne : 1*(x*y) ≤ ((tx:Rat)-(ty:Rat))*(x*y) :=
    Rat.mul_le_mul_of_nonneg_right tracediff (Rat.le_of_lt xypos)
  by_cases h : 1 ≤ x-y
  · exact h
  · have hlt : x-y<1 := by grind
    have hSmall : (x-y)*(x*y) < 1*(x*y) := Rat.mul_lt_mul_of_pos_right hlt xypos
    have expand : (x-y)*(x*y-1)=(x-y)*(x*y)-(x-y) := by grind
    grind

theorem disc_factor (p k : Int) :
    (2+p+p*p*k)^2-4 = p * (4 + p*(4*k+(1+p*k)^2)) := by
  grind

theorem cut_perturbation (b : Rat) (q : Nat) (e : Rat)
    (h : e*q ≤ b) (j : Nat) (hj : (j:Rat) < q)
    (he : 0 < e) : e*j < b := by
  have hlt := Rat.mul_lt_mul_of_pos_left hj he
  grind

theorem integer_column_unit (a b c d : Int) (hd : a*d-b*c = 1) :
    d*a + (-b)*c = 1 := by grind

theorem third_independent_trace_example :
    let B := word [1,1,2,2]
    tr B = 15 ∧ det B = 1 ∧ (tr B)^2-4 = 221 := by decide

theorem gold_pell_even_blocks :
    tr (word [1,1]) = 3 ∧ tr (word [2,2]) = 6 ∧
    (tr (word [1,1]))^2-4 = 5 ∧ (tr (word [2,2]))^2-4 = 32 := by decide

#print axioms inverse_one
#print axioms shear_identities
#print axioms trace_shear
#print axioms mult_assoc
#print axioms det_mult
#print axioms trace_cayley
#print axioms det_word
#print axioms trace_separation_identity
#print axioms trace_integer_gap
#print axioms disc_factor
#print axioms cut_perturbation
#print axioms integer_column_unit
#print axioms third_independent_trace_example
#print axioms gold_pell_even_blocks

end A228803ShortWindows
