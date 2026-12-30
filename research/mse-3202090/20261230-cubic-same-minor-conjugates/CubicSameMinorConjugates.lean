import Init

namespace CubicOrderCore

structure C where
  a : Int
  b : Int
  c : Int

def scalar (n : Int) : C := ⟨n, 0, 0⟩

def add (z w : C) : C := ⟨z.a + w.a, z.b + w.b, z.c + w.c⟩

def sub (z w : C) : C := ⟨z.a - w.a, z.b - w.b, z.c - w.c⟩

def mul (q : Int) (z w : C) : C :=
  ⟨z.a*w.a - q*(z.b*w.c + z.c*w.b),
   z.a*w.b + z.b*w.a + z.b*w.c + z.c*w.b - q*z.c*w.c,
   z.a*w.c + z.b*w.b + z.c*w.a + z.c*w.c⟩

inductive I where | i0 | i1 | i2

def matrix (q : Int) (z : C) : I → I → Int
  | .i0, .i0 => z.a
  | .i0, .i1 => -q*z.c
  | .i0, .i2 => -q*z.b
  | .i1, .i0 => z.b
  | .i1, .i1 => z.a + z.c
  | .i1, .i2 => z.b - q*z.c
  | .i2, .i0 => z.c
  | .i2, .i1 => z.b
  | .i2, .i2 => z.a + z.c

def matrixMul (A B : I → I → Int) (i j : I) : Int :=
  A i .i0 * B .i0 j + A i .i1 * B .i1 j + A i .i2 * B .i2 j

def norm (q : Int) (z : C) : Int :=
  z.a * ((z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b)
  + q*z.c*(z.b*(z.a+z.c) - (z.b-q*z.c)*z.c)
  - q*z.b*(z.b*z.b - (z.a+z.c)*z.c)

def adjFirst (q : Int) (z : C) : C :=
  ⟨(z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b,
   (z.b-q*z.c)*z.c - z.b*(z.a+z.c),
   z.b*z.b - (z.a+z.c)*z.c⟩

theorem eq_fields {x y : C} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) :
    x=y := by
  cases x
  cases y
  congr <;> assumption

theorem mul_assoc (q : Int) (x y z : C) :
    mul q (mul q x y) z = mul q x (mul q y z) := by
  apply eq_fields <;> simp only [mul] <;> grind

theorem mul_comm (q : Int) (x y : C) : mul q x y=mul q y x := by
  apply eq_fields <;> simp only [mul] <;> grind

theorem matrix_mul (q : Int) (x y : C) (i j : I) :
    matrix q (mul q x y) i j = matrixMul (matrix q x) (matrix q y) i j := by
  cases i <;> cases j <;> simp only [matrix,matrixMul,mul] <;> grind

theorem norm_mul (q : Int) (x y : C) :
    norm q (mul q x y) = norm q x * norm q y := by
  simp only [norm,mul]
  grind

theorem adjugate_check (q : Int) (z : C) :
    mul q z (adjFirst q z) = scalar (norm q z) := by
  apply eq_fields <;> simp only [adjFirst,norm,mul,scalar] <;> grind

theorem norm_dvd_of_const_dvd (q : Int) (z : C) (h : q ∣ z.a) : q ∣ norm q z := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d*((z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b)
   + z.c*(z.b*(z.a+z.c) - (z.b-q*z.c)*z.c)
   - z.b*(z.b*z.b - (z.a+z.c)*z.c), ?_⟩
  simp only [norm]
  grind

theorem residue_mul (q : Int) (x y : C) :
    q ∣ (mul q x y).a-x.a*y.a := by
  refine ⟨-(x.b*y.c+x.c*y.b), ?_⟩
  simp only [mul]
  grind

theorem cubic_factor (p q : Int) :
    mul q ⟨p,-1,0⟩ ⟨p*p-1,p,1⟩ = scalar (p*p*p-p+q) := by
  apply eq_fields <;> simp only [mul,scalar] <;> grind

theorem norm_beta_sign (q s : Int) (h : s=1 ∨ s = -1) :
    norm q ⟨s,1,0⟩ = -q := by
  rcases h with h|h <;> rw [h] <;> simp only [norm] <;> grind

theorem norm_common_denominator (q s : Int) (hs : s=1 ∨ s = -1) :
    norm q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) = q*q := by
  rw [norm_mul, norm_beta_sign q s hs]
  simp only [norm]
  grind

#print axioms mul_assoc
#print axioms mul_comm
#print axioms matrix_mul
#print axioms norm_mul
#print axioms adjugate_check
#print axioms norm_dvd_of_const_dvd
#print axioms residue_mul
#print axioms cubic_factor
#print axioms norm_beta_sign
#print axioms norm_common_denominator


def pow (q : Int) (z : C) : Nat → C
  | 0 => scalar 1
  | n+1 => mul q z (pow q z n)

theorem mul_add (q : Int) (x y z : C) :
    mul q x (add y z) = add (mul q x y) (mul q x z) := by
  apply eq_fields <;> simp only [mul,add] <;> grind

theorem mul_sub_left (q : Int) (x y z : C) :
    mul q (sub x y) z = sub (mul q x z) (mul q y z) := by
  apply eq_fields <;> simp only [mul,sub] <;> grind

theorem mul_sub_right (q : Int) (x y z : C) :
    mul q x (sub y z) = sub (mul q x y) (mul q x z) := by
  apply eq_fields <;> simp only [mul,sub] <;> grind

theorem mul_left_comm (q : Int) (x y z : C) :
    mul q x (mul q y z) = mul q y (mul q x z) := by
  rw [← mul_assoc, mul_comm q x y, mul_assoc]

theorem scalar_mul_scalar (q a b : Int) :
    mul q (scalar a) (scalar b) = scalar (a*b) := by
  apply eq_fields <;> simp [mul,scalar]

theorem mul_scalar_zero (q : Int) (x : C) :
    mul q x (scalar 0) = scalar 0 := by
  apply eq_fields <;> simp [mul,scalar]

theorem sub_self_zero (x : C) : sub x x = scalar 0 := by
  apply eq_fields <;> simp [sub,scalar]

theorem add_sub_telescope (x y z : C) :
    add (sub x y) (sub y z) = sub x z := by
  apply eq_fields <;> simp only [sub,add] <;> grind

theorem sub_sub_cancel (x y : C) : sub x (sub x y)=y := by
  apply eq_fields <;> simp only [sub] <;> grind

theorem pow_scalar (q a : Int) (n : Nat) :
    pow q (scalar a) n = scalar (a^n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [pow, ih, scalar_mul_scalar, Int.pow_succ]
    have e : a * a^n = a^n * a := Int.mul_comm _ _
    rw [e]

theorem norm_pow (q : Int) (x : C) (n : Nat) :
    norm q (pow q x n) = norm q x ^ n := by
  induction n with
  | zero => simp [pow,norm,scalar]
  | succ n ih =>
    rw [pow, norm_mul,ih,Int.pow_succ,Int.mul_comm]

theorem difference_of_powers (q : Int) (x y : C) (n : Nat) :
    ∃ w : C, mul q (sub x y) w = sub (pow q x n) (pow q y n) := by
  induction n with
  | zero =>
    refine ⟨scalar 0, ?_⟩
    rw [mul_scalar_zero]
    simp [pow,sub_self_zero]
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨add (pow q x n) (mul q y w), ?_⟩
    rw [mul_add, mul_sub_left, mul_left_comm q (sub x y) y w, hw, mul_sub_right]
    exact add_sub_telescope _ _ _

theorem int_mul_pow (a b : Int) (m : Nat) : (a*b)^m = a^m*b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]
    grind

theorem integral_unit_equation (p q s H : Int) (m : Nat)
    (he : p*p*p-p+q = q^m) (hs : p-s=q*H) :
    ∃ z : C, mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m := by
  obtain ⟨w, hw⟩ := difference_of_powers q (scalar (p-s)) ⟨-s,1,0⟩ m
  have d : sub (scalar (p-s)) ⟨-s,1,0⟩ = ⟨p,-1,0⟩ := by
    apply eq_fields <;> simp [sub,scalar]
  rw [d, pow_scalar] at hw
  refine ⟨sub (mul q (scalar (H^m)) ⟨p*p-1,p,1⟩) w, ?_⟩
  rw [mul_sub_right, mul_left_comm, cubic_factor, he, scalar_mul_scalar, hw]
  have hpow : H^m*q^m = (p-s)^m := by
    rw [hs, int_mul_pow, Int.mul_comm]
  rw [hpow, sub_sub_cancel]

theorem norm_p_minus_beta (p q : Int) :
    norm q ⟨p,-1,0⟩ = p*p*p-p+q := by
  simp only [norm]
  grind

theorem neg_pow_even (q : Int) (m : Nat) (hm : m%2=0) :
    (-q)^m = q^m := by
  let j := m/2
  have h : m=2*j := by unfold j; omega
  have h2 : (-q)^(2:Nat)=q^2 := by grind
  calc
    (-q)^m = (-q)^(2*j) := congrArg (fun n : Nat => (-q)^n) h
    _ = ((-q)^2)^j := Int.pow_mul
    _ = (q^2)^j := congrArg (fun y : Int => y^j) h2
    _ = q^(2*j) := Int.pow_mul.symm
    _ = q^m := congrArg (fun n : Nat => q^n) h.symm

theorem norm_integral_unit (p q s : Int) (m : Nat) (z : C)
    (hq : q≠0) (he : p*p*p-p+q = q^m) (hs : s=1 ∨ s = -1)
    (hm : m%2=0) (hz : mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m) :
    norm q z=1 := by
  have hs' : -s=1 ∨ -s = -1 := by rcases hs with h|h <;> omega
  have h := congrArg (norm q) hz
  rw [norm_mul,norm_p_minus_beta,he,norm_pow,norm_beta_sign q (-s) hs',neg_pow_even q m hm] at h
  have hn : q^m ≠ 0 := Int.pow_ne_zero hq
  apply Int.eq_of_mul_eq_mul_left hn
  simpa using h

#print axioms scalar_mul_scalar
#print axioms pow_scalar
#print axioms norm_pow
#print axioms difference_of_powers
#print axioms integral_unit_equation
#print axioms norm_integral_unit


theorem residue_pow (q : Int) (x : C) (m : Nat) :
    q ∣ (pow q x m).a - x.a^m := by
  induction m with
  | zero => simp [pow, scalar]
  | succ m ih =>
    rw [pow, Int.pow_succ]
    have s := residue_mul q x (pow q x m)
    have t := Int.dvd_mul_of_dvd_right (b := x.a) ih
    have e : (mul q x (pow q x m)).a-x.a^m*x.a =
        ((mul q x (pow q x m)).a-x.a*(pow q x m).a) +
        x.a*((pow q x m).a-x.a^m) := by grind
    rw [e]
    exact Int.dvd_add s t

theorem residue_cancel_sign (q s a z : Int) (hs : s=1 ∨ s = -1)
    (hsa : q ∣ a-s) (haz : q ∣ a*z-1) : q ∣ z-s := by
  have h1 := Int.dvd_mul_of_dvd_left (c := z) hsa
  have h2 := Int.dvd_sub haz h1
  have eq2 : (a*z-1)-(a-s)*z=s*z-1 := by grind
  rw [eq2] at h2
  have h3 := Int.dvd_mul_of_dvd_right (b := s) h2
  have eq3 : s*(s*z-1)=z-s := by rcases hs with h|h <;> rw [h] <;> grind
  exact eq3 ▸ h3

theorem residue_integral_unit (p q s : Int) (m : Nat) (z : C)
    (hs : s=1 ∨ s = -1) (hd : q ∣ p-s) (hm : m%2=0)
    (hz : mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m) : q ∣ z.a-s := by
  have h1 := residue_mul q ⟨p,-1,0⟩ z
  rw [hz] at h1
  change q ∣ (pow q ⟨-s,1,0⟩ m).a-p*z.a at h1
  have h2 := residue_pow q ⟨-s,1,0⟩ m
  change q ∣ (pow q ⟨-s,1,0⟩ m).a-(-s)^m at h2
  have signPow : (-s)^m=1 := by
    rw [neg_pow_even s m hm]
    rcases hs with h|h
    · rw [h]; exact Int.one_pow
    · rw [h,neg_pow_even 1 m hm]; exact Int.one_pow
  rw [signPow] at h2
  have h3 := Int.dvd_sub h2 h1
  have eq3 : ((pow q ⟨-s,1,0⟩ m).a-1) -
      ((pow q ⟨-s,1,0⟩ m).a-p*z.a) = p*z.a-1 := by grind
  rw [eq3] at h3
  exact residue_cancel_sign q s p z.a hs hd h3

theorem residue_of_inverse (q s : Int) (z w : C) (hs : s=1 ∨ s = -1)
    (hz : q ∣ z.a-s) (hzw : mul q z w = scalar 1) : q ∣ w.a-s := by
  have d := residue_mul q z w
  rw [hzw] at d
  change q ∣ 1-z.a*w.a at d
  have eq : 0-(1-z.a*w.a)=z.a*w.a-1 := by grind
  have d0 : q ∣ (0:Int) := Int.dvd_zero _
  have d1 := Int.dvd_sub d0 d
  rw [eq] at d1
  exact residue_cancel_sign q s z.a w.a hs hz d1

theorem norm_unit_shift_dvd (q s : Int) (z : C) (h : q ∣ z.a-s) :
    q ∣ norm q (sub z (scalar s)) := by
  exact norm_dvd_of_const_dvd q (sub z (scalar s)) h

#print axioms residue_pow
#print axioms residue_cancel_sign
#print axioms residue_integral_unit
#print axioms residue_of_inverse
#print axioms norm_unit_shift_dvd


theorem integral_unit_packet (p q s H : Int) (m : Nat)
    (hq : q≠0) (he : p*p*p-p+q = q^m) (hs : s=1 ∨ s= -1)
    (hd : p-s=q*H) (hm : m%2=0) :
    ∃ z w : C, mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m ∧
      mul q z w = scalar 1 ∧ norm q z=1 ∧
      q ∣ norm q (sub z (scalar s)) ∧ q ∣ norm q (sub w (scalar s)) := by
  obtain ⟨z,hz⟩ := integral_unit_equation p q s H m he hd
  have n := norm_integral_unit p q s m z hq he hs hm hz
  let w := adjFirst q z
  have zw : mul q z w = scalar 1 := by
    unfold w
    rw [adjugate_check,n]
  have zr := residue_integral_unit p q s m z hs ⟨H,hd⟩ hm hz
  have wr := residue_of_inverse q s z w hs zr zw
  exact ⟨z,w,hz,zw,n,norm_unit_shift_dvd q s z zr,norm_unit_shift_dvd q s w wr⟩

theorem norm_cleared_denominator (q s : Int) (z : C) (D : Nat)
    (hs : s=1 ∨ s= -1) :
    norm q (mul q (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) z)
      = q^(2*D) * norm q z := by
  rw [norm_mul,norm_pow,norm_common_denominator q s hs,Int.pow_mul]
  have h : q*q=q^2 := by grind
  rw [h]

#print axioms integral_unit_packet
#print axioms norm_cleared_denominator

section ConjugateBridge

variable {F : Type} [Lean.Grind.CommRing F]
attribute [local instance] Lean.Grind.Ring.intCast

def evalAt (a b c x : F) : F := a+b*x+c*x*x

def symmNorm (a b c s1 s2 s3 : F) : F :=
  a*a*a
  +a*a*(b*s1+c*(s1*s1-2*s2))
  +a*(b*b*s2+b*c*(s1*s2-3*s3)+c*c*(s2*s2-2*s1*s3))
  +s3*(b*b*b+b*b*c*s1+b*c*c*s2+c*c*c*s3)

theorem product_eval_symmetric (a b c x y z : F) :
    evalAt a b c x * evalAt a b c y * evalAt a b c z =
      symmNorm a b c (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  unfold evalAt symmNorm
  grind only

def normFormula (q a b c : F) : F :=
  a*((a+c)*(a+c)-(b-q*c)*b)
  +q*c*(b*(a+c)-(b-q*c)*c)
  -q*b*(b*b-(a+c)*c)

theorem product_eval_cubic (q a b c x y z : F)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -q) :
    evalAt a b c x * evalAt a b c y * evalAt a b c z = normFormula q a b c := by
  rw [product_eval_symmetric,h1,h2,h3]
  unfold symmNorm normFormula
  grind only

theorem eval_mul_generic (q a b c d e f x : F) (h : x*x*x-x+q=0) :
    evalAt (a*d-q*(b*f+c*e)) (a*e+b*d+b*f+c*e-q*c*f)
      (a*f+b*e+c*d+c*f) x = evalAt a b c x * evalAt d e f x := by
  have G :
      evalAt (a*d-q*(b*f+c*e)) (a*e+b*d+b*f+c*e-q*c*f)
        (a*f+b*e+c*d+c*f) x - evalAt a b c x * evalAt d e f x
        = -(b*f+c*e+c*f*x)*(x*x*x-x+q) := by unfold evalAt; grind only
  rw [h,Lean.Grind.Semiring.mul_zero] at G
  grind only

def evalInt (z : C) (x : F) : F :=
  evalAt (z.a:F) (z.b:F) (z.c:F) x

theorem evalInt_mul (q : Int) (z w : C) (x : F) (h : x*x*x-x+(q:F)=0) :
    evalInt (mul q z w) x=evalInt z x * evalInt w x := by
  simp only [evalInt,mul,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_add]
  exact eval_mul_generic _ _ _ _ _ _ _ _ h

theorem evalInt_norm (q : Int) (a : C) (x y z : F)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F)) :
    evalInt a x * evalInt a y * evalInt a z = (norm q a : F) := by
  simp only [evalInt,norm,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_add]
  exact product_eval_cubic _ _ _ _ _ _ _ h1 h2 h3

theorem explicit_cubic_symmetric (q u v w : F)
    (hc : u*u*u-u=q) (hs : v+w=u) (hp : v*w=u*u-1) :
    (-u)+v+w=0 ∧ (-u)*v+(-u)*w+v*w= -1 ∧ (-u)*v*w= -q := by
  grind only

/-- If the same cleared element is evaluated at three roots, its integer
    norm is the product of the three cleared values. -/
theorem cleared_minor_norm_product (q s : Int) (D : Nat) (a : C) (x y z d1 d2 d3 : F)
    (hs : s=1 ∨ s= -1)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hx : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) x*d1=evalInt a x)
    (hy : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) y*d2=evalInt a y)
    (hz : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) z*d3=evalInt a z) :
    ((q ^ (2*D) : Int):F)*(d1*d2*d3)=(norm q a:F) := by
  let den := pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D
  have dn : norm q den=q^(2*D) := by
    change norm q (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D)=q^(2*D)
    rw [norm_pow,norm_common_denominator q s hs,Int.pow_mul]
    have sq : q*q=q^2 := by grind only
    rw [sq]
  have Hden := evalInt_norm q den x y z h1 h2 h3
  rw [dn] at Hden
  rw [←Hden,←evalInt_norm q a x y z h1 h2 h3,←hx,←hy,←hz]
  change _ = evalInt den x*d1*(evalInt den y*d2)*(evalInt den z*d3)
  grind only

end ConjugateBridge

section FieldBridge

variable {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem quadratic_three_roots_zero (a b c x y z : F)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : evalAt a b c x=0) (hy : evalAt a b c y=0) (hz : evalAt a b c z=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  unfold evalAt at hx hy hz
  have p1 : (x-y)*(b+c*(x+y))=0 := by grind only
  have p2 : (x-z)*(b+c*(x+z))=0 := by grind only
  have e1 : b+c*(x+y)=0 := by
    rcases Lean.Grind.Field.of_mul_eq_zero p1 with h|h
    · exact False.elim (hxy (by grind only))
    · exact h
  have e2 : b+c*(x+z)=0 := by
    rcases Lean.Grind.Field.of_mul_eq_zero p2 with h|h
    · exact False.elim (hxz (by grind only))
    · exact h
  have p3 : c*(y-z)=0 := by grind only
  rcases Lean.Grind.Field.of_mul_eq_zero p3 with h|h
  · grind only
  · exact False.elim (hyz (by grind only))

theorem norm_num_nonzero_natAbs (q : Int) (a : C) (t v : F)
    (hf : t*v=(norm q a:F)) (ht : t≠0) (hv : v≠0) :
    1≤(norm q a).natAbs := by
  apply Nat.succ_le_of_lt
  apply Int.natAbs_pos.mpr
  intro h
  rw [h,Lean.Grind.Ring.intCast_zero] at hf
  exact (Lean.Grind.Field.of_mul_eq_zero hf).elim ht hv

end FieldBridge

#print axioms product_eval_symmetric
#print axioms product_eval_cubic
#print axioms eval_mul_generic
#print axioms evalInt_mul
#print axioms evalInt_norm
#print axioms explicit_cubic_symmetric
#print axioms cleared_minor_norm_product
#print axioms quadratic_three_roots_zero
#print axioms norm_num_nonzero_natAbs

theorem odd_cubic_ratio_forces_even (q a b : Int) (hq : q%2=1)
    (h : a*a*a-a*(b*b)=q*(b*b*b)) : a%2=0 ∧ b%2=0 := by
  have p := congrArg (fun z : Int => z%2) h
  have ac : (a*a*a)%2=(((a%2)*(a%2))%2)*(a%2)%2 := by
    rw [Int.mul_emod (a*a) a,Int.mul_emod a a]
  have bc : (b*b*b)%2=(((b%2)*(b%2))%2)*(b%2)%2 := by
    rw [Int.mul_emod (b*b) b,Int.mul_emod b b]
  change (a*a*a-a*(b*b))%2=(q*(b*b*b))%2 at p
  rw [Int.sub_emod,ac,Int.mul_emod a (b*b),Int.mul_emod b b,Int.mul_emod q (b*b*b),bc,hq] at p
  have ar : a%2=0 ∨ a%2=1 := by omega
  have br : b%2=0 ∨ b%2=1 := by omega
  rcases ar with ea|ea <;> rcases br with eb|eb <;> simp [ea,eb] at p ⊢

/-- A rational root is excluded by homogeneous parity and descent, not by
    assuming the rational root theorem or using a number-field package. -/
theorem no_odd_cubic_rational_ratio (q a b : Int) (hq : q%2=1) (hb : b≠0) :
    a*a*a-a*(b*b)≠q*(b*b*b) := by
  have aux (n : Nat) : ∀ a b : Int, 0<b.natAbs → b.natAbs=n →
        a*a*a-a*(b*b)=q*(b*b*b) → False := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b bp hn eq
      obtain ⟨ea,eb⟩ := odd_cubic_ratio_forces_even q a b hq eq
      let A := a/2
      let B := b/2
      have hA : 2*A=a := by dsimp [A]; omega
      have hB : 2*B=b := by dsimp [B]; omega
      have hn' : 2*B.natAbs=n := by
        rw [←hn,←hB,Int.natAbs_mul]
        rfl
      have ep := eq
      rw [←hA,←hB] at ep
      have eq' : A*A*A-A*(B*B)=q*(B*B*B) := by grind only
      exact ih B.natAbs (by omega) A B (by omega) rfl eq'
  intro eq
  exact aux b.natAbs a b (Int.natAbs_pos.mpr hb) rfl eq

section RootEvalInjective

variable {F : Type} [Lean.Grind.CommRing F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem no_int_linear_relation_at_odd_cubic_root (q a b : Int) (x : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hb : b≠0) (hx : x*x*x-x+(q:F)=0) :
    (a:F)+(b:F)*x≠0 := by
  intro hl
  have eq : (a:F)*(a:F)*(a:F)-(a:F)*((b:F)*(b:F)) =
      (q:F)*((b:F)*(b:F)*(b:F)) := by
    have hh : ((b:F)*x)*((b:F)*x)*((b:F)*x) -
        ((b:F)*x)*((b:F)*(b:F))+(q:F)*((b:F)*(b:F)*(b:F))=0 := by
      grind only
    have hr : (b:F)*x= -(a:F) := by grind only
    rw [hr] at hh
    grind only
  apply no_odd_cubic_rational_ratio q a b hq hb
  apply hci
  simpa only [Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul] using eq

/-- For every root, quadratic coefficient evaluation has trivial kernel
    directly. This is stronger than joint injectivity at all three roots. -/
theorem evalInt_zero_at_odd_cubic_root (q : Int) (z : C) (x : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hx : x*x*x-x+(q:F)=0)
    (he : evalInt z x=0) : z=scalar 0 := by
  by_cases hc : z.c=0
  · have hl : (z.a:F)+(z.b:F)*x=0 := by
      simpa only [evalInt,evalAt,hc,Lean.Grind.Ring.intCast_zero,
        Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero] using he
    by_cases hb : z.b=0
    · have ha : z.a=0 := hci (by
        simpa only [hb,Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.zero_mul,
          Lean.Grind.Semiring.add_zero] using hl)
      exact eq_fields ha hb hc
    · exact False.elim (no_int_linear_relation_at_odd_cubic_root q z.a z.b x hci hq hb hx hl)
  · let L := z.b*z.b-z.a*z.c-z.c*z.c
    let M := z.a*z.b+z.c*z.c*q
    have hf : (M:F)+(L:F)*x=0 := by
      have hid : (z.c:F)*(z.c:F)*(x*x*x-x+(q:F))-
          ((z.c:F)*x-(z.b:F))*evalInt z x=(M:F)+(L:F)*x := by
        simp only [M,L,evalInt,evalAt,Lean.Grind.Ring.intCast_add,
          Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul]
        grind only
      rw [hx,he] at hid
      grind only
    by_cases hL : L=0
    · have hM : M=0 := hci (by
        simpa only [hL,Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.zero_mul,
          Lean.Grind.Semiring.add_zero] using hf)
      have sat : z.b*z.b*z.b-z.b*(z.c*z.c)=(-q)*(z.c*z.c*z.c) := by
        have e : z.b*L+z.c*M =
            z.b*z.b*z.b-z.b*(z.c*z.c)+q*(z.c*z.c*z.c) := by
          simp only [L,M]
          grind only
        rw [hL,hM] at e
        grind only
      exact False.elim (no_odd_cubic_rational_ratio (-q) z.b z.c (by simpa using hq) hc sat)
    · exact False.elim (no_int_linear_relation_at_odd_cubic_root q M L x hci hq hL hx hf)

theorem evalInt_odd_cubic_injective (q : Int) (x : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hx : x*x*x-x+(q:F)=0) :
    Function.Injective (fun z : C => evalInt z x) := by
  intro a b h
  change evalInt a x=evalInt b x at h
  have e : evalInt (sub a b) x=0 := by
    have s : evalInt (sub a b) x=evalInt a x-evalInt b x := by
      simp only [evalInt,evalAt,sub,Lean.Grind.Ring.intCast_sub]
      grind only
    rw [s,h]
    grind only
  have a0 := evalInt_zero_at_odd_cubic_root q (sub a b) x hci hq hx e
  apply eq_fields
  · have w := congrArg C.a a0
    change a.a-b.a=0 at w
    omega
  · have w := congrArg C.b a0
    change a.b-b.b=0 at w
    omega
  · have w := congrArg C.c a0
    change a.c-b.c=0 at w
    omega

end RootEvalInjective

#print axioms odd_cubic_ratio_forces_even
#print axioms no_odd_cubic_rational_ratio
#print axioms no_int_linear_relation_at_odd_cubic_root
#print axioms evalInt_zero_at_odd_cubic_root
#print axioms evalInt_odd_cubic_injective

section SameClearedMinor

variable {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem evalInt_scalar_zero (x : F) : evalInt (scalar 0) x=0 := by
  simp only [evalInt,scalar,evalAt,Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]

/-- A nonzero first evaluation of one cleared minor forces the other two
    evaluations nonzero and gives the nonzero integer numerator. -/
theorem one_minor_all_conjugates (q s : Int) (D : Nat) (a : C) (x y z d1 d2 d3 : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hs : s=1 ∨ s= -1)
    (hx0 : x*x*x-x+(q:F)=0) (hy0 : y*y*y-y+(q:F)=0) (hz0 : z*z*z-z+(q:F)=0)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hx : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) x*d1=evalInt a x)
    (hy : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) y*d2=evalInt a y)
    (hz : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) z*d3=evalInt a z)
    (h01 : d1≠0) :
    d2≠0 ∧ d3≠0 ∧ 1≤(norm q a).natAbs ∧
      ((q ^ (2*D) : Int):F)*(d1*d2*d3)=(norm q a:F) := by
  let B := pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D
  have hqn : q≠0 := by omega
  have eqB : norm q B=q^(2*D) := by
    change norm q (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D)=q^(2*D)
    rw [norm_pow,norm_common_denominator q s hs,Int.pow_mul]
    have sq : q*q=q^2 := by grind only
    rw [sq]
  have hB0 : evalInt B x≠0 := by
    intro h
    have e := evalInt_zero_at_odd_cubic_root q B x hci hq hx0 h
    rw [e] at eqB
    have t : norm q (scalar 0)=0 := by simp [norm,scalar]
    rw [t] at eqB
    exact Int.pow_ne_zero hqn eqB.symm
  have ha : a≠scalar 0 := by
    intro h
    rw [h,evalInt_scalar_zero] at hx
    exact (Lean.Grind.Field.of_mul_eq_zero hx).elim hB0 h01
  have h02 : d2≠0 := by
    intro h
    rw [h,Lean.Grind.Semiring.mul_zero] at hy
    exact ha (evalInt_zero_at_odd_cubic_root q a y hci hq hy0 hy.symm)
  have h03 : d3≠0 := by
    intro h
    rw [h,Lean.Grind.Semiring.mul_zero] at hz
    exact ha (evalInt_zero_at_odd_cubic_root q a z hci hq hz0 hz.symm)
  have eq := cleared_minor_norm_product q s D a x y z d1 d2 d3 hs h1 h2 h3 hx hy hz
  refine ⟨h02,h03,norm_num_nonzero_natAbs q a _ _ eq ?_ ?_,eq⟩
  · intro e
    exact Int.pow_ne_zero hqn (hci (e.trans (Lean.Grind.Ring.intCast_zero).symm))
  · intro e
    rcases Lean.Grind.Field.of_mul_eq_zero e with f|f
    · exact (Lean.Grind.Field.of_mul_eq_zero f).elim h01 h02
    · exact h03 f

end SameClearedMinor

#print axioms evalInt_scalar_zero
#print axioms one_minor_all_conjugates

end CubicOrderCore
