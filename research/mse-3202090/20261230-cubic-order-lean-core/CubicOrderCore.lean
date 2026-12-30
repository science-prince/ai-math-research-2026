import Lean.Elab.Tactic.Grind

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

end CubicOrderCore
