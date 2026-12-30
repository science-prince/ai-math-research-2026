import Init

namespace CubicOrderCore

set_option maxHeartbeats 100000
set_option maxRecDepth 2200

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

def norm (q : Int) (z : C) : Int :=
  z.a * ((z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b)
  + q*z.c*(z.b*(z.a+z.c) - (z.b-q*z.c)*z.c)
  - q*z.b*(z.b*z.b - (z.a+z.c)*z.c)

theorem eq_fields {x y : C} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) :
    x=y := by
  cases x
  cases y
  congr <;> assumption

theorem norm_mul (q : Int) (x y : C) :
    norm q (mul q x y) = norm q x * norm q y := by
  simp only [norm,mul]
  grind

theorem norm_beta_sign (q s : Int) (h : s=1 ∨ s = -1) :
    norm q ⟨s,1,0⟩ = -q := by
  rcases h with h|h <;> rw [h] <;> simp only [norm] <;> grind

theorem norm_common_denominator (q s : Int) (hs : s=1 ∨ s = -1) :
    norm q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) = q*q := by
  rw [norm_mul, norm_beta_sign q s hs]
  simp only [norm]
  grind

def pow (q : Int) (z : C) : Nat → C
  | 0 => scalar 1
  | n+1 => mul q z (pow q z n)

theorem norm_pow (q : Int) (x : C) (n : Nat) :
    norm q (pow q x n) = norm q x ^ n := by
  induction n with
  | zero => simp [pow,norm,scalar]
  | succ n ih =>
    rw [pow, norm_mul,ih,Int.pow_succ,Int.mul_comm]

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

structure MinorTerm where
  coeff : Int
  uexp : Nat
  aexp : Nat

def clearTerm (q : Int) (U A B : C) (nmin D : Nat) (t : MinorTerm) : C :=
  mul q (mul q (mul q (scalar t.coeff) (pow q U t.uexp))
    (pow q A (t.aexp-nmin))) (pow q B (D-(t.aexp-nmin)))

def clearTermList (q : Int) (U A B : C) (nmin D : Nat) : List MinorTerm → C
  | [] => scalar 0
  | t::ts => add (clearTerm q U A B nmin D t) (clearTermList q U A B nmin D ts)

section ClearList

variable {F : Type} [Lean.Grind.CommRing F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem evalInt_add (z w : C) (x : F) : evalInt (add z w) x=evalInt z x+evalInt w x := by
  simp only [evalInt,evalAt,add,Lean.Grind.Ring.intCast_add]
  grind only

theorem evalInt_scalar (a : Int) (x : F) : evalInt (scalar a) x=(a:F) := by
  simp only [evalInt,evalAt,scalar,Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]

theorem evalInt_pow (q : Int) (z : C) (x : F) (hx : x*x*x-x+(q:F)=0) (n : Nat) :
    evalInt (pow q z n) x=(evalInt z x)^n := by
  induction n with
  | zero => simp only [pow,evalInt_scalar,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero]
  | succ n ih =>
    rw [pow,evalInt_mul q _ _ _ hx,ih,Lean.Grind.Semiring.pow_succ]
    grind only

def termValue (U alpha : F) (t : MinorTerm) : F :=
  (t.coeff:F)*U^t.uexp*alpha^t.aexp

def termValueList (U alpha : F) : List MinorTerm → F
  | [] => 0
  | t::ts => termValue U alpha t+termValueList U alpha ts

theorem clearTerm_eval (q : Int) (U A B : C) (x alpha : F) (nmin D : Nat) (t : MinorTerm)
    (hx : x*x*x-x+(q:F)=0) (hr : alpha*evalInt B x=evalInt A x)
    (hl : nmin≤t.aexp) (hh : t.aexp≤nmin+D) :
    (evalInt B x)^D*termValue (evalInt U x) alpha t =
      alpha^nmin*evalInt (clearTerm q U A B nmin D t) x := by
  simp only [termValue,clearTerm,evalInt_mul q _ _ _ hx,evalInt_pow q _ _ hx,evalInt_scalar]
  let d := t.aexp-nmin
  have ea : alpha^t.aexp=alpha^nmin*alpha^d := by
    rw [←Lean.Grind.Semiring.pow_add]
    have e : nmin+d=t.aexp := by dsimp [d]; omega
    rw [e]
  have eb : (evalInt B x)^D=(evalInt B x)^d*(evalInt B x)^(D-d) := by
    rw [←Lean.Grind.Semiring.pow_add]
    have e : d+(D-d)=D := by dsimp [d]; omega
    rw [e]
  have er : alpha^d*(evalInt B x)^d=(evalInt A x)^d := by
    rw [←Lean.Grind.CommSemiring.mul_pow,hr]
  rw [ea,eb]
  change _ = alpha^nmin*((t.coeff:F)*(evalInt U x)^t.uexp*(evalInt A x)^d*(evalInt B x)^(D-d))
  rw [←er]
  grind only

/-- The same numerator C is computed without referring to the evaluation
    point x or to the associated ratio alpha. -/
theorem clearTermList_evaluation (q : Int) (U A B : C) (x alpha : F) (nmin D : Nat)
    (terms : List MinorTerm) (hx : x*x*x-x+(q:F)=0) (hr : alpha*evalInt B x=evalInt A x)
    (hR : ∀ t∈terms, nmin≤t.aexp ∧ t.aexp≤nmin+D) :
    (evalInt B x)^D*termValueList (evalInt U x) alpha terms =
      alpha^nmin*evalInt (clearTermList q U A B nmin D terms) x := by
  induction terms with
  | nil => simp only [termValueList,clearTermList,evalInt_scalar,Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.mul_zero]
  | cons t ts ih =>
    have ⟨hl,hh⟩ := hR t List.mem_cons_self
    simp only [termValueList,clearTermList,evalInt_add,Lean.Grind.Semiring.left_distrib]
    rw [clearTerm_eval q U A B x alpha nmin D t hx hr hl hh,
      ih (fun u hu => hR u (List.mem_cons_of_mem t hu))]

end ClearList

section ClearScaled

variable {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem clearTermList_normalized (q : Int) (U A B : C) (x alpha d : F) (nmin D : Nat)
    (terms : List MinorTerm) (hx : x*x*x-x+(q:F)=0) (hr : alpha*evalInt B x=evalInt A x)
    (hA : alpha≠0) (hR : ∀ t∈terms, nmin≤t.aexp ∧ t.aexp≤nmin+D)
    (hd : termValueList (evalInt U x) alpha terms=alpha^nmin*d) :
    evalInt (pow q B D) x*d=evalInt (clearTermList q U A B nmin D terms) x := by
  have e := clearTermList_evaluation q U A B x alpha nmin D terms hx hr hR
  rw [hd] at e
  rw [evalInt_pow q B x hx D]
  have eq : alpha^nmin*((evalInt B x)^D*d-
      evalInt (clearTermList q U A B nmin D terms) x)=0 := by grind only
  rcases Lean.Grind.Field.of_mul_eq_zero eq with ha|ha
  · exact False.elim (hA (Lean.Grind.Field.of_pow_eq_zero _ _ ha))
  · grind only

end ClearScaled

#print axioms evalInt_add
#print axioms evalInt_scalar
#print axioms evalInt_pow
#print axioms clearTerm_eval
#print axioms clearTermList_evaluation
#print axioms clearTermList_normalized

def combineTerms (a b : MinorTerm) : MinorTerm :=
  ⟨a.coeff*b.coeff,a.uexp+b.uexp,a.aexp+b.aexp⟩

def productTerm : List MinorTerm → MinorTerm
  | [] => ⟨1,0,0⟩
  | a::as => combineTerms a (productTerm as)

section DeterminantMonomialNorm

variable {F : Type} [Lean.Grind.Field F]
attribute [local instance] Lean.Grind.Ring.intCast

theorem termValue_mul (U alpha : F) (a b : MinorTerm) :
    termValue U alpha (combineTerms a b)=termValue U alpha a*termValue U alpha b := by
  simp only [termValue,combineTerms,Lean.Grind.Ring.intCast_mul,Lean.Grind.Semiring.pow_add]
  grind only

theorem termValue_product (U alpha : F) (terms : List MinorTerm) :
    termValue U alpha (productTerm terms) = (terms.map (termValue U alpha)).prod := by
  induction terms with
  | nil =>
    simp only [termValue,productTerm,List.map_nil,List.prod_nil,Lean.Grind.Ring.intCast_one,
      Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one]
  | cons t ts ih =>
    change termValue U alpha (combineTerms t (productTerm ts)) =
      termValue U alpha t*(ts.map (termValue U alpha)).prod
    rw [termValue_mul,ih]

/-- For a finite list of the actual determinant expansion's monomials, this
    arithmetic theorem constructs one integral numerator and compares the
    product of the original, unnormalized values at all three roots. -/
theorem determinant_monomial_norm (q s : Int) (U : C) (nmin D : Nat)
    (terms : List MinorTerm) (x y z ax ay az dx dy dz : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hs : s=1 ∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hR : ∀ t∈terms, nmin≤t.aexp ∧ t.aexp≤nmin+D)
    (hra : ax*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) x=evalInt (pow q ⟨-s,1,0⟩ 2) x)
    (hrb : ay*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) y=evalInt (pow q ⟨-s,1,0⟩ 2) y)
    (hrc : az*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) z=evalInt (pow q ⟨-s,1,0⟩ 2) z)
    (ha : termValueList (evalInt U x) ax terms=ax^nmin*dx)
    (hb : termValueList (evalInt U y) ay terms=ay^nmin*dy)
    (hc : termValueList (evalInt U z) az terms=az^nmin*dz)
    (hne : dx≠0) :
    let a := clearTermList q U (pow q ⟨-s,1,0⟩ 2) (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) nmin D terms
    dy≠0 ∧ dz≠0 ∧ 1≤(norm q a).natAbs ∧
      ((q^(2*D):Int):F)*
        (termValueList (evalInt U x) ax terms * termValueList (evalInt U y) ay terms *
          termValueList (evalInt U z) az terms)=(norm q a:F) := by
  let A := pow q ⟨-s,1,0⟩ 2
  let B := mul q ⟨0,1,0⟩ ⟨s,1,0⟩
  let a := clearTermList q U A B nmin D terms
  have hqn : q≠0 := by omega
  have ss : -s=1 ∨ -s= -1 := by rcases hs with h|h <;> rw [h] <;> decide
  have NA : norm q A=q*q := by
    change norm q (pow q ⟨-s,1,0⟩ 2)=q*q
    rw [norm_pow,norm_beta_sign q (-s) ss]
    grind only
  have NB : norm q B=q*q := norm_common_denominator q s hs
  have A0 (t : F) (ht : t*t*t-t+(q:F)=0) : evalInt A t≠0 := by
    intro hh
    have e := evalInt_zero_at_odd_cubic_root q A t hci hq ht hh
    rw [e] at NA
    have nz : norm q (scalar 0)=0 := by simp [norm,scalar]
    rw [nz] at NA
    exact Int.mul_ne_zero hqn hqn NA.symm
  have pn (t alpha : F) (ht : t*t*t-t+(q:F)=0)
      (h : alpha*evalInt B t=evalInt A t) : alpha≠0 := by
    intro he
    rw [he,Lean.Grind.Semiring.zero_mul] at h
    exact A0 t ht h.symm
  have c1 := clearTermList_normalized q U A B x ax dx nmin D terms hx hra (pn x ax hx hra) hR ha
  have c2 := clearTermList_normalized q U A B y ay dy nmin D terms hy hrb (pn y ay hy hrb) hR hb
  have c3 := clearTermList_normalized q U A B z az dz nmin D terms hz hrc (pn z az hz hrc) hR hc
  have cp := one_minor_all_conjugates q s D a x y z dx dy dz hci hq hs hx hy hz h1 h2 h3 c1 c2 c3 hne
  obtain ⟨nz2,nz3,normAbs,normEq⟩ := cp
  have ap := evalInt_norm q A x y z h1 h2 h3
  have bp := evalInt_norm q B x y z h1 h2 h3
  rw [NA] at ap
  rw [NB] at bp
  change ax*evalInt B x=evalInt A x at hra
  change ay*evalInt B y=evalInt A y at hrb
  change az*evalInt B z=evalInt A z at hrc
  have e : (ax*ay*az)*((q*q:Int):F) = ((q*q:Int):F) := by
    calc
      _ = (ax*ay*az)*(evalInt B x*evalInt B y*evalInt B z) :=
        congrArg (fun k : F => (ax*ay*az)*k) bp.symm
      _ = (ax*evalInt B x)*(ay*evalInt B y)*(az*evalInt B z) := by grind only
      _ = _ := by rw [hra,hrb,hrc,ap]
  have f : (ax*ay*az-1)*((q*q:Int):F)=0 := by grind only
  have alphaNorm : ax*ay*az=1 := by
    rcases Lean.Grind.Field.of_mul_eq_zero f with h|h
    · grind only
    · exact False.elim (Int.mul_ne_zero hqn hqn
        (hci (h.trans (Lean.Grind.Ring.intCast_zero).symm)))
  have alphaPow : ax^nmin*ay^nmin*az^nmin=1 := by
    rw [←Lean.Grind.CommSemiring.mul_pow,←Lean.Grind.CommSemiring.mul_pow,alphaNorm,
      Lean.Grind.Semiring.one_pow]
  have raw : termValueList (evalInt U x) ax terms*termValueList (evalInt U y) ay terms*
      termValueList (evalInt U z) az terms=dx*dy*dz := by
    rw [ha,hb,hc]
    calc
      _ = (ax^nmin*ay^nmin*az^nmin)*(dx*dy*dz) := by grind only
      _ = _ := by rw [alphaPow,Lean.Grind.Semiring.one_mul]
  refine ⟨nz2,nz3,normAbs,?_⟩
  rw [raw]
  exact normEq

end DeterminantMonomialNorm

#print axioms termValue_mul
#print axioms termValue_product
#print axioms determinant_monomial_norm

end CubicOrderCore
