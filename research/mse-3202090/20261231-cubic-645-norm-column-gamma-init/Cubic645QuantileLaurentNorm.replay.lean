
import Init

namespace CubicPermutationWindow

open Lean.Grind

structure MinorTerm where
  coeff : Int
  uexp : Nat
  aexp : Nat

def combineTerms (a b : MinorTerm) : MinorTerm :=
  ⟨a.coeff*b.coeff,a.uexp+b.uexp,a.aexp+b.aexp⟩

def productTerm : List MinorTerm → MinorTerm
  | [] => ⟨1,0,0⟩
  | a::as => combineTerms a (productTerm as)

theorem productTerm_aexp (l : List MinorTerm) :
    (productTerm l).aexp=(l.map MinorTerm.aexp).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [productTerm,combineTerms,List.map_cons,List.sum_cons,ih]

structure SignedPermutation (n : Nat) where
  fn : Fin n → Fin n
  inj : Function.Injective fn
  surj : Function.Surjective fn
  sign : Int

def entryTerm {n : Nat} (coef : Fin n → Fin n → Int) (ell r w : Fin n → Nat)
    (i j : Fin n) : MinorTerm := ⟨coef i j,ell i*r j,ell i*w j⟩

def permutationTerm {n : Nat} (coef : Fin n → Fin n → Int) (ell r w : Fin n → Nat)
    (p : SignedPermutation n) : MinorTerm :=
  combineTerms ⟨p.sign,0,0⟩
    (productTerm ((List.finRange n).map (fun i => entryTerm coef ell r w i (p.fn i))))

def exponentOf {n : Nat} (ell w : Fin n → Nat) (p : SignedPermutation n) : Nat :=
  ((List.finRange n).map (fun i => ell i*w (p.fn i))).sum

def doubledCenter {n : Nat} (L : Nat) (ell w : Fin n → Nat) (p : SignedPermutation n) : Int :=
  ((List.finRange n).map (fun i => (2*(ell i:Int)-(L:Int)+1)*(w (p.fn i):Int))).sum

def colSum {n : Nat} (w : Fin n → Nat) : Int :=
  ((List.finRange n).map (fun i => (w i:Int))).sum

theorem permutationTerm_exponent {n : Nat} (coef : Fin n → Fin n → Int) (ell r w : Fin n → Nat)
    (p : SignedPermutation n) : (permutationTerm coef ell r w p).aexp=exponentOf ell w p := by
  simp [permutationTerm,combineTerms,productTerm_aexp,exponentOf,entryTerm,List.map_map,Function.comp_def]

theorem sum_int_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.sum_cons,ih]
  | swap a b l => simp only [List.sum_cons]; grind only
  | trans f g hf hg => exact hf.trans hg

theorem finRange_perm {n : Nat} (p : SignedPermutation n) :
    ((List.finRange n).map p.fn).Perm (List.finRange n) := by
  have nr : (List.finRange n).Nodup := List.nodup_finRange n
  have nm : ((List.finRange n).map p.fn).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp nr).imp (fun hh he => hh (p.inj he))
  apply (List.perm_ext_iff_of_nodup nm nr).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange i,?_⟩
  intro _
  obtain ⟨j,e⟩ := p.surj i
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,e⟩

theorem int_sum_fin_perm {n : Nat} (f : Fin n → Int) (p : SignedPermutation n) :
    ((List.finRange n).map (fun i => f (p.fn i))).sum=((List.finRange n).map f).sum := by
  simpa only [List.map_map,Function.comp_def] using sum_int_perm ((finRange_perm p).map f)

theorem int_cast_nat_sum (s : List Nat) : (s.sum:Int)=(s.map fun n : Nat => (n:Int)).sum := by
  induction s with
  | nil => rfl
  | cons n s ih => simp only [List.sum_cons,List.map_cons,Int.natCast_add,ih]

theorem int_sum_linear {A : Type} (s : List A) (f g : A → Int) (a b : Int) :
    (s.map (fun x => a*f x+b*g x)).sum=a*(s.map f).sum+b*(s.map g).sum := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

/-- Exact removal of the same weighted column center for every permutation. -/
theorem exponent_center_identity {n : Nat} (L : Nat) (ell w : Fin n → Nat)
    (p : SignedPermutation n) :
    2*(exponentOf ell w p:Int)=doubledCenter L ell w p+((L:Int)-1)*colSum w := by
  unfold exponentOf doubledCenter colSum
  have e (i : Fin n) :
      (2*(ell i:Int)-(L:Int)+1)*(w (p.fn i):Int)=
        2*((ell i*w (p.fn i):Nat):Int)+(1-(L:Int))*(w (p.fn i):Int) := by
    rw [Int.natCast_mul]
    grind only
  simp only [int_cast_nat_sum,List.map_map,Function.comp_def,e,int_sum_linear]
  rw [int_sum_fin_perm (fun i : Fin n => (w i:Int)) p]
  grind only

theorem min_nat_on_nonempty {α : Type} (f : α → Nat) (l : List α) (hn : l≠[]) :
    ∃ a∈l, ∀ b∈l, f a≤f b := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      exact ⟨a,List.mem_cons_self,by simp⟩
    · obtain ⟨z,hz,ht⟩ := ih e
      by_cases le : f a≤f z
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · exact Nat.le_refl _
        · exact Nat.le_trans le (ht b hh)
      · refine ⟨z,List.mem_cons_of_mem a hz,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · omega
        · exact ht b hh

theorem max_nat_on_nonempty {α : Type} (f : α → Nat) (l : List α) (hn : l≠[]) :
    ∃ a∈l, ∀ b∈l, f b≤f a := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      exact ⟨a,List.mem_cons_self,by simp⟩
    · obtain ⟨z,hz,ht⟩ := ih e
      by_cases le : f z≤f a
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · exact Nat.le_refl _
        · exact Nat.le_trans (ht b hh) le
      · refine ⟨z,List.mem_cons_of_mem a hz,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · omega
        · exact ht b hh

/-- With a bound cap on the absolute doubled center, the actual
    exponent spread of the whole permutation list is at most cap. -/
theorem permutation_exponent_window {n : Nat} (coef : Fin n → Fin n → Int)
    (L cap : Nat) (ell r w : Fin n → Nat) (perms : List (SignedPermutation n))
    (hne : perms≠[])
    (hc : ∀ p∈perms, -(cap:Int)≤doubledCenter L ell w p ∧ doubledCenter L ell w p≤(cap:Int)) :
    ∃ nmin D : Nat, D≤cap ∧
      ∀ t∈perms.map (permutationTerm coef ell r w), nmin≤t.aexp ∧ t.aexp≤nmin+D := by
  obtain ⟨p,hp,hlo⟩ := min_nat_on_nonempty (exponentOf ell w) perms hne
  obtain ⟨q,hq,hhi⟩ := max_nat_on_nonempty (exponentOf ell w) perms hne
  have yp := exponent_center_identity L ell w p
  have yq := exponent_center_identity L ell w q
  have cp := (hc p hp).1
  have cq := (hc q hq).2
  have l := hlo q hq
  refine ⟨exponentOf ell w p,exponentOf ell w q-exponentOf ell w p,by omega,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  rw [permutationTerm_exponent]
  exact ⟨hlo v hv,by have h:=hhi v hv; omega⟩


/-- The squared form avoids square roots and all rounding of the capacity. -/
theorem permutation_exponent_squared_window {n : Nat} (coef : Fin n → Fin n → Int)
    (L : Nat) (capacity : Int) (ell r w : Fin n → Nat) (perms : List (SignedPermutation n))
    (hne : perms≠[])
    (hc : ∀ p∈perms, 36*(doubledCenter L ell w p)^2 ≤ capacity) :
    ∃ nmin D : Nat, 36*(D:Int)^2≤capacity ∧
      ∀ t∈perms.map (permutationTerm coef ell r w), nmin≤t.aexp ∧ t.aexp≤nmin+D := by
  obtain ⟨p,hp,hlo⟩ := min_nat_on_nonempty (exponentOf ell w) perms hne
  obtain ⟨q,hq,hhi⟩ := max_nat_on_nonempty (exponentOf ell w) perms hne
  let D := exponentOf ell w q-exponentOf ell w p
  let P := doubledCenter L ell w p
  let Q := doubledCenter L ell w q
  have hP := exponent_center_identity L ell w p
  have hQ := exponent_center_identity L ell w q
  have hPQ : exponentOf ell w p≤exponentOf ell w q := hlo q hq
  have d : 2*(D:Int)=Q-P := by dsimp [D,P,Q]; omega
  have bp : 36*P^2≤capacity := hc p hp
  have bq : 36*Q^2≤capacity := hc q hq
  have nz : 0≤36*(Q+P)^2 := Int.mul_nonneg (by decide) (Int.sq_nonneg _)
  have pair : 4*(36*(D:Int)^2)=2*(36*Q^2)+2*(36*P^2)-36*(Q+P)^2 := by
    have ed : (2*(D:Int))^2=(Q-P)^2 := congrArg (fun k : Int => k^2) d
    grind only
  refine ⟨exponentOf ell w p,D,by omega,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  rw [permutationTerm_exponent]
  exact ⟨hlo v hv,by have h := hhi v hv; dsimp [D]; omega⟩

section FieldExpansion

variable {F : Type} [Field F]
attribute [local instance] Ring.intCast

def monomialValue (U alpha : F) (t : MinorTerm) : F := (t.coeff:F)*U^t.uexp*alpha^t.aexp

theorem value_combine (U alpha : F) (a b : MinorTerm) :
    monomialValue U alpha (combineTerms a b)=monomialValue U alpha a*monomialValue U alpha b := by
  simp only [monomialValue,combineTerms,Ring.intCast_mul,Semiring.pow_add]
  grind only

theorem value_product (U alpha : F) (l : List MinorTerm) :
    monomialValue U alpha (productTerm l)=(l.map (monomialValue U alpha)).prod := by
  induction l with
  | nil => simp only [monomialValue,productTerm,List.map_nil,List.prod_nil,Ring.intCast_one,
      Semiring.pow_zero,Semiring.mul_one]
  | cons t ts ih =>
    change monomialValue U alpha (combineTerms t (productTerm ts)) =
      monomialValue U alpha t*(ts.map (monomialValue U alpha)).prod
    rw [value_combine,ih]

/-- A Leibniz product over one permutation becomes an actual integer
    coefficient and two powers. The sign is kept, not discarded. -/
theorem permutation_monomial_value {n : Nat} (coef : Fin n → Fin n → Int)
    (ell r w : Fin n → Nat) (U alpha : F) (p : SignedPermutation n) :
    monomialValue U alpha (permutationTerm coef ell r w p) =
      (p.sign:F)*((List.finRange n).map
        (fun i => (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod := by
  unfold permutationTerm
  rw [value_combine,value_product]
  simp only [monomialValue,entryTerm,Semiring.pow_zero,Semiring.mul_one,List.map_map,Function.comp_def]


theorem signed_permutation_sum_value {n : Nat} (coef : Fin n → Fin n → Int)
    (ell r w : Fin n → Nat) (U alpha : F) (ps : List (SignedPermutation n)) :
    ((ps.map (permutationTerm coef ell r w)).map (monomialValue U alpha)).sum =
      (ps.map (fun p => (p.sign:F)*((List.finRange n).map
        (fun i => (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod)).sum := by
  simp only [List.map_map,Function.comp_def,permutation_monomial_value]

end FieldExpansion

#print axioms productTerm_aexp
#print axioms permutationTerm_exponent
#print axioms finRange_perm
#print axioms int_sum_fin_perm
#print axioms int_cast_nat_sum
#print axioms int_sum_linear
#print axioms exponent_center_identity
#print axioms min_nat_on_nonempty
#print axioms max_nat_on_nonempty
#print axioms permutation_exponent_window
#print axioms permutation_exponent_squared_window
#print axioms value_combine
#print axioms value_product
#print axioms permutation_monomial_value
#print axioms signed_permutation_sum_value

end CubicPermutationWindow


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


namespace CubicCanonicalNorm

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

def toNormTerm (t : CubicPermutationWindow.MinorTerm) : CubicOrderCore.MinorTerm :=
  ⟨t.coeff,t.uexp,t.aexp⟩

section FieldBridge

variable {F : Type} [Field F]

theorem converted_term_sum (U alpha : F) (ts : List CubicPermutationWindow.MinorTerm) :
    CubicOrderCore.termValueList U alpha (ts.map toNormTerm) =
      (ts.map (CubicPermutationWindow.monomialValue U alpha)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,CubicOrderCore.termValueList,CubicOrderCore.termValue,
      CubicPermutationWindow.monomialValue,toNormTerm,ih]

def signedArrayValue {n : Nat} (coef : Fin n→Fin n→Int) (ell r w : Fin n→Nat)
    (U alpha : F) (ps : List (CubicPermutationWindow.SignedPermutation n)) : F :=
  (ps.map (fun p => (p.sign:F)*((List.finRange n).map (fun i =>
    (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod)).sum

theorem value_is_converted_monomial_sum {n : Nat} (coef : Fin n→Fin n→Int)
    (ell r w : Fin n→Nat) (U alpha : F) (ps : List (CubicPermutationWindow.SignedPermutation n)) :
    CubicOrderCore.termValueList U alpha
      ((ps.map (CubicPermutationWindow.permutationTerm coef ell r w)).map toNormTerm) =
      signedArrayValue coef ell r w U alpha ps := by
  rw [converted_term_sum,CubicPermutationWindow.signed_permutation_sum_value]
  rfl

theorem pow_nonzero_of_nonzero (z : F) (h : z≠0) (n : Nat) : z^n≠0 := by
  induction n with
  | zero =>
    simp only [Semiring.pow_zero]
    exact Ne.symm Field.zero_ne_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    intro h0
    rcases Field.of_mul_eq_zero h0 with e|e
    · exact ih e
    · exact h e


end FieldBridge

end CubicCanonicalNorm


namespace Cubic645Quantile

def floorPrefix (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => floorPrefix s n + n/s

def corrected (n s r : Int) : Int :=
  n*n-s*n+r*(s-r)

private theorem ordinary_step (n s r : Int) :
    corrected (n+1) s (r+1) = corrected n s r + 2*(n-r) := by
  unfold corrected
  grind only

private theorem wrap_step (n s : Int) :
    corrected (n+1) s 0 = corrected n s (s-1) + 2*(n-(s-1)) := by
  unfold corrected
  grind only

theorem floorPrefix_eq_rangeSum (s n : Nat) :
    floorPrefix s n=((List.range n).map (fun j=>j/s)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [floorPrefix,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih]

theorem floorPrefix_identity (s n : Nat) (hs : 0<s) :
    2*(s:Int)*(floorPrefix s n:Int) =
      corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) := by
  induction n with
  | zero => simp [floorPrefix,corrected]
  | succ n ih =>
    have qn : (s:Int)*↑(n/s : Nat)+↑(n%s : Nat)=(n:Int) := by
      simpa only [Int.natCast_add,Int.natCast_mul] using
        congrArg (fun v : Nat => (v:Int)) (Nat.div_add_mod n s)
    have hmod : (n+1)%s=(n%s+1)%s := (Nat.mod_add_mod n s 1).symm
    change 2*(s:Int)*↑(floorPrefix s n+n/s : Nat) =
      corrected (↑(n+1 : Nat):Int) (s:Int) (↑((n+1)%s : Nat):Int)
    simp only [Int.natCast_add,Int.natCast_one]
    calc
      _ = 2*(s:Int)*(floorPrefix s n:Int) + 2*((n:Int)-(↑(n%s : Nat):Int)) := by
        rw [←qn]
        grind only
      _ = corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) +
            2*((n:Int)-(↑(n%s : Nat):Int)) := by rw [ih]
      _ = _ := by
        by_cases hc : n%s+1<s
        · have eq : (n+1)%s=n%s+1 := hmod.trans (Nat.mod_eq_of_lt hc)
          rw [eq,Int.natCast_add_one]
          exact (ordinary_step (n:Int) (s:Int) (↑(n%s : Nat):Int)).symm
        · have hm := Nat.mod_lt n hs
          have eq0 : n%s+1=s := by omega
          have eq : (n+1)%s=0 := by rw [hmod,eq0,Nat.mod_self]
          have z : (↑(n%s : Nat):Int)=(s:Int)-1 := by omega
          rw [eq,Int.natCast_zero,z]
          exact (wrap_step (n:Int) (s:Int)).symm

theorem floorPrefix_lower (s n : Nat) (hs : 0<s) :
    (n:Int)*(n:Int)-(s:Int)*(n:Int) ≤ 2*(s:Int)*(floorPrefix s n:Int) := by
  rw [floorPrefix_identity s n hs]
  unfold corrected
  have r0 : (0:Int) ≤ (↑(n%s : Nat):Int) := by omega
  have r1 : (0:Int) ≤ (s:Int)-(↑(n%s : Nat):Int) := by
    have h := Nat.mod_lt n hs
    omega
  have prod := Int.mul_nonneg r0 r1
  omega

def stripBound (r s n : Int) : Int := n*r*s-n*n

theorem six_strip_capacity (r s k a b c : Int)
    (haP : s*a≤stripBound r s k) (haN : -(s*a)≤stripBound r s k)
    (hbP : s*b≤stripBound r s (2*k)) (hbN : -(s*b)≤stripBound r s (2*k))
    (hcP : s*c≤stripBound r s (3*k)) (hcN : -(s*c)≤stripBound r s (3*k)) :
    s*(2*a+2*b+c) ≤ 9*k*r*s-19*k*k ∧ -(s*(2*a+2*b+c)) ≤ 9*k*r*s-19*k*k := by
  have ec : 2*stripBound r s k+2*stripBound r s (2*k)+stripBound r s (3*k) =
      9*k*r*s-19*k*k := by unfold stripBound; grind only
  have ed : s*(2*a+2*b+c)=2*(s*a)+2*(s*b)+s*c := by grind only
  rw [ed,←ec]
  constructor <;> omega

#print axioms floorPrefix_eq_rangeSum
#print axioms floorPrefix_identity
#print axioms floorPrefix_lower
#print axioms six_strip_capacity

end Cubic645Quantile

namespace Cubic645Occupancy

def prefixCount (xs : List Nat) (d : Nat) : Nat :=
  xs.countP (fun x=>decide (x<d))

def deficit (d : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x=>d-x)).sum

theorem prefixCount_succ (xs : List Nat) (d : Nat) :
    prefixCount xs (d+1)=prefixCount xs d+xs.count d := by
  unfold prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.count_cons,ih]
    by_cases lt : x<d
    · have lt' : x<d+1 := by omega
      have ne : x≠d := by omega
      simp [lt,lt',ne] <;> omega
    · by_cases eq : x=d
      · subst x
        simp <;> omega
      · have lt' : ¬x<d+1 := by omega
        simp [lt,lt',eq]

theorem prefix_capacity (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤s) : prefixCount xs d≤d*s := by
  induction d with
  | zero => simp [prefixCount]
  | succ d ih =>
    rw [prefixCount_succ,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (cap d)

theorem deficit_succ (xs : List Nat) (d : Nat) :
    deficit (d+1) xs=deficit d xs+prefixCount xs (d+1) := by
  unfold deficit prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.countP_cons,ih]
    by_cases h : x<d+1 <;> simp [h] <;> omega

theorem support_integral (xs : List Nat) (d : Nat) :
    d*xs.length≤xs.sum+deficit d xs := by
  unfold deficit
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

private theorem deficit_zero (xs : List Nat) : deficit 0 xs=0 := by
  unfold deficit
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.zero_sub,Nat.zero_add]
    simpa only [Nat.zero_sub] using ih

theorem twice_deficit_bound (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤s) : 2*deficit d xs≤s*d*(d+1) := by
  induction d with
  | zero => simp [deficit_zero]
  | succ d ih =>
    have pre := prefix_capacity xs (d+1) s cap
    have ec : s*(d+1)*((d+1)+1)=s*d*(d+1)+2*((d+1)*s) := by grind only
    rw [deficit_succ,ec]
    omega

theorem cap_sum_corrected (s : Nat) (xs : List Nat) (hs : 0<s)
    (cap : ∀ j, xs.count j≤s) :
    Cubic645Quantile.corrected (xs.length:Int) (s:Int) (↑(xs.length%s : Nat):Int)
      ≤2*(s:Int)*(xs.sum:Int) := by
  let S : Int := s
  let N : Int := xs.length
  let D : Int := (↑(xs.length/s : Nat):Int)
  let U : Int := (↑(xs.length%s : Nat):Int)
  let sum : Int := xs.sum
  let Qd : Int := deficit (xs.length/s) xs
  change Cubic645Quantile.corrected N S U ≤ 2*S*sum
  have hS : 0≤S := by dsimp only [S]; omega
  have hU : 0≤U := by dsimp only [U]; omega
  have Ucap : 0≤S-U := by
    have hh := Nat.mod_lt xs.length hs
    dsimp only [S,U]
    omega
  have qn : N=S*D+U := by
    simpa only [N,S,D,U,Int.natCast_add,Int.natCast_mul] using
      (congrArg (fun w : Nat => (w:Int)) (Nat.div_add_mod xs.length s)).symm
  have support : D*N≤sum+Qd := by
    simpa only [D,N,sum,Qd,Int.natCast_add,Int.natCast_mul] using
      Int.ofNat_le.mpr (support_integral xs (xs.length/s))
  have two : ((2:Nat):Int)=2 := by decide
  have dcap : 2*Qd≤S*D*(D+1) := by
    simpa only [S,D,Qd,Int.natCast_add,Int.natCast_mul,Int.natCast_one,two] using
      Int.ofNat_le.mpr (twice_deficit_bound xs (xs.length/s) s cap)
  have p1 := Int.mul_le_mul_of_nonneg_left support (show 0≤2*S by omega)
  have p2 := Int.mul_le_mul_of_nonneg_left dcap hS
  have mulsum : 2*S*(sum+Qd)=2*S*sum+S*(2*Qd) := by grind only
  rw [mulsum] at p1
  have bound : 2*S*(D*N)-S*(S*D*(D+1))≤2*S*sum := by omega
  have alg : 2*S*(D*N)-S*(S*D*(D+1))=Cubic645Quantile.corrected N S U := by
    rw [qn]
    unfold Cubic645Quantile.corrected
    grind only
  rwa [alg] at bound

theorem cap_sum_ge_floorPrefix (s : Nat) (xs : List Nat) (hs : 0<s)
    (cap : ∀ j, xs.count j≤s) : Cubic645Quantile.floorPrefix s xs.length≤xs.sum := by
  have h := cap_sum_corrected s xs hs cap
  rw [←Cubic645Quantile.floorPrefix_identity s xs.length hs] at h
  have hS : (0:Int)<2*(s:Int) := by omega
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left h hS)

#print axioms prefixCount_succ
#print axioms prefix_capacity
#print axioms deficit_succ
#print axioms support_integral
#print axioms twice_deficit_bound
#print axioms cap_sum_corrected
#print axioms cap_sum_ge_floorPrefix

end Cubic645Occupancy

namespace Cubic645SelectedStrips

open Cubic645Occupancy

theorem fst_count_cap (s : Nat) (cols : List (Nat×Nat))
    (nd : cols.Nodup) (bounds : ∀ p∈cols, p.2<s) (r : Nat) :
    (cols.map Prod.fst).count r≤s := by
  let fiber := cols.filter (fun p=>p.1==r)
  let ws := fiber.map Prod.snd
  have same : (cols.map Prod.fst).count r=ws.length := by
    simp only [List.count_eq_length_filter,List.filter_map,List.length_map,ws,fiber,Function.comp_def]
  have nf : fiber.Nodup := List.Pairwise.filter _ nd
  have nw : ws.Nodup := by
    unfold ws List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nf
    intro a b ha hb ne he
    have a1 : a.1=r := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have b1 : b.1=r := beq_iff_eq.mp (List.mem_filter.mp hb).2
    exact ne (Prod.ext (a1.trans b1.symm) he)
  have hsub : ws ⊆ List.range s := by
    intro w hw
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hw
    rw [←e,List.mem_range]
    exact bounds p (List.mem_filter.mp hp).1
  have h := nw.length_le_of_subset hsub
  rwa [same,←List.length_range (n:=s)]

theorem injected_projection_cap {n r s : Nat}
    (cols : Fin n→Fin r×Fin s) (inj : Function.Injective cols)
    (is : List (Fin n)) (nis : is.Nodup) (a : Nat) :
    (is.map (fun i=>(cols i).1.val)).count a≤s := by
  let f := fun i : Fin n=>((cols i).1.val,(cols i).2.val)
  let v := is.map f
  have fi : Function.Injective f := by
    intro i j h
    apply inj
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have nv : v.Nodup := by
    unfold v List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h'=>h (fi h')) nis
  have b : ∀ p∈v, p.2<s := by
    intro p hp
    obtain ⟨i,hi,e⟩:=List.mem_map.mp hp
    rw [←e]
    exact (cols i).2.isLt
  simpa only [v,f,List.map_map,Function.comp_def] using fst_count_cap s v nv b a

def reflect (r : Nat) (xs : List Nat) : List Nat :=
  xs.map (fun x=>r-1-x)

private theorem reflect_count_lt (r a : Nat) (ha : a<r) (xs : List Nat)
    (bounds : ∀ x∈xs, x<r) : (reflect r xs).count a=xs.count (r-1-a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := bounds x (List.mem_cons_self ..)
    have ht : ∀ z∈xs, z<r := fun z hz=>bounds z (List.mem_cons_of_mem _ hz)
    unfold reflect at ih ⊢
    rw [List.map_cons,List.count_cons,List.count_cons,ih ht]
    by_cases e : x=r-1-a
    · simp [e] <;> omega
    · have e' : r-1-x≠a := by omega
      simp [e,e']

theorem reflect_cap (r s : Nat) (hr : 0<r) (xs : List Nat)
    (bounds : ∀ x∈xs, x<r) (cap : ∀ x, xs.count x≤s) :
    ∀ a, (reflect r xs).count a≤s := by
  intro a
  by_cases ha : a<r
  · rw [reflect_count_lt r a ha xs bounds]
    exact cap _
  · have notin : a∉reflect r xs := by
      intro hm
      obtain ⟨w,hw,e⟩:=List.mem_map.mp hm
      omega
    rw [List.count_eq_zero_of_not_mem notin]
    exact Nat.zero_le _

theorem reflect_sum (r : Nat) (hr : 0<r) (xs : List Nat)
    (bounds : ∀ x∈xs, x<r) :
    ((reflect r xs).sum:Int)=(xs.length:Int)*((r:Int)-1)-(xs.sum:Int) := by
  unfold reflect
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bounds x (List.mem_cons_self ..)
    have ht : ∀ z∈xs, z<r := fun z hz=>bounds z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ]
    rw [ih ht]
    have hx1 : x≤r-1 := by omega
    rw [Int.natCast_sub hx1,Int.natCast_sub (show 1≤r by omega),Int.natCast_one]
    grind only

private theorem cap_sum_plain (s : Nat) (hs : 0<s) (xs : List Nat)
    (cap : ∀ j, xs.count j≤s) :
    (xs.length:Int)*(xs.length:Int)-(s:Int)*(xs.length:Int)≤2*(s:Int)*(xs.sum:Int) := by
  have low := Cubic645Quantile.floorPrefix_lower s xs.length hs
  have cc := Int.ofNat_le.mpr (cap_sum_ge_floorPrefix s xs hs cap)
  have mul := Int.mul_le_mul_of_nonneg_left cc (show (0:Int)≤2*(s:Int) by omega)
  omega

theorem strip_upper_bound (r s : Nat) (hr : 0<r) (hs : 0<s)
    (p n : List Nat) (eqLen : p.length=n.length)
    (pBounds : ∀ a∈p, a<r)
    (pCap : ∀ a, p.count a≤s) (nCap : ∀ a, n.count a≤s) :
    (s:Int)*((p.sum:Int)-(n.sum:Int))≤Cubic645Quantile.stripBound (r:Int) (s:Int) (p.length:Int) := by
  have pb := cap_sum_plain s hs (reflect r p) (reflect_cap r s hr p pBounds pCap)
  have nb := cap_sum_plain s hs n nCap
  have rp : (reflect r p).length=p.length := by simp [reflect]
  rw [rp] at pb
  rw [←eqLen] at nb
  have eq := reflect_sum r hr p pBounds
  let T : Int := p.length
  let R : Int := r
  let S : Int := s
  let P : Int := p.sum
  let N : Int := n.sum
  let F : Int := (reflect r p).sum
  change T*T-S*T≤2*S*F at pb
  change T*T-S*T≤2*S*N at nb
  change F=T*(R-1)-P at eq
  change S*(P-N)≤Cubic645Quantile.stripBound R S T
  have balance : 2*(S*(P-N))+2*S*F+2*S*N=2*S*(R-1)*T := by
    rw [eq]
    grind only
  have ringId : 2*Cubic645Quantile.stripBound R S T+(T*T-S*T)+(T*T-S*T)=2*S*(R-1)*T := by
    unfold Cubic645Quantile.stripBound
    grind only
  omega

theorem actual_strip_two_sided {n r s : Nat} (hr : 0<r) (hs : 0<s)
    (cols : Fin n→Fin r×Fin s) (inj : Function.Injective cols)
    (positives negatives : List (Fin n)) (pnd : positives.Nodup) (nnd : negatives.Nodup)
    (equal : positives.length=negatives.length) :
    let f := fun i : Fin n=>(cols i).1.val
    let v := ((positives.map f).sum:Int)-((negatives.map f).sum:Int)
    (s:Int)*v≤Cubic645Quantile.stripBound (r:Int) (s:Int) (positives.length:Int) ∧
    -((s:Int)*v)≤Cubic645Quantile.stripBound (r:Int) (s:Int) (positives.length:Int) := by
  let f := fun i : Fin n=>(cols i).1.val
  let p := positives.map f
  let n' := negatives.map f
  have bp : ∀ x∈p, x<r := by
    intro x h
    obtain ⟨i,hi,e⟩:=List.mem_map.mp h
    rw [←e]
    exact (cols i).1.isLt
  have bn : ∀ x∈n', x<r := by
    intro x h
    obtain ⟨i,hi,e⟩:=List.mem_map.mp h
    rw [←e]
    exact (cols i).1.isLt
  have pc := injected_projection_cap cols inj positives pnd
  have nc := injected_projection_cap cols inj negatives nnd
  have nn : p.length=n'.length := by simpa only [p,n',List.length_map]
  have L := strip_upper_bound r s hr hs p n' nn bp pc nc
  have U := strip_upper_bound r s hr hs n' p nn.symm bn nc pc
  simp only [p,n',List.length_map] at L U
  rw [←equal] at U
  constructor
  · exact L
  · have ex : -((s:Int)*((p.sum:Int)-(n'.sum:Int)))=(s:Int)*((n'.sum:Int)-(p.sum:Int)) := by
      grind only
    change -((s:Int)*((p.sum:Int)-(n'.sum:Int)))≤_
    rw [ex]
    exact U

#print axioms fst_count_cap
#print axioms injected_projection_cap
#print axioms reflect_cap
#print axioms reflect_sum
#print axioms strip_upper_bound
#print axioms actual_strip_two_sided

end Cubic645SelectedStrips

namespace Cubic645SixPhase

open Cubic645SelectedStrips Cubic645Quantile

private theorem fin_range_values (n : Nat) :
    (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range] <;> rfl

theorem six_phase_count (k : Nat) (p : Nat→Bool) :
    (List.range (k*6)).countP (fun i=>p (i%6))=k*(List.range 6).countP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (List.range ((k+1)*6)).countP (fun i=>p (i%6))=(k+1)*(List.range 6).countP p
    rw [Nat.add_mul,Nat.one_mul,List.range_add,List.countP_append,ih,List.countP_map]
    have er : (List.range 6).countP ((fun i=>p (i%6)) ∘ (fun i=>k*6+i)) =
        (List.range 6).countP p := by
      apply List.countP_congr
      intro i hi
      have il := List.mem_range.mp hi
      have hv : (k*6+i)%6=i := by omega
      simp only [Function.comp_def,hv]
    rw [er,Nat.add_mul,Nat.one_mul]

theorem six_phase_fin_count (k : Nat) (p : Nat→Bool) :
    ((List.finRange (k*6)).filter (fun i=>p (i.val%6))).length=k*(List.range 6).countP p := by
  have h := congrArg (fun l : List Nat=>l.countP (fun i=>p (i%6))) (fin_range_values (k*6))
  rw [List.countP_map] at h
  rw [←List.countP_eq_length_filter]
  exact h.trans (six_phase_count k p)

def phaseTop {I : Type} (j : Nat) (phase : I→Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (6-j≤phase i))

def phaseBottom {I : Type} (j : Nat) (phase : I→Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (phase i<j))

def phaseDelta {I : Type} (j : Nat) (phase coord : I→Nat) (xs : List I) : Int :=
  ((phaseTop j phase xs).map coord).sum - (((phaseBottom j phase xs).map coord).sum:Int)

def phaseWeighted {I : Type} (phase coord : I→Nat) (xs : List I) : Int :=
  (xs.map (fun i=>(2*(phase i:Int)-5)*(coord i:Int))).sum

theorem six_phase_decomp {I : Type} (phase coord : I→Nat) (xs : List I)
    (lt6 : ∀ i∈xs, phase i<6) :
    phaseWeighted phase coord xs =
      2*phaseDelta 1 phase coord xs+2*phaseDelta 2 phase coord xs+phaseDelta 3 phase coord xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := lt6 x (List.mem_cons_self ..)
    have step := ih (fun i hi=>lt6 i (List.mem_cons_of_mem _ hi))
    have split : phase x=0∨phase x=1∨phase x=2∨phase x=3∨phase x=4∨phase x=5 := by omega
    rcases split with h0|h0|h0|h0|h0|h0 <;>
      simp only [phaseWeighted,phaseDelta,phaseTop,phaseBottom,List.map_cons,List.sum_cons,
        List.filter_cons,h0,Int.natCast_add] at step ⊢ <;>
      simp <;> grind only

def canonicalPhase {n : Nat} (i : Fin n) : Nat := i.val%6

theorem canonical_top_count (k j : Nat) (h : j=1∨j=2∨j=3) :
    (phaseTop j canonicalPhase (List.finRange (k*6))).length=k*j := by
  unfold phaseTop canonicalPhase
  rw [six_phase_fin_count k (fun v=>decide (6-j≤v))]
  rcases h with rfl|rfl|rfl
  · have b : (List.range 6).countP (fun i=>decide (6-1≤i))=1 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (6-2≤i))=2 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (6-3≤i))=3 := by decide
    rw [b]

theorem canonical_bottom_count (k j : Nat) (h : j=1∨j=2∨j=3) :
    (phaseBottom j canonicalPhase (List.finRange (k*6))).length=k*j := by
  unfold phaseBottom canonicalPhase
  rw [six_phase_fin_count k (fun v=>decide (v<j))]
  rcases h with rfl|rfl|rfl
  · have b : (List.range 6).countP (fun i=>decide (i<1))=1 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (i<2))=2 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (i<3))=3 := by decide
    rw [b]

def actual_weighted_first {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).1.val) (List.finRange (k*6))

theorem actual_six_phase_first {k r s : Nat} (hr : 0<r) (hs : 0<s)
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    (s:Int)*actual_weighted_first cols≤9*(k:Int)*(r:Int)*(s:Int)-19*(k:Int)*(k:Int) ∧
    -((s:Int)*actual_weighted_first cols)≤9*(k:Int)*(r:Int)*(s:Int)-19*(k:Int)*(k:Int) := by
  let xs := List.finRange (k*6)
  let ph := canonicalPhase (n:=k*6)
  let coord := fun i=>(cols i).1.val
  have delta (j : Nat) (hj : j=1∨j=2∨j=3) :
      (s:Int)*phaseDelta j ph coord xs≤stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) ∧
      -((s:Int)*phaseDelta j ph coord xs)≤stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) := by
    let pp := phaseTop j ph xs
    let nn := phaseBottom j ph xs
    have hp : pp.length=k*j := canonical_top_count k j hj
    have hn : nn.length=k*j := canonical_bottom_count k j hj
    have pnd : pp.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have nnd : nn.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have aa := actual_strip_two_sided hr hs cols inj pp nn pnd nnd (hp.trans hn.symm)
    change (s:Int)*phaseDelta j ph coord xs≤stripBound (r:Int) (s:Int) (pp.length:Int) ∧
        -((s:Int)*phaseDelta j ph coord xs)≤stripBound (r:Int) (s:Int) (pp.length:Int) at aa
    rw [hp,Int.natCast_mul,Int.mul_comm (k:Int) (j:Int)] at aa
    exact aa
  have a := delta 1 (by decide)
  have b := delta 2 (by decide)
  have c := delta 3 (by decide)
  change (s:Int)*phaseWeighted ph coord xs≤_ ∧ -((s:Int)*phaseWeighted ph coord xs)≤_
  have phi : ∀ i∈xs, ph i<6 := by
    intro i hi
    exact Nat.mod_lt _ (by decide)
  rw [six_phase_decomp ph coord xs phi]
  exact six_strip_capacity (r:Int) (s:Int) (k:Int) _ _ _
    (by simpa only [Int.natCast_one,Int.one_mul] using a.1)
    (by simpa only [Int.natCast_one,Int.one_mul] using a.2)
    (by exact b.1) (by exact b.2) (by exact c.1) (by exact c.2)

theorem actual_six_phase_second {k r s : Nat} (hr : 0<r) (hs : 0<s)
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    let w := phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*6))
    (r:Int)*w≤9*(k:Int)*(s:Int)*(r:Int)-19*(k:Int)*(k:Int) ∧
    -((r:Int)*w)≤9*(k:Int)*(s:Int)*(r:Int)-19*(k:Int)*(k:Int) := by
  let sw := fun i : Fin (k*6)=>((cols i).2,(cols i).1)
  have si : Function.Injective sw := by
    intro i j h
    apply inj
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  exact actual_six_phase_first hs hr sw si

#print axioms six_phase_count
#print axioms six_phase_fin_count
#print axioms six_phase_decomp
#print axioms canonical_top_count
#print axioms canonical_bottom_count
#print axioms actual_six_phase_first
#print axioms actual_six_phase_second

end Cubic645SixPhase

namespace Cubic645NormInterface

open Cubic645SixPhase

private theorem normalize494 (k r s t : Int) (hk : 0<k) (hs : 0<s)
    (shape : 768*r*s<4750*k)
    (plus : s*t≤9*k*r*s-19*k*k) (minus : -(s*t)≤9*k*r*s-19*k*k) :
    250*t<247*(6*k*r) ∧ -(250*t)<247*(6*k*r) := by
  have margin : 0<k*(4750*k-768*r*s) :=
    Int.mul_pos hk (by omega)
  have budget : 250*(9*k*r*s-19*k*k)+k*(4750*k-768*r*s)=s*(247*(6*k*r)) := by
    grind only
  have pp := Int.mul_le_mul_of_nonneg_left plus (by decide : (0:Int)≤250)
  have pm := Int.mul_le_mul_of_nonneg_left minus (by decide : (0:Int)≤250)
  have e1 : s*(250*t)=250*(s*t) := by grind only
  have e2 : s*(-(250*t))=250*(-(s*t)) := by grind only
  have h1 : s*(250*t)<s*(247*(6*k*r)) := by omega
  have h2 : s*(-(250*t))<s*(247*(6*k*r)) := by omega
  have hS : 0≤s := by omega
  exact ⟨Int.lt_of_mul_lt_mul_left h1 hS,Int.lt_of_mul_lt_mul_left h2 hS⟩

theorem actual_first_494 {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    250*actual_weighted_first cols<247*(6*(k:Int)*(r:Int)) ∧
    -(250*actual_weighted_first cols)<247*(6*(k:Int)*(r:Int)) := by
  have h := actual_six_phase_first hr hs cols inj
  exact normalize494 (k:Int) (r:Int) (s:Int) _ (by omega) (by omega) shape h.1 h.2

def actual_weighted_second {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*6))

theorem actual_second_494 {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols) :
    250*actual_weighted_second cols<247*(6*(k:Int)*(s:Int)) ∧
    -(250*actual_weighted_second cols)<247*(6*(k:Int)*(s:Int)) := by
  have h := actual_six_phase_second hr hs cols inj
  have equiv : (768:Int)*(s:Int)*(r:Int)=768*(r:Int)*(s:Int) := by grind only
  have sh : (768:Int)*(s:Int)*(r:Int)<4750*(k:Int) := by rwa [equiv]
  exact normalize494 (k:Int) (s:Int) (r:Int) _ (by omega) (by omega) sh h.1 h.2

def rawSecondExponent {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  ((List.finRange (k*6)).map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum

def sumSecond {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) : Int :=
  ((List.finRange (k*6)).map (fun i=>((cols i).2.val:Int))).sum

theorem second_phase_centering {k r s : Nat} (cols : Fin (k*6)→Fin r×Fin s) :
    actual_weighted_second cols=2*rawSecondExponent cols-5*sumSecond cols := by
  unfold actual_weighted_second phaseWeighted rawSecondExponent sumSecond
  let ixs := List.finRange (k*6)
  have all (l : List (Fin (k*6))) :
      (l.map (fun i=>(2*(canonicalPhase i:Int)-5)*((cols i).2.val:Int))).sum =
        2*(l.map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum -
        5*(l.map (fun i=>((cols i).2.val:Int))).sum := by
    induction l with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind only
  exact all ixs

theorem norm_exponent_span_494 {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (a b : Fin (k*6)→Fin r×Fin s) (ia : Function.Injective a) (ib : Function.Injective b)
    (same_cols_sum : sumSecond a=sumSecond b) :
    250*(rawSecondExponent a-rawSecondExponent b)<247*(6*(k:Int)*(s:Int)) := by
  have h1 := (actual_second_494 hk hr hs shape a ia).1
  have h2 := (actual_second_494 hk hr hs shape b ib).2
  rw [second_phase_centering,same_cols_sum] at h1
  rw [second_phase_centering] at h2
  omega

private theorem int_perm_sum {xs ys : List Int} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons,Int.add_assoc,Int.add_left_comm,Int.add_comm]
  | trans p q hp hq => exact hp.trans hq

theorem same_columns_sum_of_perm {k r s : Nat} (a b : Fin (k*6)→Fin r×Fin s)
    (perm : ((List.finRange (k*6)).map a).Perm ((List.finRange (k*6)).map b)) :
    sumSecond a=sumSecond b := by
  have h := int_perm_sum (perm.map (fun i : Fin r×Fin s=>(i.2.val:Int)))
  simpa only [sumSecond,List.map_map,Function.comp_def] using h

theorem mapped_bijection_perm {n : Nat} {A : Type} (cols : Fin n→A) (v : Fin n→Fin n)
    (inj : Function.Injective v) (surj : ∀ j, ∃ i, v i=j) :
    ((List.finRange n).map (fun i=>cols (v i))).Perm ((List.finRange n).map cols) := by
  have nd : ((List.finRange n).map v).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h' => h (inj h')) (List.nodup_finRange n)
  have pv : ((List.finRange n).map v).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
    intro j
    constructor
    · intro h
      exact List.mem_finRange j
    · intro h
      obtain ⟨i,e⟩:=surj j
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩
  simpa only [List.map_map,Function.comp_def] using pv.map cols

theorem norm_span_same_selected_minor {k r s : Nat} (hk : 0<k) (hr : 0<r) (hs : 0<s)
    (shape : (768:Int)*(r:Int)*(s:Int)<4750*(k:Int))
    (cols : Fin (k*6)→Fin r×Fin s) (inj : Function.Injective cols)
    (v w : Fin (k*6)→Fin (k*6)) (vi : Function.Injective v) (wi : Function.Injective w)
    (vs : ∀ j,∃ i,v i=j) (ws : ∀ j,∃ i,w i=j) :
    250*(rawSecondExponent (fun i=>cols (v i))-rawSecondExponent (fun i=>cols (w i)))<
      247*(6*(k:Int)*(s:Int)) := by
  let a := fun i=>cols (v i)
  let b := fun i=>cols (w i)
  have pa := mapped_bijection_perm cols v vi vs
  have pb := mapped_bijection_perm cols w wi ws
  exact norm_exponent_span_494 hk hr hs shape a b (inj.comp vi) (inj.comp wi)
    (same_columns_sum_of_perm a b (pa.trans pb.symm))

#print axioms same_columns_sum_of_perm
#print axioms mapped_bijection_perm
#print axioms norm_span_same_selected_minor

#print axioms actual_first_494
#print axioms actual_second_494
#print axioms second_phase_centering
#print axioms norm_exponent_span_494

end Cubic645NormInterface

namespace Cubic645Window

open CubicPermutationWindow Cubic645NormInterface
open Cubic645SixPhase
open Lean.Grind

theorem exponent_cast_is_quantile {K R S : Nat}
    (cols : Fin (K*6)→Fin R×Fin S) (p : SignedPermutation (K*6)) :
    ((exponentOf (fun i => i.val%6) (fun j => (cols j).2.val) p : Nat):Int) =
      rawSecondExponent (fun i => cols (p.fn i)) := by
  unfold exponentOf rawSecondExponent
  rw [int_cast_nat_sum]
  simp only [List.map_map,Function.comp_def,Int.natCast_mul,canonicalPhase]

theorem actual_quantile_laurent_window {K R S : Nat}
    (hK : 0<K) (hR : 0<R) (hS : 0<S)
    (cols : Fin (K*6)→Fin R×Fin S) (ci : Function.Injective cols)
    (shape : (768:Int)*(R:Int)*(S:Int)<4750*(K:Int))
    (coef : Fin (K*6)→Fin (K*6)→Int)
    (ps : List (SignedPermutation (K*6))) (psne : ps≠[]) :
    ∃ nmin D : Nat, (250:Int)*(D:Int)<247*(6*(K:Int)*(S:Int)) ∧
      ∀ t ∈ ps.map (permutationTerm coef (fun i=>i.val%6)
        (fun j=>(cols j).1.val) (fun j=>(cols j).2.val)),
          nmin≤t.aexp ∧ t.aexp≤nmin+D := by
  let e : Fin (K*6)→Nat := fun i=>i.val%6
  let w : Fin (K*6)→Nat := fun j=>(cols j).2.val
  obtain ⟨p,hp,hlo⟩ := min_nat_on_nonempty (exponentOf e w) ps psne
  obtain ⟨z,hz,hhi⟩ := max_nat_on_nonempty (exponentOf e w) ps psne
  have span := norm_span_same_selected_minor hK hR hS shape cols ci z.fn p.fn z.inj p.inj z.surj p.surj
  rw [←exponent_cast_is_quantile cols z,←exponent_cast_is_quantile cols p] at span
  change (250:Int)*((exponentOf e w z:Int)-(exponentOf e w p:Int))<247*(6*(K:Int)*(S:Int)) at span
  have epz := hlo z hz
  refine ⟨exponentOf e w p,exponentOf e w z-exponentOf e w p,by omega,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  rw [permutationTerm_exponent]
  change exponentOf e w p≤exponentOf e w v ∧ exponentOf e w v≤
    exponentOf e w p+(exponentOf e w z-exponentOf e w p)
  exact ⟨hlo v hv,by have h:=hhi v hv; omega⟩

#print axioms exponent_cast_is_quantile
#print axioms actual_quantile_laurent_window

end Cubic645Window

namespace CubicCanonicalNorm

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast
variable {F : Type} [Field F]

theorem actual_quantile_canonical_minor_norm (q s : Int) (U : CubicOrderCore.C)
    (K R S : Nat) (coef : Fin (K*6)→Fin (K*6)→Int)
    (cols : Fin (K*6)→Fin R×Fin S) (ci : Function.Injective cols)
    (ps : List (CubicPermutationWindow.SignedPermutation (K*6))) (psne : ps≠[])
    (hK : 0<K) (hR : 0<R) (hS : 0<S)
    (shape : (768:Int)*(R:Int)*(S:Int)<4750*(K:Int))
    (x y z ax ay az : F) (hci : Function.Injective fun a : Int=>(a:F))
    (hq : q%2=1) (hs : s=1 ∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hra : ax*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) x=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) x)
    (hrb : ay*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) y=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) y)
    (hrc : az*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) z=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) z) :
    let e := fun i : Fin (K*6)=>i.val%6
    let r := fun j : Fin (K*6)=>(cols j).1.val
    let w := fun j : Fin (K*6)=>(cols j).2.val
    let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
    let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
    let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
    dx≠0 → ∃ D : Nat, ∃ N : Int,
      (250:Int)*(D:Int)<247*(6*(K:Int)*(S:Int)) ∧
      dy≠0 ∧ dz≠0 ∧ 1≤N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F) := by
  let e := fun i : Fin (K*6)=>i.val%6
  let r := fun j : Fin (K*6)=>(cols j).1.val
  let w := fun j : Fin (K*6)=>(cols j).2.val
  let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
  let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
  let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
  change dx≠0 → ∃ D : Nat, ∃ N : Int,
    (250:Int)*(D:Int)<247*(6*(K:Int)*(S:Int)) ∧
    dy≠0 ∧ dz≠0 ∧ 1≤N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F)
  intro dxne
  have cap := Cubic645Window.actual_quantile_laurent_window hK hR hS cols ci shape coef ps psne
  obtain ⟨nmin,D,bd,hw⟩ := cap
  let terms := (ps.map (CubicPermutationWindow.permutationTerm coef e r w)).map toNormTerm
  have tr : ∀ t∈terms,nmin≤t.aexp ∧ t.aexp≤nmin+D := by
    intro t mem
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp mem
    exact hw k km
  let A := CubicOrderCore.pow q ⟨-s,1,0⟩ 2
  have sa : -s=1 ∨ -s= -1 := by rcases hs with hh|hh <;> rw [hh] <;> decide
  have na : CubicOrderCore.norm q A=q*q := by
    unfold A
    rw [CubicOrderCore.norm_pow,CubicOrderCore.norm_beta_sign q (-s) sa]
    grind only
  have np := CubicOrderCore.evalInt_norm q A x y z h1 h2 h3
  rw [na] at np
  have qn : q≠0 := by omega
  have rab : ((q*q:Int):F)≠0 := fun z=>Int.mul_ne_zero qn qn (hci
    (z.trans (Ring.intCast_zero).symm))
  have ap : CubicOrderCore.evalInt A x≠0 ∧ CubicOrderCore.evalInt A y≠0 ∧
      CubicOrderCore.evalInt A z≠0 := by
    constructor
    · intro ha
      rw [ha,Semiring.zero_mul,Semiring.zero_mul] at np
      exact rab np.symm
    · constructor
      · intro hb
        rw [hb,Semiring.mul_zero,Semiring.zero_mul] at np
        exact rab np.symm
      · intro hc
        rw [hc,Semiring.mul_zero] at np
        exact rab np.symm
  have bx : ax≠0 := by
    intro hh
    rw [hh,Semiring.zero_mul] at hra
    exact ap.1 hra.symm
  have byy : ay≠0 := by
    intro hh
    rw [hh,Semiring.zero_mul] at hrb
    exact ap.2.1 hrb.symm
  have bz : az≠0 := by
    intro hh
    rw [hh,Semiring.zero_mul] at hrc
    exact ap.2.2 hrc.symm
  let tx := (ax^nmin)⁻¹*dx
  let ty := (ay^nmin)⁻¹*dy
  let tz := (az^nmin)⁻¹*dz
  have xv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U x) ax ps
  have yv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U y) ay ps
  have zv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U z) az ps
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U x) ax terms=dx at xv
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U y) ay terms=dy at yv
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U z) az terms=dz at zv
  have cx : ax^nmin*tx=dx := by
    unfold tx
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (pow_nonzero_of_nonzero ax bx _),Semiring.one_mul]
  have cy : ay^nmin*ty=dy := by
    unfold ty
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (pow_nonzero_of_nonzero ay byy _),Semiring.one_mul]
  have cz : az^nmin*tz=dz := by
    unfold tz
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (pow_nonzero_of_nonzero az bz _),Semiring.one_mul]
  have nz : tx≠0 := by
    intro t0
    rw [t0,Semiring.mul_zero] at cx
    exact dxne cx.symm
  obtain ⟨nz2,nz3,nn,ne⟩ := CubicOrderCore.determinant_monomial_norm q s U nmin D terms
    x y z ax ay az tx ty tz hci hq hs hx hy hz h1 h2 h3 tr hra hrb hrc
    (xv.trans cx.symm) (yv.trans cy.symm) (zv.trans cz.symm) nz
  refine ⟨D,_,bd,?_,?_,nn,?_⟩
  · intro zero
    change dy=0 at zero
    rw [zero] at cy
    exact nz2 ((Field.of_mul_eq_zero cy).resolve_left (pow_nonzero_of_nonzero ay byy _))
  · intro zero
    change dz=0 at zero
    rw [zero] at cz
    exact nz3 ((Field.of_mul_eq_zero cz).resolve_left (pow_nonzero_of_nonzero az bz _))
  · rw [xv,yv,zv] at ne
    exact ne

#print axioms actual_quantile_canonical_minor_norm

end CubicCanonicalNorm
