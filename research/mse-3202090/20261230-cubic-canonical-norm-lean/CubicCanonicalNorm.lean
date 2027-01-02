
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

/-- Exact denominator identity for the literal signed expansion on any
    injective canonical rectangle restriction. The list of signed
    permutations is supplied, not identified with Mathlib.det here. -/
theorem actual_canonical_minor_norm (q s : Int) (U : CubicOrderCore.C)
    (K L R S : Nat) (coef : Fin (K*L)→Fin (K*L)→Int)
    (capacityDen capacityNum : Int) (cols : Fin (K*L)→Fin R×Fin S)
    (ci : Function.Injective cols)
    (ps : List (CubicPermutationWindow.SignedPermutation (K*L))) (psne : ps≠[])
    (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (hA : 0<capacityNum) (hB : 0<capacityDen)
    (shape : capacityDen^2*((R:Int)*(S:Int))<36*capacityNum^2*((K:Int)*(L:Int)))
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
    let e := fun i : Fin (K*L)=>i.val%L
    let r := fun j : Fin (K*L)=>(cols j).1.val
    let w := fun j : Fin (K*L)=>(cols j).2.val
    let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
    let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
    let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
    dx≠0 → ∃ D : Nat, ∃ N : Int,
      capacityDen*(D:Int)<capacityNum*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      dy≠0 ∧ dz≠0 ∧ 1≤N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F) := by
  let e := fun i : Fin (K*L)=>i.val%L
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let w := fun j : Fin (K*L)=>(cols j).2.val
  let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
  let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
  let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
  change dx≠0 → ∃ D : Nat, ∃ N : Int,
    capacityDen*(D:Int)<capacityNum*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
    dy≠0 ∧ dz≠0 ∧ 1≤N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F)
  intro dxne
  have cap := CubicLaurentWindow.canonical_laurent_exponent_window K L R S coef
    capacityNum capacityDen cols ci ps psne hK hL hR hS hA hB shape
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

end FieldBridge

#print axioms converted_term_sum
#print axioms value_is_converted_monomial_sum
#print axioms pow_nonzero_of_nonzero
#print axioms actual_canonical_minor_norm


section DeterminantOrientation

variable {F : Type} [Field F]

noncomputable def inverseChoice {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) (j : Fin n) : Fin n :=
  Classical.choose (p.surj j)

theorem inverse_choice_right {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) (j : Fin n) :
    p.fn (inverseChoice p j)=j := Classical.choose_spec (p.surj j)

theorem inverse_choice_left {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) (i : Fin n) :
    inverseChoice p (p.fn i)=i := by
  apply p.inj
  exact inverse_choice_right p (p.fn i)

noncomputable def castSignedChoice {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) :
    CubicSyntheticRoots.SignedChoice F n :=
  ⟨inverseChoice p,(p.sign:F)⟩

theorem perm_product {A : Type} (f : A→F) {xs ys : List A} (h : xs.Perm ys) :
    (xs.map f).prod=(ys.map f).prod := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap x y zs => simp only [List.map_cons,List.prod_cons]; grind only
  | trans a b u v => exact u.trans v

theorem column_choice_equals_row_choice {n : Nat} (M : Fin n→Fin n→F)
    (p : CubicPermutationWindow.SignedPermutation n) :
    CubicSyntheticRoots.numericChoice M (castSignedChoice p) =
      (p.sign:F)*((List.finRange n).map (fun i=>M i (p.fn i))).prod := by
  have v := perm_product (fun j=>M (inverseChoice p j) j) (CubicPermutationWindow.finRange_perm p)
  have e : ((List.finRange n).map (fun j=>M (inverseChoice p j) j)).prod =
      ((List.finRange n).map (fun i=>M i (p.fn i))).prod := by
    simpa only [List.map_map,Function.comp_def,inverse_choice_left] using v.symm
  simp only [CubicSyntheticRoots.numericChoice,castSignedChoice,e]

def rawLaurentArray {n : Nat} (coef : Fin n→Fin n→Int) (ell r w : Fin n→Nat)
    (U alpha : F) (i j : Fin n) : F :=
  (coef i j:F)*U^(ell i*r j)*alpha^(ell i*w j)

theorem numeric_det_equals_canonical_expansion {n : Nat} (coef : Fin n→Fin n→Int)
    (ell r w : Fin n→Nat) (U alpha : F) (ps : List (CubicPermutationWindow.SignedPermutation n)) :
    CubicSyntheticRoots.numericDet (rawLaurentArray coef ell r w U alpha) (ps.map castSignedChoice)=
      signedArrayValue coef ell r w U alpha ps := by
  simp only [CubicSyntheticRoots.numericDet,signedArrayValue,List.map_map,Function.comp_def,
    column_choice_equals_row_choice,rawLaurentArray]

end DeterminantOrientation

#print axioms inverse_choice_right
#print axioms inverse_choice_left
#print axioms perm_product
#print axioms column_choice_equals_row_choice
#print axioms numeric_det_equals_canonical_expansion

end CubicCanonicalNorm
