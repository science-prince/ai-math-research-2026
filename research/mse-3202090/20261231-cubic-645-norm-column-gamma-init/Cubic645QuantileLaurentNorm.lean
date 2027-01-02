import CubicVerifiedRoots
import Cubic645NormInterface

/- Exact same selected Laurent minor with quantile rather than Cauchy width. -/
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
