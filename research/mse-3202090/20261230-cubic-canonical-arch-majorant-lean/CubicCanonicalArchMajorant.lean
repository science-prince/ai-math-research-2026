
namespace CubicCanonicalArchMajorant

open Lean.Grind Std CubicCanonicalArchCapacity CubicArchArgumentBridge CubicFiniteMagnitude
  CubicExponentialCentering CubicActualCauchyCoefficient CubicDeterminantLimit
  CubicActualMajorant CubicPermutationMajorant
open CubicDeterminantConstants (fac)
open CubicCompletePermutations (completePerms)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)

attribute [local instance] Lean.Grind.Semiring.natCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E]
  [IsLinearOrder E] [OrderedRing E]

structure ScalarMajorant (realExpo : E→E) : Prop where
  nonnegative : ∀ x,0≤realExpo x
  monotone : ∀ x y,x≤y→realExpo x≤realExpo y
  taylor_upper : ∀ x,0≤x→∀ n,partialExp x n≤realExpo x

def centerW {K L R S : Nat} (m : Nat) (C : F) (cols : Fin (K*L)→Fin R×Fin S)
    (j : Fin (K*L)) : F :=
  columnZ (fun j=>(cols j).1.val) (fun j=>(cols j).2.val) m C j

/-- Claimed norm bound is for the literal centered array, with the
    exact signed permutation count and exact two geometric capacities.
    The only per-permutation bound still provided is the polynomial
    weight (the column distribution step). -/
theorem canonical_centered_arch_bound {K L R S : Nat} (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S)
    (cols : Fin (K*L)→Fin R×Fin S) (hc : Function.Injective cols)
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))<36*(a:Int)^2*((K:Int)*(L:Int)))
    (mag : F→E) (hm : Magnitude mag) (exp : F→F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp) (realExp : E→E) (hr : ScalarMajorant realExp)
    (m : Nat) (ell lam C : F) (two : (2:F)≠0)
    (hnat : Function.Injective fun v : Nat=>(v:F))
    (q V : E) (hq : 1<q) (V0 : 0≤V)
    (poly : ∀ p∈completePerms (K*L),
      ((List.finRange (K*L)).map (fun i=>
        (mag (centerW m C cols (p.fn i)))^(rowDegree i)*(fac (rowDegree i):E)⁻¹)).prod≤V) :
    q^(gapThreshold (K*L))*mag (numericDet (centeredExpArray hL exp ell lam C 1 1 m cols)
        (completeChoices F (K*L))) ≤
      (fac (K*L):E)*(V*(q^160000)^((List.finRange (K*L)).map rowDegree).sum*
        realExp (q^160000*(mag ell*((m:E)*geometricG a b K L R+geometricG a b K L S)))*
        realExp (q^(82400*(K*L))*(mag lam*geometricG a b K L R))) := by
  let rho := q^160000
  let y0 := q^(82400*(K*L))
  let P := ((List.finRange (K*L)).map rowDegree).sum
  let A := fun i : Fin (K*L)=>tau hL i*ell
  let B := fun i : Fin (K*L)=> -(tau hL i*lam)
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let zr := centerW m C cols
  let G1 : E := geometricG a b K L R
  let G2 : E := geometricG a b K L S
  let pm := mag ell*((m:E)*G1+G2)
  let qm := mag lam*G1
  let M1 := fun p=>realExp (rho*argNorm mag A zr p)
  let M2 := fun p=>realExp (y0*argNorm mag B (fun j=>(r j:F)) p)
  have q0 : 0≤q := Preorder.le_of_lt (Preorder.lt_trans OrderedRing.zero_lt_one hq)
  have rho0 : 0≤rho := power_nonnegative _ q0 _
  have y00 : 0≤y0 := power_nonnegative _ q0 _
  have hM1 : ∀ p,0≤M1 p := fun p=>hr.nonnegative _
  have hM2 : ∀ p,0≤M2 p := fun p=>hr.nonnegative _
  have h1 (p) (t : Nat) :
      partialExp (rho*argNorm mag A zr p) t≤M1 p :=
    hr.taylor_upper _ (OrderedRing.mul_nonneg rho0 (hm.nonnegative _)) t
  have h2 (p) (t : Nat) :
      partialExp (y0*argNorm mag B (fun j=>(r j:F)) p) t≤M2 p :=
    hr.taylor_upper _ (OrderedRing.mul_nonneg y00 (hm.nonnegative _)) t
  rw [actual_exponential_matrix hL exp]
  have h := actual_determinant_weighted_majorant mag hm exp he hTaylor
    1 A B rowDegree zr (fun j=>(r j:F)) q hq two hnat M1 M2 hM1 h1 h2
  refine IsPreorder.le_trans _ _ _ h ?_
  change ((completePerms (K*L)).map (fun p=>prefNorm mag 1 rowDegree zr p*rho^P*M1 p*M2 p)).sum≤
    (fac (K*L):E)*(V*rho^P*realExp (rho*pm)*realExp (y0*qm))
  apply perm_sum_uniform
  intro p hp
  have cap := actual_argument_capacity mag hm hK hL hR hS cols hc p a b ha hb shape m C ell lam two
  have mp : M1 p≤realExp (rho*pm) :=
    hr.monotone _ _ (OrderedRing.mul_le_mul_of_nonneg_left cap.1 rho0)
  have mq : M2 p≤realExp (y0*qm) :=
    hr.monotone _ _ (OrderedRing.mul_le_mul_of_nonneg_left cap.2 y00)
  have pv : prefNorm mag 1 rowDegree zr p≤V := by
    rw [pref_norm_product mag hm 1 rowDegree zr p hp]
    simpa only [Semiring.one_mul,zr] using poly p hp
  have P0 := power_nonnegative rho rho0 P
  have U0 := OrderedRing.mul_nonneg V0 P0
  calc
    _ ≤ V*rho^P*M1 p*M2 p := OrderedRing.mul_le_mul_of_nonneg_right
      (OrderedRing.mul_le_mul_of_nonneg_right (OrderedRing.mul_le_mul_of_nonneg_right pv P0) (hM1 p))
      (hM2 p)
    _ ≤ V*rho^P*realExp (rho*pm)*M2 p := OrderedRing.mul_le_mul_of_nonneg_right
      (OrderedRing.mul_le_mul_of_nonneg_left mp U0) (hM2 p)
    _ ≤ _ := OrderedRing.mul_le_mul_of_nonneg_left mq (OrderedRing.mul_nonneg U0 (hr.nonnegative _))

#print axioms canonical_centered_arch_bound

end CubicCanonicalArchMajorant
