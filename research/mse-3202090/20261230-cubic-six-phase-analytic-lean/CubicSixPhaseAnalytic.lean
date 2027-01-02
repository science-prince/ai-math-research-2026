
namespace CubicSixPhaseAnalytic

open Lean.Grind Std CubicFiniteMagnitude CubicCanonicalArchCapacity CubicArchArgumentBridge
  CubicGridPolynomialGain CubicGridBandMass CubicActualMajorant CubicDeterminantLimit
  CubicCanonicalArchMajorant CubicExponentialCentering CubicBivariate750ExactLean
open CubicCompletePermutations (completePerms)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)
open CubicDeterminantConstants (fac)
open CubicBandBounds (span)
attribute [local instance] Lean.Grind.Semiring.natCast

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

/-- One synchronized analytic inequality for the actual six-phase
    centered minor. All 18 bands use the exact same selected columns;
    the common monomial radius power has already been cancelled. -/
theorem six_phase_archimedean_bound {K R S : Nat} (hK : 11100≤K) (hR : 0<R) (hS : 0<S)
    (cols : Fin (K*6)→Fin R×Fin S) (hc : Function.Injective cols)
    (a b : Nat) (ha : 0<a) (hb : 0<b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))<36*(a:Int)^2*((K:Int)*6))
    (mag : F→E) (hm : Magnitude mag) (exp : F→F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp) (realExp : E→E) (hr : ScalarMajorant realExp)
    (heReal : ExpLaws realExp) (hOne : ∀ t : E,1-t≤realExp (-t))
    (m : Nat) (m0 : 0<m) (sBound : S≤m) (Wpos : 0<span m R S) (ell lam : F)
    (two : (2:F)≠0) (hnat : Function.Injective fun v : Nat=>(v:F))
    (Q T : E) (q1 : 1≤Q) (margin : Q-1+2*T≤eta)
    (capR : ((R*S:Nat):E)≤Q*((K*6:Nat):E))
    (capS : (S:E)≤T*((K*6:Nat):E))
    (q : E) (hq : 1<q) :
    let P := ((List.finRange (K*6)).map rowDegree).sum
    let center := (span m R S:F)*(2:F)⁻¹
    let G1 : E := geometricG a b K 6 R
    let G2 : E := geometricG a b K 6 S
    q^(2061276*K^2)*mag (numericDet
        (centeredExpArray (by decide : 0<6) exp ell lam center 1 1 m cols)
        (completeChoices F (K*6)))≤
      (fac (K*6):E)*polyScale m R S K 6*
        realExp (-(P:E)*promisedGain+q^160000*(mag ell*((m:E)*G1+G2))+
          q^(82400*(K*6))*(mag lam*G1)) := by
  dsimp only []
  let P := ((List.finRange (K*6)).map rowDegree).sum
  let C : F := (span m R S:F)*(2:F)⁻¹
  let G1 : E := geometricG a b K 6 R
  let G2 : E := geometricG a b K 6 S
  let M := q^160000*(mag ell*((m:E)*G1+G2))
  let E' := q^(82400*(K*6))*(mag lam*G1)
  let nc : E := -(P:E)*promisedGain
  let V := polyScale m R S K 6*realExp nc
  let Δ := numericDet (centeredExpArray (by decide : 0<6) exp ell lam C 1 1 m cols)
      (completeChoices F (K*6))
  have hK0 : 0<K := by omega
  have V0 : 0≤V := OrderedRing.mul_nonneg (poly_scale_nonnegative m R S K 6) (hr.nonnegative _)
  have hp : ∀ p∈completePerms (K*6),
      ((List.finRange (K*6)).map (fun i=>(mag (centerW m C cols (p.fn i)))^(rowDegree i)*
        (fac (rowDegree i):E)⁻¹)).prod≤V := by
    intro p hp
    let co := fun j : Fin (K*6)=>cols (p.fn j)
    have hi : Function.Injective co := fun _ _ e=>p.inj (hc e)
    have t := true_polynomial_band_bound mag hm co hi m hK (by decide : 0<6) m0 hR sBound
      Wpos two Q T q1 margin capR capS realExp heReal hOne hr.monotone
    have z : -((P:E)*promisedGain)=nc := by unfold nc; grind only
    change weightProduct mag co m ≤polyScale m R S K 6*realExp (-((P:E)*promisedGain)) at t
    rw [z] at t
    simpa only [weightProduct,co,C,centerW,columnZ] using t
  have H := canonical_centered_arch_bound hK0 (by decide : 0<6) hR hS cols hc a b ha hb
    shape mag hm exp he hTaylor realExp hr m ell lam C two hnat q V hq V0 hp
  change q^(gapThreshold (K*6))*mag Δ ≤ (fac (K*6):E)*(V*(q^160000)^P*realExp M*realExp E') at H
  change q^(2061276*K^2)*mag Δ≤(fac (K*6):E)*polyScale m R S K 6*realExp (nc+M+E')
  have hPower := integer_power_mul q 160000 P
  rw [←hPower,←exact_six_phase_exponent_gap K hK0,Semiring.pow_add] at H
  have pos := CubicOrderedAlgebra.power_positive q (Preorder.lt_trans OrderedRing.zero_lt_one hq) (160000*P)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  have lhs : q^(160000*P)*q^(2061276*K^2)*mag Δ =
      (q^(2061276*K^2)*mag Δ)*q^(160000*P) := by grind only
  rw [lhs] at H
  have rhs : (fac (K*6):E)*(V*q^(160000*P)*realExp M*realExp E')=
      ((fac (K*6):E)*polyScale m R S K 6*realExp (nc+M+E'))*q^(160000*P) := by
    rw [heReal.add,heReal.add]
    unfold V
    grind only
  rwa [rhs] at H

#print axioms six_phase_archimedean_bound

end CubicSixPhaseAnalytic
