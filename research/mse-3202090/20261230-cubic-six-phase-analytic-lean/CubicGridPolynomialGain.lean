
namespace CubicGridPolynomialGain

open Lean.Grind Std CubicBandBounds CubicBandEnergy CubicFieldBandProduct
  CubicFiniteMagnitude CubicCanonicalArchCapacity CubicCanonicalArchMajorant
  CubicArchArgumentBridge CubicExponentialCentering
open CubicPermutationMajorant (magnitude_int_cast)
open CubicActualCauchyCoefficient (product_pow_sum)
open CubicActualMajorant (power_nonnegative)
open CubicDeterminantConstants (fac)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem displacement_as_natabs (W x : Nat) :
    displacement W x=(2*(x:Int)-(W:Int)).natAbs := by
  unfold displacement
  by_cases h : W≤2*x
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero]
    have hh : 0≤2*(x:Int)-(W:Int) := by omega
    have e : ((2*x-W:Nat):Int)=((2*(x:Int)-(W:Int)).natAbs:Int) := by
      rw [Int.natAbs_of_nonneg hh,Int.ofNat_sub h,Int.natCast_mul]
      rfl
    exact Int.ofNat.inj e
  · have le : 2*x≤W := by omega
    rw [Nat.sub_eq_zero_of_le le,Nat.zero_add]
    have hh : 0≤ -(2*(x:Int)-(W:Int)) := by omega
    have e : ((W-2*x:Nat):Int)=((2*(x:Int)-(W:Int)).natAbs:Int) := by
      rw [←Int.natAbs_neg (2*(x:Int)-(W:Int)),Int.natAbs_of_nonneg hh,Int.ofNat_sub le,Int.natCast_mul]
      omega
    exact Int.ofNat.inj e

variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E]
  [IsLinearOrder E] [OrderedRing E]

def halfSpan (m R S : Nat) : E := (span m R S:E)*(2:E)⁻¹

theorem half_span_mag {K L R S : Nat} (mag : F→E) (hm : Magnitude mag)
    (cols : Fin (K*L)→Fin R×Fin S) (m : Nat) (i : Fin (K*L)) (hW : 0<span m R S) (two : (2:F)≠0) :
    mag ((columnZ (fun j=>(cols j).1.val) (fun j=>(cols j).2.val) m
      ((span m R S:F)*(2:F)⁻¹) i)) =
      halfSpan m R S*ratio (gridDisplacement cols m i) (span m R S) := by
  let W := span m R S
  let X := (cols i).1.val*m+(cols i).2.val
  change mag ((X:F)-(W:F)*(2:F)⁻¹) =_
  have e : (X:F)-(W:F)*(2:F)⁻¹ = ((2*(X:Int)-(W:Int):Int):F)*(2:F)⁻¹ := by
    have z := Ring.intCast_add (α:=F) 1 1
    change ((2:Int):F)=((1:Int):F)+((1:Int):F) at z
    rw [Ring.intCast_one] at z
    have iTwo : ((2:Int):F)=(2:F) := by grind only
    simp only [Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast,iTwo]
    have g := Field.mul_inv_cancel two
    grind only
  rw [e,hm.multiply,magnitude_int_cast mag hm,hm.inverse,mag_two mag hm,
    ←displacement_as_natabs W X]
  have c := Field.mul_inv_cancel (Preorder.ne_of_gt (nat_pos (E:=E) hW))
  change (displacement W X:E)*(2:E)⁻¹=((W:E)*(2:E)⁻¹)*((displacement W X:E)*(W:E)⁻¹)
  grind only

def weightProduct {K L R S : Nat} (mag : F→E) (cols : Fin (K*L)→Fin R×Fin S) (m : Nat) : E :=
  ((List.finRange (K*L)).map (fun i=>
    (mag (centerW m ((span m R S:F)*(2:F)⁻¹) cols i))^(rowDegree i)*(fac (rowDegree i):E)⁻¹)).prod

def bandEnergy {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S) (m : Nat) : E :=
  ((List.range' 2 18).map (fun h=>(((centralRows cols m h).map rowDegree).sum:E)*
        ((h+1:Nat):E)⁻¹)).sum

def polyScale (m R S K L : Nat) : E :=
  (halfSpan m R S)^((List.finRange (K*L)).map rowDegree).sum*
  ((List.finRange (K*L)).map (fun i=>(fac (rowDegree i):E)⁻¹)).prod

theorem polynomial_normalization {K L R S : Nat} (mag : F→E) (hm : Magnitude mag)
    (cols : Fin (K*L)→Fin R×Fin S) (m : Nat) (Wpos : 0<span m R S) (two : (2:F)≠0) :
    weightProduct mag cols m=polyScale m R S K L*
      ((List.finRange (K*L)).map (fun i=>(ratio (gridDisplacement cols m i) (span m R S):E)^(rowDegree i))).prod := by
  unfold weightProduct centerW polyScale
  simp only [half_span_mag mag hm _ _ _ Wpos two,CommSemiring.mul_pow,Semiring.mul_assoc]
  rw [CubicDeterminantListLaws.product_map_pair,product_pow_sum,
    CubicDeterminantListLaws.product_map_pair]
  grind only

theorem poly_scale_nonnegative (m R S K L : Nat) : (0:E)≤polyScale m R S K L := by
  unfold polyScale halfSpan
  have h1 : 0≤(span m R S:E) := OrderedRing.natCast_nonneg
  have h2 : 0≤(2:E)⁻¹ := Field.IsOrdered.inv_nonneg_iff.mpr
    (Preorder.le_of_lt (by have h := OrderedRing.zero_lt_one (R:=E); grind only))
  refine OrderedRing.mul_nonneg (power_nonnegative _ (OrderedRing.mul_nonneg h1 h2) _) ?_
  exact prod_nonnegative _ _ (fun _ _=>Field.IsOrdered.inv_nonneg_iff.mpr OrderedRing.natCast_nonneg)

theorem grid_polynomial_bounded_by_band_energy {K L R S : Nat}
    (mag : F→E) (hm : Magnitude mag) (cols : Fin (K*L)→Fin R×Fin S) (m : Nat)
    (Wpos : 0<span m R S) (two : (2:F)≠0)
    (exp : E→E) (he : ExpLaws exp) (hOne : ∀ t : E,1-t≤exp (-t)) :
    weightProduct mag cols m≤polyScale m R S K L*exp (-(bandEnergy cols m)) := by
  rw [polynomial_normalization mag hm cols m Wpos two]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (poly_scale_nonnegative m R S K L)
  have h := relative_polynomial_gain (List.finRange (K*L)) (gridDisplacement cols m) rowDegree
    (span m R S) Wpos (fun i _=>gridDisplacement_le cols m i) exp he hOne
  rwa [exact_grid_tail_energy cols m Wpos] at h

#print axioms displacement_as_natabs
#print axioms half_span_mag
#print axioms polynomial_normalization
#print axioms poly_scale_nonnegative
#print axioms grid_polynomial_bounded_by_band_energy

end CubicGridPolynomialGain
