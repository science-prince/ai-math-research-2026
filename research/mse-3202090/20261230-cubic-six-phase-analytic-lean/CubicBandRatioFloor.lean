
namespace CubicBandRatioFloor

open Lean.Grind Std CubicFiniteMagnitude CubicBandEnergy CubicFieldBandProduct
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def u (h : Nat) : Nat := 5*h-8
def numerator (h : Nat) : Nat := 10*(u h)^2-3
def floorNumerator (h : Nat) : Nat := numerator h/(h+1)
def bandPoint (h : Nat) : E := (u h:E)*(100:E)⁻¹
def correction : E := (3:E)*(100000:E)⁻¹
def bandCoefficient (h : Nat) : E := ((bandPoint (E:=E) h)^2-correction)*((h+1:Nat):E)⁻¹

theorem floor_numerators_exact :
    ((List.range' 2 18).map floorNumerator).sum=31880 := by decide +kernel

theorem floor_coeff_le (h : Nat) (hh : 2≤h) :
    (floorNumerator h:E)*(100000:E)⁻¹≤bandCoefficient h := by
  let W : E := ((h+1:Nat):E)
  let A : E := 100
  let B : E := 100000
  have one := OrderedRing.zero_lt_one (R:=E)
  have Apos : 0<A := by unfold A; grind only
  have Bpos : 0<B := by unfold B; grind only
  have Wpos : 0<W := nat_pos (by omega)
  have Ainv := Field.mul_inv_cancel (Preorder.ne_of_gt Apos)
  have Binv := Field.mul_inv_cancel (Preorder.ne_of_gt Bpos)
  have Winv := Field.mul_inv_cancel (Preorder.ne_of_gt Wpos)
  have jpos : 0<u h := by unfold u; omega
  have j1 := Nat.one_le_pow 2 (u h) jpos
  have t : 3≤10*(u h)^2 := by have e := Nat.mul_le_mul_left 10 j1; omega
  have z : numerator h+3=10*(u h)^2 := Nat.sub_add_cancel t
  have np := congrArg (fun n : Nat=>(n:E)) z
  simp only [Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_pow] at np
  have nc3 : ((3:Nat):E)=(3:E) := by
    change ((2+1:Nat):E)=(3:E)
    rw [Semiring.natCast_succ]
    change ((1+1:Nat):E)+1=(3:E)
    rw [Semiring.natCast_succ,Semiring.natCast_one]
    grind only
  have nc10 : ((10:Nat):E)=(10:E) := by
    change ((5+5:Nat):E)=(10:E)
    have tt : ((5:Nat):E)=(5:E) := by
      change ((2+3:Nat):E)=(5:E)
      rw [Semiring.natCast_add,nc3]
      change ((1+1:Nat):E)+3=(5:E)
      rw [Semiring.natCast_succ,Semiring.natCast_one]
      grind only
    rw [Semiring.natCast_add,tt]
    grind only
  rw [nc3,nc10] at np
  have cc := nat_le_cast (E:=E) (Nat.div_mul_le_self (numerator h) (h+1))
  change ((floorNumerator h*(h+1):Nat):E)≤(numerator h:E) at cc
  rw [Semiring.natCast_mul] at cc
  change (floorNumerator h:E)*W≤(numerator h:E) at cc
  have p : 0<B*W := OrderedRing.mul_pos Bpos Wpos
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
  change ((floorNumerator h:E)*B⁻¹)*(B*W)≤
    ((((u h:E)*A⁻¹)^2-(3:E)*B⁻¹)*W⁻¹)*(B*W)
  have e1 : ((floorNumerator h:E)*B⁻¹)*(B*W)=(floorNumerator h:E)*W := by grind only
  have e2 : (((u h:E)*A⁻¹)^2-(3:E)*B⁻¹)*W⁻¹*(B*W)=
      (((u h:E)*A⁻¹)^2)*B-3 := by grind only
  have e3 : ((u h:E)*A⁻¹)^2*B=10*(u h:E)^2 := by
    have s : B=10*A^2 := by unfold A B; grind only
    have t : ((u h:E)*A⁻¹)^2*A^2=(u h:E)^2 := by
      have s : ((u h:E)*A⁻¹)*A=(u h:E) := by grind only
      rw [←CommSemiring.mul_pow,s]
    rw [s,CommSemiring.mul_comm (10:E),←Semiring.mul_assoc,t]
    grind only
  rw [e1,e2,e3,←np]
  have ee : (numerator h:E)+3-3=(numerator h:E) := by grind only
  rwa [ee]

theorem band_sum_at_least_exact_floor :
    ((31880:Nat):E)*(100000:E)⁻¹≤
      ((List.range' 2 18).map (bandCoefficient (E:=E))).sum := by
  have h := sum_order (List.range' 2 18)
    (fun h=>(floorNumerator h:E)*(100000:E)⁻¹) bandCoefficient
    (fun h hh=>floor_coeff_le h (by obtain ⟨j,hj,t⟩ := List.mem_range'.mp hh; omega))
  rw [CubicDeterminantListLaws.sum_map_mul_right,←nat_cast_list_sum,floor_numerators_exact] at h
  exact h

theorem band_sum_strict_0315 :
    ((31500:Nat):E)*(100000:E)⁻¹<
      ((List.range' 2 18).map (bandCoefficient (E:=E))).sum := by
  have h : ((31500:Nat):E)<((31880:Nat):E) := CubicArchArgumentBridge.cast_nat_strict (by decide)
  have q : (0:E)<(100000:E) := by have one := OrderedRing.zero_lt_one (R:=E); grind only
  exact Preorder.lt_of_lt_of_le (OrderedRing.mul_lt_mul_of_pos_right h
    (Field.IsOrdered.inv_pos_iff.mpr q)) band_sum_at_least_exact_floor

#print axioms floor_numerators_exact
#print axioms floor_coeff_le
#print axioms band_sum_at_least_exact_floor
#print axioms band_sum_strict_0315

end CubicBandRatioFloor
