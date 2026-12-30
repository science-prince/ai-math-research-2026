
namespace CubicGridBandMass

open Lean.Grind Std CubicBandBounds CubicCanonicalArchCapacity CubicArchArgumentBridge
  CubicGridPolynomialGain CubicFieldBandProduct CubicBandMassInequalities CubicBandRatioFloor
  CubicFiniteMagnitude CubicExponentialCentering CubicCanonicalArchMajorant
attribute [local instance] Lean.Grind.Semiring.natCast
variable {F E : Type} [Field F] [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def eta : E := (8:E)*(100:E)⁻¹
def promisedGain : E := ((31500:Nat):E)*(100000:E)⁻¹

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem cast_of_nat_sub (a b : Nat) (h : b≤a) : ((a-b:Nat):E)=(a:E)-(b:E) := by
  have e := congrArg (fun d : Nat=>(d:E)) (Nat.sub_add_cancel h)
  rw [Semiring.natCast_add] at e
  grind only

theorem band_point_affine (h : Nat) (hh : 2≤h) :
    (h:E)=20*(bandPoint h+eta) := by
  have C : 0<(100:E) := by have h := OrderedRing.zero_lt_one (R:=E); grind only
  have I := Field.mul_inv_cancel (Preorder.ne_of_gt C)
  have en : ((u h:Nat):E)=5*(h:E)-8 := by
    unfold u
    rw [cast_of_nat_sub  (5*h) 8 (by omega),Semiring.natCast_mul]
    have n5 : ((5:Nat):E)=(5:E) := (Semiring.ofNat_eq_natCast (α:=E) 5).symm
    have n8 : ((8:Nat):E)=(8:E) := (Semiring.ofNat_eq_natCast (α:=E) 8).symm
    change ((5:Nat):E)*(h:E)-((8:Nat):E)=_
    rw [n5,n8]
  unfold bandPoint eta
  rw [en]
  have q := congrArg (fun (x:E)=>(h:E)*x) I
  grind only

theorem error_coeff_enough (K : Nat) (hK : 11100≤K) :
    (1:E)≤4*((K:E)-1)*correction := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have pos : 0<(100000:E) := by grind only
  have I := Field.mul_inv_cancel (Preorder.ne_of_gt pos)
  have ka : (11100:E)≤(K:E) := by
    rw [Semiring.ofNat_eq_natCast 11100]
    exact nat_le_cast hK
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  unfold correction
  have t : (4*((K:E)-1)*(3*(100000:E)⁻¹))*(100000:E)=4*((K:E)-1)*3 := by
    grind only
  rw [Semiring.one_mul,t]
  grind only

theorem actual_relative_mass {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S)
    (hc : Function.Injective cols) (m h : Nat) (hK : 11100≤K) (hL : 0<L)
    (hm : 0<m) (hR : 0<R) (hS : S≤m) (hlo : 2≤h) (hhi : h≤20)
    (Q T : E) (q1 : 1≤Q) (margin : Q-1+2*T≤eta)
    (capR : ((R*S:Nat):E)≤Q*((K*L:Nat):E))
    (capS : (S:E)≤T*((K*L:Nat):E)) :
    (((List.finRange (K*L)).map rowDegree).sum:E)*((bandPoint (E:=E) h)^2-correction)
      ≤ (((centralRows cols m h).map rowDegree).sum:E) := by
  let N := ((K*L:Nat):E)
  let ids := centralRows cols m h
  let count := (ids.length:E)
  let mass := ((ids.map rowDegree).sum:E)
  let P := (((List.finRange (K*L)).map rowDegree).sum:E)
  have hK0 : 0<K := by omega
  have hN0 : 0<N := nat_pos (Nat.mul_pos hK0 hL)
  have hc' := actual_selected_band_weights hL m h cols hc hm hR hS hhi
  have n20 : ((20:Nat):E)=(20:E) := (Semiring.ofNat_eq_natCast (α:=E) 20).symm
  have n40 : ((40:Nat):E)=(40:E) := (Semiring.ofNat_eq_natCast (α:=E) 40).symm
  have n2 : ((2:Nat):E)=(2:E) := (Semiring.ofNat_eq_natCast (α:=E) 2).symm
  have hCount : 20*N≤20*count+(20-(h:E))*((R*S:Nat):E)+40*(S:E) := by
    have t := nat_le_cast (E:=E) hc'.1
    simp only [Semiring.natCast_mul,Semiring.natCast_add,cast_of_nat_sub 20 h hhi] at t
    change ((20:Nat):E)*((K:E)*(L:E))≤((20:Nat):E)*count+
      (((20:Nat):E)-(h:E))*(R:E)*(S:E)+((40:Nat):E)*(S:E) at t
    rw [n20,n40,Semiring.mul_assoc (20-(h:E)),←Semiring.natCast_mul,←Semiring.natCast_mul] at t
    exact t
  have hDegree : count^2≤2*(L:E)*mass+(L:E)*count := by
    have t := nat_le_cast (E:=E) hc'.2
    simp only [Semiring.natCast_pow,Semiring.natCast_mul,Semiring.natCast_add] at t
    change count^2≤((2:Nat):E)*(L:E)*mass+(L:E)*count at t
    rw [n2] at t
    exact t
  have nh : 0≤(h:E) := OrderedRing.natCast_nonneg
  have nh2 : 0≤20-(h:E) := by
    have t := nat_le_cast (E:=E) hhi
    change (h:E)≤((20:Nat):E) at t
    rw [n20] at t
    grind only
  have cnt := relative_column_count N count ((R*S:Nat):E) (S:E) (h:E) (bandPoint h) Q T eta
    hN0 nh nh2 q1 (band_point_affine h hlo) margin capR capS hCount
  have K1 : (1:E)≤(K:E) := by
    rw [←Semiring.natCast_one]
    exact nat_le_cast (by omega : 1≤K)
  have Nrel : N=(K:E)*(L:E) := Semiring.natCast_mul K L
  have Prel : 2*P=((K:E)-1)*N := by
    have h := congrArg (fun x : Nat=>(x:E)) (canonical_total_degree hK0 hL)
    simp only [Semiring.natCast_mul,cast_of_nat_sub K 1 (by omega),Semiring.natCast_one] at h
    change ((2:Nat):E)*P=((K:E)-1)*((K:E)*(L:E)) at h
    rw [n2,←Semiring.natCast_mul] at h
    exact h
  have p0 : 0≤(bandPoint h:E) :=
    OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
      (Field.IsOrdered.inv_nonneg_iff.mpr (by have h := OrderedRing.zero_lt_one (R:=E); grind only))
  exact relative_degree_mass (K:E) (L:E) N P count mass (bandPoint h) correction
    K1 (nat_pos hL) hN0 Nrel Prel p0 cnt hDegree (error_coeff_enough K hK)

theorem actual_telescope_weight {K L R S : Nat} (cols : Fin (K*L)→Fin R×Fin S)
    (hc : Function.Injective cols) (m : Nat) (hK : 11100≤K) (hL : 0<L)
    (hm : 0<m) (hR : 0<R) (hS : S≤m)
    (Q T : E) (q1 : 1≤Q) (margin : Q-1+2*T≤eta)
    (capR : ((R*S:Nat):E)≤Q*((K*L:Nat):E))
    (capS : (S:E)≤T*((K*L:Nat):E)) :
    (((List.finRange (K*L)).map rowDegree).sum:E)*promisedGain≤bandEnergy cols m := by
  let P := (((List.finRange (K*L)).map rowDegree).sum:E)
  have P0 : 0≤P := OrderedRing.natCast_nonneg
  have z := OrderedRing.mul_le_mul_of_nonneg_left
    (Preorder.le_of_lt (band_sum_strict_0315 (E:=E))) P0
  apply IsPreorder.le_trans _ _ _ z
  rw [←CubicDeterminantListLaws.sum_map_mul_left]
  apply sum_order
  intro h hh
  have bounds : 2≤h ∧ h≤20 := by obtain ⟨j,hj,t⟩ := List.mem_range'.mp hh; omega
  have x := actual_relative_mass cols hc m h hK hL hm hR hS bounds.1 bounds.2 Q T q1 margin capR capS
  unfold bandCoefficient
  rw [←Semiring.mul_assoc]
  exact OrderedRing.mul_le_mul_of_nonneg_right x
    (Field.IsOrdered.inv_nonneg_iff.mpr OrderedRing.natCast_nonneg)

theorem true_polynomial_band_bound {K L R S : Nat} (mag : F→E) (hm : Magnitude mag)
    (cols : Fin (K*L)→Fin R×Fin S) (hc : Function.Injective cols)
    (m : Nat) (hK : 11100≤K) (hL : 0<L) (m0 : 0<m) (hR : 0<R) (hS : S≤m)
    (Wpos : 0<span m R S) (two : (2:F)≠0)
    (Q T : E) (q1 : 1≤Q) (margin : Q-1+2*T≤eta)
    (capR : ((R*S:Nat):E)≤Q*((K*L:Nat):E))
    (capS : (S:E)≤T*((K*L:Nat):E))
    (exp : E→E) (he : ExpLaws exp) (hOne : ∀ t : E,1-t≤exp (-t))
    (mono : ∀ a b,a≤b→exp a≤exp b) :
    weightProduct mag cols m≤polyScale m R S K L*
      exp (-((((List.finRange (K*L)).map rowDegree).sum:E)*promisedGain)) := by
  have base := grid_polynomial_bounded_by_band_energy mag hm cols m Wpos two exp he hOne
  have h := actual_telescope_weight cols hc m hK hL m0 hR hS Q T q1 margin capR capS
  have rev : -(bandEnergy cols m:E)≤
      -((((List.finRange (K*L)).map rowDegree).sum:E)*promisedGain) := by grind only
  exact IsPreorder.le_trans _ _ _ base
    (OrderedRing.mul_le_mul_of_nonneg_left (mono _ _ rev) (poly_scale_nonnegative m R S K L))

#print axioms cast_of_nat_sub
#print axioms band_point_affine
#print axioms error_coeff_enough
#print axioms actual_relative_mass
#print axioms actual_telescope_weight
#print axioms true_polynomial_band_bound

end CubicGridBandMass
