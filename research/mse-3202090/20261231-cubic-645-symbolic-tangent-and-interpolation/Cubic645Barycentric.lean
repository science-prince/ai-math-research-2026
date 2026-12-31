import Init

namespace Cubic645Barycentric

open Lean.Grind Std

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

private theorem pos_nat {n : Nat} (h : 0<n) : (0:F)<(n:F) := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 n h

def blockIndex (K k : Nat) : Nat := (20*k)/(2*K)
def blockRemain (K k : Nat) : Nat := (20*k)%(2*K)
def weight (K k : Nat) : F := (blockRemain K k:F)*((2*K:Nat):F)⁻¹
def scaledLerp (B : Nat→Int) (K k : Nat) : Int :=
  ((2*K:Nat):Int)*B (blockIndex K k) -
    (blockRemain K k:Int)*B (blockIndex K k) +
      (blockRemain K k:Int)*B (blockIndex K k+1)

theorem canonical_interp_indices (K k : Nat) (hk : k<K) :
    blockIndex K k<10 ∧ blockRemain K k<2*K := by
  have w0 : 0<2*K := by omega
  exact ⟨(Nat.div_lt_iff_lt_mul w0).mpr (by omega),Nat.mod_lt _ w0⟩

theorem canonical_interp_weight (K k : Nat) (hk : k<K) :
    (0:F)≤weight K k ∧ (weight K k:F)≤1 := by
  have w : (0:F)<((2*K:Nat):F) := pos_nat (by omega)
  have h := (canonical_interp_indices K k hk).2
  have b : (blockRemain K k:F)≤((2*K:Nat):F) :=
    OrderedRing.natCast_le_natCast_of_le (R:=F) _ _ (by omega)
  constructor
  · exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr w))
  · unfold weight
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right w).mp
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt w),Semiring.mul_one,Semiring.one_mul]
    exact b

theorem grade_is_barycentric (K k : Nat) (hk : k<K) :
    (k:F)*(K:F)⁻¹=
      (1-weight K k)*((blockIndex K k:F)*(10:F)⁻¹) +
        weight K k*((((blockIndex K k+1:Nat):F))*(10:F)⁻¹) := by
  let W : F := ((2*K:Nat):F)
  let Q : F := (blockRemain K k:F)
  let J : F := (blockIndex K k:F)
  let Kf : F := (K:F)
  let kf : F := (k:F)
  let T : F := 10
  have K0p : (0:F)<Kf := pos_nat (by omega)
  have Wp : 0<W := pos_nat (by omega)
  have Tp : 0<T := by dsimp only [T]; grind only
  have Dp := OrderedRing.mul_pos Wp Tp
  have invK := Field.inv_mul_cancel (Preorder.ne_of_gt K0p)
  have invW := Field.inv_mul_cancel (Preorder.ne_of_gt Wp)
  have invT := Field.inv_mul_cancel (Preorder.ne_of_gt Tp)
  have hw : W=(2:F)*Kf := by
    change ((2*K:Nat):F)=(2:F)*(K:F)
    rw [Semiring.natCast_mul]
    simp only [Semiring.natCast_eq_ofNat]
  have D : Q+W*J=20*kf := by
    have h := congrArg (fun i : Nat=>(i:F)) (Nat.mod_add_div (20*k) (2*K))
    change (((blockRemain K k)+(2*K)*(blockIndex K k):Nat):F)=((20*k:Nat):F) at h
    dsimp only [Q,W,J,kf]
    rw [Semiring.natCast_mul]
    simp only [Semiring.natCast_add,Semiring.natCast_mul] at h
    simpa only [Semiring.natCast_eq_ofNat] using h
  have J1 : (((blockIndex K k+1:Nat):F))=J+1 := by
    simp only [Semiring.natCast_add,Semiring.natCast_one,J]
  rw [J1]
  change kf*Kf⁻¹=(1-Q*W⁻¹)*(J*T⁻¹)+(Q*W⁻¹)*((J+1)*T⁻¹)
  let L := kf*Kf⁻¹
  let R := (1-Q*W⁻¹)*(J*T⁻¹)+(Q*W⁻¹)*((J+1)*T⁻¹)
  change L=R
  have lhs : L*(W*T)=20*kf := by
    rw [hw]
    calc
      _ = ((2:F)*T)*kf*(Kf⁻¹*Kf) := by unfold L; grind only
      _ = _ := by rw [invK,Semiring.mul_one]; dsimp only [T]; grind only
  have rhs : R*(W*T)=20*kf := by
    calc
      _ = (W*J+Q*(W⁻¹*W))*(T⁻¹*T) := by unfold R; grind only
      _ = _ := by rw [invW,invT,Semiring.mul_one,Semiring.mul_one,Semiring.add_comm (W*J) Q,D]
  have M := lhs.trans rhs.symm
  exact IsPartialOrder.le_antisymm _ _
    ((Field.IsOrdered.mul_le_mul_iff_of_pos_right Dp).mp (by rw [M]; exact IsPreorder.le_refl _))
    ((Field.IsOrdered.mul_le_mul_iff_of_pos_right Dp).mp (by rw [M]; exact IsPreorder.le_refl _))

theorem scaled_lerp_barycentric (B : Nat→Int) (K k : Nat) (hk : k<K) :
    (scaledLerp B K k:F)*((2*K:Nat):F)⁻¹=
      (1-weight K k)*(B (blockIndex K k):F) +
        weight K k*(B (blockIndex K k+1):F) := by
  let W : F := ((2*K:Nat):F)
  let Q : F := (blockRemain K k:F)
  let b : F := (B (blockIndex K k):F)
  let c : F := (B (blockIndex K k+1):F)
  have Wp : 0<W := pos_nat (by omega)
  have i := Field.mul_inv_cancel (Preorder.ne_of_gt Wp)
  have h : (scaledLerp B K k:F)=W*b-Q*b+Q*c := by
    simp only [scaledLerp,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast,W,Q,b,c]
  rw [h]
  change (W*b-Q*b+Q*c)*W⁻¹=(1-Q*W⁻¹)*b+(Q*W⁻¹)*c
  calc
    _ = b*(W*W⁻¹)-Q*b*W⁻¹+Q*c*W⁻¹ := by grind only
    _ = _ := by rw [i,Semiring.mul_one]; grind only

theorem affine_monotone {θ a b A B : F}
    (θ0 : 0≤θ) (θ1 : θ≤1) (ha : a≤A) (hb : b≤B) :
    (1-θ)*a+θ*b≤(1-θ)*A+θ*B := by
  have o : 0≤1-θ := by grind only
  exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left ha o)
    (OrderedRing.mul_le_mul_of_nonneg_left hb θ0)

#print axioms canonical_interp_indices
#print axioms canonical_interp_weight
#print axioms grade_is_barycentric
#print axioms scaled_lerp_barycentric
#print axioms affine_monotone

end Cubic645Barycentric
