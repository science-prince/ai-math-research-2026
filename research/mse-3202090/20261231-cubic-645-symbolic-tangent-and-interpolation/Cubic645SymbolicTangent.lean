import Cubic645EndpointNumerics

namespace Cubic645SymbolicTangent

open Lean.Grind Std Cubic645TangentNumerics Cubic645TangentTable
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def tangentHeight (r : Fin 3) (j : Fin 11) : E :=
  (-(j.val:E)*((aNum r j:E)+1000000000))*(5000000000:E)⁻¹+
    (25*(tangentShift r j:E)^2)*((558:E)*1000000*(vNum r j:E)^2)⁻¹

private theorem positive_nat {n : Nat} (h : 0<n) : (0:E)<(n:E) := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 n h

private theorem cast_strict (a b : Int) (h : a<b) : (a:E)<(b:E) := by
  have p : 0<(b-a).toNat := by omega
  have e := positive_nat (E:=E) p
  rw [←Ring.intCast_natCast,Int.toNat_of_nonneg (by omega),Ring.intCast_sub] at e
  grind only

private theorem clear_two (x y a b : E) (a0 : a≠0) (b0 : b≠0) :
    (x*a⁻¹+y*b⁻¹)*(a*b)=x*b+y*a := by
  have ai := Field.inv_mul_cancel a0
  have bi := Field.inv_mul_cancel b0
  calc
    _ = x*b*(a⁻¹*a)+y*a*(b⁻¹*b) := by grind only
    _ = _ := by rw [ai,bi,Semiring.mul_one,Semiring.mul_one]

theorem tangent_height_certified (r : Fin 3) (j : Fin 11) :
    tangentHeight (E:=E) r j<(node r j:E)*(1000000:E)⁻¹ := by
  let A : E := 5000000000
  let B : E := 558*((vNum r j:E)^2)
  let H : E := 1000000
  let X : E := -(j.val:E)*((aNum r j:E)+1000000000)
  let Y : E := 25*(tangentShift r j:E)^2
  let Z : E := (node r j:E)
  have a0 : 0<A := by dsimp only [A]; grind only
  have h0 : 0<H := by dsimp only [H]; grind only
  have vp : (0:E)<(vNum r j:E) := positive_nat (node_positive r j).2.2.1
  have B0 : 0<B := by
    have p := OrderedRing.mul_pos vp vp
    have q := OrderedRing.mul_pos (show (0:E)<558 by grind only) p
    dsimp only [B]
    simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using q
  have HB0 := OrderedRing.mul_pos h0 B0
  have den : 0<A*(H*B) := OrderedRing.mul_pos a0 HB0
  have Hcancel := Field.inv_mul_cancel (Preorder.ne_of_gt h0)
  have hh : tangentHeight (E:=E) r j=X*A⁻¹+Y*(H*B)⁻¹ := by
    unfold tangentHeight
    have q : (558:E)*1000000*(vNum r j:E)^2=H*B := by dsimp only [H,B]; grind only
    rw [q]
  have lhs : tangentHeight (E:=E) r j*(A*(H*B))=(tangentNumeratorLeft r j:E) := by
    rw [hh,clear_two _ _ _ _ (Preorder.ne_of_gt a0) (Preorder.ne_of_gt HB0)]
    unfold tangentNumeratorLeft
    dsimp only [A,H,B,X,Y]
    simp only [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_neg,Ring.intCast_ofNat,
      Semiring.natCast_eq_ofNat]
    grind only
  have rhs : (Z*H⁻¹)*(A*(H*B))=(tangentNumeratorRight r j:E) := by
    have q : (Z*H⁻¹)*(A*(H*B))=Z*A*B*(H⁻¹*H) := by grind only
    rw [q,Hcancel,Semiring.mul_one]
    unfold tangentNumeratorRight
    dsimp only [Z,A,B]
    simp only [Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_ofNat,Semiring.natCast_eq_ofNat]
    grind only
  change tangentHeight (E:=E) r j<Z*H⁻¹
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right den).mp
  rw [lhs,rhs]
  exact cast_strict _ _ (node_tangent_caps r j)

#print axioms tangent_height_certified

end Cubic645SymbolicTangent
