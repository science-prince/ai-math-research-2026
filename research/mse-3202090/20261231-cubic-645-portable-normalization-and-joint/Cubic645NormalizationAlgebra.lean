import Init

namespace Cubic645NormalizationAlgebra
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

private theorem cast_lt (a b : Int) (h : a<b) : (a:F)<(b:F) := by
  have hn : 0<(b-a).toNat := by omega
  have g := OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 (b-a).toNat hn
  rw [Semiring.natCast_zero,←Ring.intCast_natCast,Int.toNat_of_nonneg (by omega),Ring.intCast_sub] at g
  grind only

private theorem cast_sum (xs : List Int) : (xs.sum:F)=(xs.map (fun x : Int=>(x:F))).sum := by
  induction xs with
  | nil => simp only [List.sum_nil,Ring.intCast_zero,List.map_nil]
  | cons a as ih => simp only [List.sum_cons,Ring.intCast_add,ih,List.map_cons]

private theorem scaled_sum (xs : List Int) (s : F) :
    (xs.map (fun x : Int=>(x:F)*s)).sum=(xs.sum:F)*s := by
  induction xs with
  | nil => simp only [List.sum_nil,Ring.intCast_zero,List.map_nil,Semiring.zero_mul]
  | cons a as ih => simp only [List.sum_cons,Ring.intCast_add,List.map_cons,ih,Semiring.right_distrib]

theorem rows_from_integer (K : Nat) (xs : List Int) (Kp : 0<K)
    (h : xs.sum<(7231320:Int)*(K:Int)*(K:Int)) :
    (xs.map (fun x : Int=>(x:F)*(2*(K:F)*1000000)⁻¹)).sum <
      ((602610:F)*(1000000:F)⁻¹)*((K*6:Nat):F) := by
  let D : F := 2*(K:F)*1000000
  have kp := OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 K Kp
  rw [Semiring.natCast_zero] at kp
  have hd : 0<D := OrderedRing.mul_pos
    (OrderedRing.mul_pos (by grind only : (0:F)<2) kp) (by grind only : (0:F)<1000000)
  have ic := Field.inv_mul_cancel (Preorder.ne_of_gt hd)
  have c := Field.inv_mul_cancel (by grind only : (1000000:F)≠0)
  change (xs.map (fun x : Int=>(x:F)*D⁻¹)).sum < _
  rw [scaled_sum]
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hd).mp
  rw [Semiring.mul_assoc,ic,Semiring.mul_one]
  have B : (xs.sum:F)<7231320*(K:F)*(K:F) := by
    have v := cast_lt (F:=F) _ _ h
    have n : ((7231320:Int):F)=(7231320:F) := Ring.intCast_ofNat 7231320
    simpa only [Ring.intCast_mul,Ring.intCast_natCast,n] using v
  have eq : ((602610:F)*(1000000:F)⁻¹)*((K*6:Nat):F)*D=
      7231320*(K:F)*(K:F) := by
    dsimp only [D]
    have e : ((K*6:Nat):F)=(K:F)*(6:F) := by
      rw [Semiring.natCast_mul,show ((6:Nat):F)=(6:F) by simp only [Semiring.natCast_eq_ofNat]]
    rw [e]
    calc
      _ = (7231320*(K:F)*(K:F))*((1000000:F)⁻¹*1000000) := by grind only
      _ = _ := by rw [c,Semiring.mul_one]
  rw [eq]
  exact B

theorem columns_from_integer (K : Nat) (xs : List Int) (W : Int)
    (Wp : 0<W)
    (h : (279:Int)*1000000*xs.sum < 2004278*50*(((K*6:Nat):Int))*W^2) :
    ((279:F)*(50:F)⁻¹)*(xs.map (fun x : Int=>(x:F)*((W:F)^2)⁻¹)).sum <
      ((2004278:F)*(1000000:F)⁻¹)*((K*6:Nat):F) := by
  let S : F := (W:F)^2
  let D : F := 50*1000000*S
  have w : (0:F)<(W:F) := by
    have v := cast_lt (F:=F) 0 W Wp
    simpa only [Ring.intCast_zero] using v
  have sp : 0<S := by
    dsimp only [S]
    rw [Semiring.pow_two]
    exact OrderedRing.mul_pos w w
  have Dp : 0<D := OrderedRing.mul_pos (by grind only : (0:F)<50*1000000) sp
  have invS := Field.inv_mul_cancel (Preorder.ne_of_gt sp)
  have inv50 := Field.inv_mul_cancel (by grind only : (50:F)≠0)
  have invN := Field.inv_mul_cancel (by grind only : (1000000:F)≠0)
  change ((279:F)*(50:F)⁻¹)*(xs.map (fun x : Int=>(x:F)*S⁻¹)).sum < _
  rw [scaled_sum]
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right Dp).mp
  have l : ((279:F)*(50:F)⁻¹)*((xs.sum:F)*S⁻¹)*D=279*1000000*(xs.sum:F) := by
    dsimp only [D]
    grind only
  have r : ((2004278:F)*(1000000:F)⁻¹)*((K*6:Nat):F)*D=
      2004278*50*((K*6:Nat):F)*S := by
    dsimp only [D]
    grind only
  rw [l,r]
  have H := cast_lt (F:=F) _ _ h
  have n1 : ((279:Int):F)=(279:F) := Ring.intCast_ofNat 279
  have n2 : ((1000000:Int):F)=(1000000:F) := Ring.intCast_ofNat 1000000
  have n3 : ((2004278:Int):F)=(2004278:F) := Ring.intCast_ofNat 2004278
  have n4 : ((50:Int):F)=(50:F) := Ring.intCast_ofNat 50
  simpa only [Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_natCast,n1,n2,n3,n4,S] using H

#print axioms rows_from_integer
#print axioms columns_from_integer
end Cubic645NormalizationAlgebra
