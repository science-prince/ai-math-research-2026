import Init
namespace Cubic645GeometryBudgetSymbolic
open Lean.Grind Std
attribute [local instance] Lean.Grind.Semiring.natCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem sum_frac (a b c d : F) (bp : 0 < b) (dp : 0 < d) :
    a/b+c/d=(a*d+b*c)/(b*d) := by
  have hb := Lean.Grind.Field.inv_mul_cancel (Lean.Grind.Preorder.ne_of_gt bp)
  have hd := Lean.Grind.Field.inv_mul_cancel (Lean.Grind.Preorder.ne_of_gt dp)
  simp only [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.inv_mul]
  grind only

theorem width_symbolic (n d : F) (dp : 0<d) :
    (7909/2000:F)*((53/8:F)+(n/d)/(6469/1000:F)) =
      ((7909:F)*(53*d*6469+8*n*1000))/(2000*(8*d*6469)) := by
  have hd := Lean.Grind.Field.inv_mul_cancel (Lean.Grind.Preorder.ne_of_gt dp)
  simp only [Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.inv_mul,Lean.Grind.Field.inv_inv]
  grind only

theorem small_factors_pos :
    0 < (2000:Nat)*(8*(5000*12045)*6469) := by
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (by decide) (by decide))) (by decide))

theorem cast_count_pos (n : Nat) (hn : (0:F)<(n:F)) : (0:F)<((n*6:Nat):F) := by
  simp only [Lean.Grind.Semiring.natCast_mul]
  rw [←Lean.Grind.Semiring.ofNat_eq_natCast 6]
  exact Lean.Grind.OrderedRing.mul_pos hn (by grind only)

theorem safe_small_reciprocal_denominator : (8000:Nat) ≤ 645^13 := by decide +kernel

theorem full_cutoff_nat_power : (645:Nat)^3=268336125 := by decide +kernel

theorem numerator_denominator_transport (sn sd : Nat) (hd : (0:F)<(sd:F)) :
    (7909/2000:F)*((53/8:F)+((sn:F)/(sd:F))/(6469/1000:F)) =
      ((7909*(53*sd*6469+8*sn*1000):Nat):F)/((2000*(8*sd*6469):Nat):F) := by
  have h := width_symbolic (sn:F) (sd:F) hd
  simpa only [Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_add,
    ←Lean.Grind.Semiring.ofNat_eq_natCast 7909,←Lean.Grind.Semiring.ofNat_eq_natCast 53,
    ←Lean.Grind.Semiring.ofNat_eq_natCast 6469,←Lean.Grind.Semiring.ofNat_eq_natCast 8,
    ←Lean.Grind.Semiring.ofNat_eq_natCast 1000,←Lean.Grind.Semiring.ofNat_eq_natCast 2000] using h

#print axioms numerator_denominator_transport

#print axioms safe_small_reciprocal_denominator
#print axioms full_cutoff_nat_power
#print axioms sum_frac
#print axioms width_symbolic
#print axioms small_factors_pos
#print axioms cast_count_pos
end Cubic645GeometryBudgetSymbolic
