import Init

namespace Cubic645RealJointCastFixture

theorem abs_factor_two_casts {F : Type} [NatCast F] [IntCast F] [Mul F] [Inv F] [OfNat F 2]
    (absZ : Int → Int) (absF : F → F) (twoNorm : F)
    (cast_abs : ∀ a : Int, ((absZ a : Int) : F) = absF (a : F))
    (cast_natAbs : ∀ a : Int, ((a.natAbs : Nat) : F) = ((absZ a : Int) : F))
    (two : twoNorm = (2 : F))
    (n : Int) (j : Nat) (cent : n.natAbs = 2*j+1) :
    absF (n : F) * twoNorm⁻¹ = ((2*j+1 : Nat) : F) * (2 : F)⁻¹ := by
  fail_if_success rw [← cast_natAbs]
  rw [← cast_abs, ← cast_natAbs, cent, two]

#print axioms abs_factor_two_casts

end Cubic645RealJointCastFixture
