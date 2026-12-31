import Init
open Lean.Grind Std
namespace Cubic645GrowthRationalFixture
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem inv_written_ratio : ((1105:F)/100)=(221:F)/20 := by
  grind only

theorem same_endpoint_transport (log : F → F)
    (h : log (62220:F)<(1105:F)/100) :
    log (62220:F)<(221:F)/20 := by
  fail_if_success exact h
  simpa only [inv_written_ratio] using h

#print axioms inv_written_ratio
#print axioms same_endpoint_transport
end Cubic645GrowthRationalFixture
