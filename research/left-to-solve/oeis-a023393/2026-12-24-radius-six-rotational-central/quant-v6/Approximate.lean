import Lean
set_option warningAsError true
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace A023393Approx
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def sqnorm (x y : R) : R := x*x+y*y

theorem opposite_projection (x y u v : R) :
    sqnorm (x-u) (y-v) + sqnorm (x+u) (y+v) =
      2*(sqnorm x y + sqnorm u v) := by
  unfold sqnorm
  grind

theorem loss_is_squared (baseA baseB distApart distMid allowed : R)
    (hA : 4≤baseA) (hB : 4≤baseB) (hm : distMid≤allowed)
    (hmid : 2*(distApart+distMid)=baseA+baseB) :
    4-allowed≤distApart := by grind

theorem midpoint_bound (pa pb m h : R)
    (ha : pa≤25) (hb : pb≤25)
    (hid : 2*(m+h)=pa+pb) : h≤25-m := by grind

theorem scale_constant :
    (100:Nat)*1000^2*10000^2 ≤
      (4*10000^2 - 1439^2)*5013^2 := by decide

#print axioms A023393Approx.opposite_projection
#print axioms A023393Approx.loss_is_squared
#print axioms A023393Approx.midpoint_bound
#print axioms A023393Approx.scale_constant
end A023393Approx
