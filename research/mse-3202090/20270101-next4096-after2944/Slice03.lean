import WideData
import WidePhaseSplit
namespace CubicGridPost2944
open CubicWidePhaseSplit
set_option maxRecDepth 42000
set_option maxHeartbeats 55000000
def phases3 : List Nat := [38, 40, 44, 46]
theorem empty3 : finish 2944 12 phases3 factorSeeds periods=[] := by decide +kernel
def verified3 : Done 2944 12 factorSeeds periods := ⟨phases3,empty3⟩
#print axioms empty3
end CubicGridPost2944
