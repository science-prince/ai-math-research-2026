import WideData
import WidePhaseSplit
namespace CubicGridPost2944
open CubicWidePhaseSplit
set_option maxRecDepth 42000
set_option maxHeartbeats 55000000
def phases0 : List Nat := [2, 4, 8, 10]
theorem empty0 : finish 2944 12 phases0 factorSeeds periods=[] := by decide +kernel
def verified0 : Done 2944 12 factorSeeds periods := ⟨phases0,empty0⟩
#print axioms empty0
end CubicGridPost2944
