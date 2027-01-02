import WideData
import WidePhaseSplit
namespace CubicGridPost2944
open CubicWidePhaseSplit
set_option maxRecDepth 42000
set_option maxHeartbeats 55000000
def phases1 : List Nat := [14, 16, 20, 22]
theorem empty1 : finish 2944 12 phases1 factorSeeds periods=[] := by decide +kernel
def verified1 : Done 2944 12 factorSeeds periods := ⟨phases1,empty1⟩
#print axioms empty1
end CubicGridPost2944
