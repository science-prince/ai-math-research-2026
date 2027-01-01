import WideData
import WidePhaseSplit
namespace CubicGridPost2944
open CubicWidePhaseSplit
set_option maxRecDepth 42000
set_option maxHeartbeats 55000000
def phases4 : List Nat := [50, 52, 56, 58]
theorem empty4 : finish 2944 12 phases4 factorSeeds periods=[] := by decide +kernel
def verified4 : Done 2944 12 factorSeeds periods := ⟨phases4,empty4⟩
#print axioms empty4
end CubicGridPost2944
