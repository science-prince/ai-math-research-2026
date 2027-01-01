import WideData
import WidePhaseSplit
namespace CubicGridPost2944
open CubicWidePhaseSplit
set_option maxRecDepth 42000
set_option maxHeartbeats 55000000
def phases2 : List Nat := [26, 28, 32, 34]
theorem empty2 : finish 2944 12 phases2 factorSeeds periods=[] := by decide +kernel
def verified2 : Done 2944 12 factorSeeds periods := ⟨phases2,empty2⟩
#print axioms empty2
end CubicGridPost2944
