import WideData
import WidePhaseSplit
namespace CubicGridPost2944
open CubicWidePhaseSplit
set_option maxRecDepth 42000
set_option maxHeartbeats 55000000
def phases6 : List Nat := [74, 76, 80, 82]
theorem empty6 : finish 2944 12 phases6 factorSeeds periods=[] := by decide +kernel
def sliceCertified6 : Done 2944 12 factorSeeds periods := ⟨phases6,empty6⟩
#print axioms empty6
end CubicGridPost2944
