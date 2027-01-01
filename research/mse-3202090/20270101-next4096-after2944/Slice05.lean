import WideData
import WidePhaseSplit
namespace CubicGridPost2944
open CubicWidePhaseSplit
set_option maxRecDepth 42000
set_option maxHeartbeats 55000000
def phases5 : List Nat := [62, 64, 68, 70]
theorem empty5 : finish 2944 12 phases5 factorSeeds periods=[] := by decide +kernel
def sliceCertified5 : Done 2944 12 factorSeeds periods := ⟨phases5,empty5⟩
#print axioms empty5
end CubicGridPost2944
