import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions0 : List Decision := [.period 1 1,.period 0 1,.period 0 1,.factor 157,.period 2 1,.period 24 1,.period 0 1,.period 0 1,.period 0 1,.period 0 1,.period 0 1,.period 0 1,.period 0 1,.period 2 1,.factor 487,.period 0 1,.period 0 1,.period 0 1,.period 0 1,.period 18 1,.period 0 1,.period 0 1,.factor 971,.factor 1777,.period 2 1,.period 0 1,.period 1 1,.factor 929,.period 0 1,.factor 797,.period 0 1,.factor 2281,.period 0 1,.period 0 1,.factor 1951,.period 12 1,.period 9 1,.factor 163,.period 2 1,.period 0 1,.period 0 1,.period 0 1,.period 0 1,.period 33 1,.period 0 1,.factor 197,.period 17 1,.factor 271,.period 0 1,.period 1 1,.period 1 1,.period 0 1,.factor 1913,.period 1 1,.period 0 1,.factor 197,.period 0 1,.factor 1033,.factor 2473,.factor 1753,.factor 751,.period 1 1,.factor 1709,.period 1 1]
theorem good0 : checked 2944 2480 marks2480 keys0 decisions0=true := by decide +kernel
def batch0 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys0 decisions0 good0
#print axioms good0
end CubicPhase2480
