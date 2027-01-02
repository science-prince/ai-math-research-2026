import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions16 : List Decision := [.period 0 1,.period 2 1,.period 1 1,.factor 857,.period 36 2,.factor 8423,.factor 2621]
theorem good16 : checked 2944 2480 marks2480 keys16 decisions16=true := by decide +kernel
def batch16 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys16 decisions16 good16
#print axioms good16
end CubicPhase2480
