import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions10 : List Decision := [.period 0 1,.factor 331,.period 2 1,.period 5 1,.period 1 1,.period 8 1,.factor 3343,.period 2 1,.factor 6271,.factor 269,.factor 3167,.period 0 1,.factor 5953,.period 0 1,.factor 239,.period 0 1,.period 1 1,.period 0 1,.factor 179,.period 0 1,.period 0 1,.period 2 1,.period 5 1,.period 24 1,.period 7 1,.factor 229,.period 2 1,.period 0 1,.factor 3541,.factor 2689,.period 1 1,.period 2 1,.period 0 1,.period 20 1,.factor 349,.period 20 1,.period 2 1,.period 5 1,.factor 5881,.factor 971,.factor 193,.period 0 1,.period 0 1,.period 27 1,.period 16 1,.period 0 1,.period 0 1,.period 2 1,.period 9 1,.period 0 1,.period 0 1,.factor 3361,.factor 389,.factor 157,.period 0 1,.factor 3331,.factor 6263,.factor 227,.period 2 1,.factor 3863,.factor 709,.period 0 1,.period 1 1,.period 1 1]
theorem good10 : checked 2944 2480 marks2480 keys10 decisions10=true := by decide +kernel
def batch10 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys10 decisions10 good10
#print axioms good10
end CubicPhase2480
