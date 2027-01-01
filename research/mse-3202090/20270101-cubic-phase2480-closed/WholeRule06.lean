import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions6 : List Decision := [.factor 2963,.period 0 1,.factor 181,.factor 239,.factor 229,.period 2 1,.period 0 1,.factor 1223,.period 0 1,.period 2 1,.period 0 1,.period 1 1,.factor 643,.period 13 1,.period 0 1,.period 0 1,.factor 1613,.period 16 1,.factor 2683,.factor 157,.factor 1103,.period 0 1,.period 20 1,.factor 431,.period 1 1,.factor 6907,.period 1 1,.factor 173,.factor 223,.factor 571,.period 1 1,.period 0 1,.factor 2591,.period 1 1,.factor 6073,.period 1 1,.factor 3323,.period 0 1,.factor 397,.period 0 1,.factor 331,.period 0 1,.period 1 1,.factor 601,.period 16 1,.period 19 3,.period 2 1,.factor 2671,.period 9 1,.factor 719,.period 1 1,.factor 1429,.period 2 1,.period 2 1,.factor 947,.period 0 1,.period 23 2,.factor 2381,.factor 1483,.factor 6151,.period 0 1,.period 1 1,.factor 337,.factor 3463]
theorem good6 : checked 2944 2480 marks2480 keys6 decisions6=true := by decide +kernel
def batch6 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys6 decisions6 good6
#print axioms good6
end CubicPhase2480
