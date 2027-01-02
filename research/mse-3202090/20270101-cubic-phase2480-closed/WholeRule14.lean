import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions14 : List Decision := [.factor 883,.factor 191,.factor 613,.period 2 1,.factor 211,.period 2 1,.period 0 1,.factor 2293,.period 2 1,.factor 1091,.period 0 1,.period 30 1,.factor 353,.factor 9397,.factor 271,.period 0 1,.period 5 1,.factor 6761,.factor 659,.factor 6089,.period 0 1,.factor 233,.period 2 1,.period 2 1,.period 1 1,.period 1 1,.factor 2129,.factor 461,.factor 587,.period 0 1,.period 1 1,.factor 5171,.factor 359,.period 0 1,.period 0 1,.factor 12163,.factor 1049,.factor 271,.period 7 1,.factor 3259,.period 1 1,.factor 491,.factor 1117,.period 0 1,.period 2 1,.period 8 1,.factor 3359,.factor 1933,.factor 227,.factor 433,.factor 181,.factor 10399,.period 0 1,.period 0 1,.period 0 1,.factor 3253,.factor 433,.period 1 1,.factor 719,.period 2 1,.factor 257,.period 0 1,.period 0 1,.factor 3037]
theorem good14 : checked 2944 2480 marks2480 keys14 decisions14=true := by decide +kernel
def batch14 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys14 decisions14 good14
#print axioms good14
end CubicPhase2480
