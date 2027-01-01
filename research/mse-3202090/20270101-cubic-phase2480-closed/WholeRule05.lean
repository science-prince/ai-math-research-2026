import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions5 : List Decision := [.factor 5351,.factor 1459,.factor 2741,.factor 3607,.period 0 1,.factor 769,.period 1 1,.period 1 1,.factor 1427,.factor 181,.period 1 1,.period 0 1,.factor 1777,.factor 1627,.factor 1013,.factor 1931,.factor 1277,.factor 653,.factor 1097,.period 0 1,.factor 229,.period 7 1,.period 2 1,.factor 6197,.factor 1429,.factor 1283,.period 6 1,.factor 167,.factor 1009,.period 14 1,.factor 2693,.factor 1279,.factor 2377,.factor 167,.factor 313,.period 25 1,.period 1 1,.factor 6359,.period 0 1,.period 1 1,.factor 773,.period 0 1,.period 16 1,.factor 4999,.period 1 1,.factor 991,.factor 769,.period 0 1,.factor 7177,.factor 4673,.period 0 1,.factor 199,.period 0 1,.period 2 1,.factor 241,.period 2 1,.period 0 1,.factor 1709,.factor 2111,.factor 2719,.factor 1217,.period 0 1,.factor 1019,.factor 5801]
theorem good5 : checked 2944 2480 marks2480 keys5 decisions5=true := by decide +kernel
def batch5 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys5 decisions5 good5
#print axioms good5
end CubicPhase2480
