import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions1 : List Decision := [.factor 643,.factor 757,.factor 709,.factor 647,.period 5 1,.factor 487,.factor 1483,.factor 2621,.factor 2423,.period 2 1,.factor 613,.period 0 1,.period 8 2,.period 0 1,.factor 491,.period 0 1,.period 1 1,.period 1 1,.period 0 1,.factor 191,.factor 739,.period 2 1,.factor 193,.period 0 1,.factor 617,.period 2 1,.period 5 1,.factor 1637,.period 0 1,.period 30 1,.factor 521,.period 0 1,.factor 499,.period 1 1,.factor 311,.period 2 1,.factor 3299,.factor 569,.period 31 1,.factor 211,.factor 757,.factor 3613,.period 1 1,.period 15 2,.factor 3331,.period 1 1,.period 8 1,.factor 283,.period 1 1,.period 0 1,.period 7 1,.period 0 1,.period 0 1,.factor 3301,.factor 227,.factor 349,.period 2 1,.period 5 1,.factor 613,.period 0 1,.factor 211,.factor 173,.factor 1811,.period 0 1]
theorem good1 : checked 2944 2480 marks2480 keys1 decisions1=true := by decide +kernel
def batch1 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys1 decisions1 good1
#print axioms good1
end CubicPhase2480
