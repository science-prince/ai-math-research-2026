import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions8 : List Decision := [.period 0 1,.factor 5387,.factor 1709,.period 0 1,.period 0 1,.factor 2411,.period 1 1,.period 0 1,.factor 409,.factor 907,.factor 307,.factor 7901,.factor 241,.period 1 1,.factor 701,.period 1 1,.factor 1741,.period 2 1,.factor 4861,.period 0 1,.period 0 1,.period 2 1,.period 2 1,.period 0 1,.period 0 1,.factor 1951,.period 1 1,.period 0 1,.factor 239,.period 5 1,.period 31 1,.period 0 1,.period 32 1,.factor 293,.factor 331,.period 0 1,.factor 227,.factor 619,.factor 3739,.factor 6779,.factor 233,.factor 277,.factor 1093,.factor 1229,.factor 257,.period 1 1,.factor 443,.period 2 1,.period 0 1,.factor 191,.factor 4621,.period 2 1,.factor 499,.period 29 1,.period 0 1,.period 1 1,.factor 929,.factor 1201,.factor 2969,.period 0 1,.period 0 1,.period 0 1,.factor 283,.factor 2647]
theorem good8 : checked 2944 2480 marks2480 keys8 decisions8=true := by decide +kernel
def batch8 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys8 decisions8 good8
#print axioms good8
end CubicPhase2480
