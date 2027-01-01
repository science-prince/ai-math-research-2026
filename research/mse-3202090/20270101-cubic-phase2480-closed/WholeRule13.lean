import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions13 : List Decision := [.period 1 1,.period 0 1,.period 1 1,.period 0 1,.factor 1999,.period 0 1,.period 35 1,.factor 277,.period 2 1,.factor 419,.period 20 1,.period 0 1,.factor 659,.factor 11593,.period 2 1,.period 2 1,.period 4 1,.factor 643,.factor 2647,.period 1 1,.factor 557,.factor 8263,.factor 547,.factor 3539,.factor 467,.period 0 1,.period 0 1,.factor 1409,.factor 421,.period 0 1,.period 0 1,.factor 163,.factor 953,.factor 509,.factor 443,.period 0 1,.period 2 1,.period 0 1,.factor 2333,.factor 2161,.period 0 1,.factor 1049,.factor 157,.factor 257,.factor 173,.factor 167,.factor 181,.period 18 2,.period 0 1,.period 0 1,.factor 337,.factor 1549,.period 11 1,.factor 1609,.period 1 1,.factor 1213,.period 1 1,.period 0 1,.period 36 1,.period 0 1,.period 1 1,.period 12 1,.period 1 1,.factor 2161]
theorem good13 : checked 2944 2480 marks2480 keys13 decisions13=true := by decide +kernel
def batch13 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys13 decisions13 good13
#print axioms good13
end CubicPhase2480
