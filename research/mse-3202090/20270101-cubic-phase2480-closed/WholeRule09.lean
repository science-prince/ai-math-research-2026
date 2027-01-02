import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions9 : List Decision := [.period 0 1,.period 1 1,.factor 2141,.period 0 1,.period 1 1,.factor 347,.period 2 1,.factor 179,.period 0 1,.period 0 1,.period 0 1,.period 1 1,.factor 443,.factor 6607,.factor 157,.factor 293,.factor 229,.factor 1321,.period 1 1,.period 1 1,.factor 293,.factor 293,.factor 311,.factor 9091,.period 12 1,.period 0 1,.period 0 1,.period 7 1,.period 19 1,.factor 421,.factor 233,.factor 181,.period 14 3,.factor 2341,.period 1 1,.factor 691,.period 1 1,.factor 157,.factor 257,.period 0 1,.factor 991,.factor 263,.factor 1787,.factor 461,.factor 487,.factor 359,.factor 223,.period 0 1,.factor 1409,.period 0 1,.period 0 1,.factor 241,.period 1 1,.factor 239,.factor 10321,.period 0 1,.factor 181,.factor 2423,.period 7 1,.factor 191,.period 18 1,.factor 941,.factor 173,.period 1 1]
theorem good9 : checked 2944 2480 marks2480 keys9 decisions9=true := by decide +kernel
def batch9 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys9 decisions9 good9
#print axioms good9
end CubicPhase2480
