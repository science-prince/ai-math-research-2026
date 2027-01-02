import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions3 : List Decision := [.period 1 1,.factor 1613,.period 2 1,.period 1 1,.period 1 1,.period 0 1,.factor 5113,.period 2 1,.factor 997,.period 2 1,.factor 2503,.factor 811,.factor 3221,.factor 1747,.factor 4021,.period 2 1,.factor 3623,.factor 967,.factor 167,.factor 499,.factor 2801,.period 0 1,.period 0 1,.factor 2351,.factor 827,.factor 271,.period 1 1,.period 1 1,.factor 167,.period 0 1,.factor 617,.period 0 1,.period 0 1,.factor 5981,.period 0 1,.period 2 1,.factor 2393,.factor 571,.period 11 1,.period 2 1,.period 0 1,.period 0 1,.period 7 1,.factor 479,.period 1 1,.factor 1481,.factor 167,.factor 1259,.period 1 1,.factor 1091,.period 5 1,.factor 283,.factor 293,.period 0 1,.period 0 1,.period 2 1,.period 22 2,.factor 881,.factor 661,.period 1 1,.factor 167,.factor 691,.period 28 1,.factor 353]
theorem good3 : checked 2944 2480 marks2480 keys3 decisions3=true := by decide +kernel
def batch3 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys3 decisions3 good3
#print axioms good3
end CubicPhase2480
