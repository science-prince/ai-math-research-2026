import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions15 : List Decision := [.period 0 1,.factor 179,.factor 8849,.factor 367,.period 0 1,.factor 2953,.period 2 1,.period 0 1,.factor 2137,.period 0 1,.period 2 1,.factor 1439,.factor 157,.period 7 1,.factor 6791,.factor 9151,.factor 239,.period 2 1,.period 0 1,.period 5 1,.factor 307,.factor 2953,.period 1 1,.factor 4973,.factor 1171,.factor 503,.period 2 1,.factor 5281,.period 1 1,.factor 181,.period 1 1,.factor 4861,.period 20 1,.period 0 1,.period 34 1,.factor 2647,.factor 347,.period 1 1,.factor 241,.period 1 1,.period 0 1,.period 2 1,.factor 10559,.period 14 1,.factor 463,.factor 9643,.factor 431,.factor 163,.period 37 1,.factor 163,.period 2 1,.factor 911,.factor 2347,.factor 5557,.factor 9719,.factor 191,.period 2 1,.period 1 1,.factor 1091,.period 0 1,.factor 3391,.period 2 1,.period 0 1,.period 0 1]
theorem good15 : checked 2944 2480 marks2480 keys15 decisions15=true := by decide +kernel
def batch15 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys15 decisions15 good15
#print axioms good15
end CubicPhase2480
