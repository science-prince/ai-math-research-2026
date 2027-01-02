import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions7 : List Decision := [.factor 2111,.factor 1061,.period 8 1,.factor 733,.factor 1307,.period 0 1,.factor 2251,.factor 227,.period 1 1,.factor 967,.factor 179,.factor 197,.factor 439,.period 0 1,.period 13 1,.factor 157,.period 3 1,.factor 839,.period 0 1,.period 1 1,.period 1 1,.period 2 1,.period 8 1,.period 6 1,.period 1 1,.factor 1951,.factor 419,.factor 1103,.factor 199,.factor 211,.factor 193,.period 0 1,.period 0 1,.period 0 1,.period 21 1,.factor 929,.period 5 1,.factor 761,.factor 9293,.period 2 1,.period 1 1,.factor 1637,.factor 1433,.period 1 1,.factor 173,.factor 673,.factor 2251,.factor 227,.period 0 1,.factor 3947,.factor 383,.period 0 1,.period 0 1,.factor 7229,.period 0 1,.period 8 1,.period 0 1,.factor 1049,.factor 3019,.factor 1039,.period 1 1,.period 0 1,.factor 4597,.factor 1481]
theorem good7 : checked 2944 2480 marks2480 keys7 decisions7=true := by decide +kernel
def batch7 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys7 decisions7 good7
#print axioms good7
end CubicPhase2480
