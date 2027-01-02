import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions12 : List Decision := [.period 2 1,.factor 1889,.factor 2549,.period 1 1,.period 2 1,.factor 193,.factor 3853,.factor 157,.period 7 1,.period 0 1,.factor 193,.period 8 1,.factor 419,.period 0 1,.period 2 1,.period 0 1,.factor 373,.factor 3571,.period 2 1,.period 2 1,.period 0 1,.period 2 1,.factor 479,.factor 883,.factor 347,.period 2 1,.factor 593,.factor 1699,.period 2 1,.factor 317,.period 2 1,.factor 2777,.period 1 1,.factor 9601,.period 0 1,.factor 263,.factor 11003,.period 26 1,.factor 269,.period 2 1,.factor 3967,.period 0 1,.period 2 1,.period 2 1,.period 2 1,.factor 10169,.factor 3533,.period 2 1,.period 1 1,.factor 3347,.period 1 1,.period 0 1,.period 1 1,.period 0 1,.factor 997,.period 2 1,.period 0 1,.period 19 1,.factor 769,.period 1 1,.factor 1861,.period 0 1,.period 0 1,.factor 7069]
theorem good12 : checked 2944 2480 marks2480 keys12 decisions12=true := by decide +kernel
def batch12 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys12 decisions12 good12
#print axioms good12
end CubicPhase2480
