import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions4 : List Decision := [.factor 3989,.factor 1171,.factor 2689,.factor 1873,.factor 571,.factor 439,.factor 233,.factor 1801,.factor 1187,.factor 269,.factor 1489,.period 0 1,.factor 1013,.factor 3701,.period 1 1,.period 0 1,.factor 601,.period 24 3,.period 1 1,.factor 197,.period 0 1,.period 19 1,.period 0 1,.factor 6053,.period 0 1,.factor 739,.period 0 1,.period 1 1,.factor 1049,.period 0 1,.period 0 1,.period 0 1,.period 5 1,.period 6 1,.factor 1559,.factor 191,.period 8 1,.period 1 1,.factor 401,.factor 227,.factor 431,.factor 499,.factor 2473,.period 1 1,.factor 431,.factor 6007,.period 0 1,.period 1 1,.factor 4637,.period 0 1,.factor 463,.period 1 1,.factor 2789,.period 0 1,.factor 3121,.period 0 1,.period 2 1,.factor 1093,.period 1 1,.factor 1847,.period 1 1,.period 7 1,.period 2 1,.period 0 1]
theorem good4 : checked 2944 2480 marks2480 keys4 decisions4=true := by decide +kernel
def batch4 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys4 decisions4 good4
#print axioms good4
end CubicPhase2480
