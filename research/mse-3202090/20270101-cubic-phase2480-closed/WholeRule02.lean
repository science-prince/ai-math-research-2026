import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions2 : List Decision := [.period 0 1,.period 7 1,.period 10 1,.factor 1907,.factor 1381,.period 5 1,.period 6 1,.period 2 1,.factor 383,.period 14 1,.period 1 1,.period 0 1,.factor 1093,.period 0 1,.period 0 1,.period 0 1,.period 0 1,.period 7 3,.factor 223,.period 1 1,.factor 1277,.factor 1297,.factor 421,.period 0 1,.period 0 1,.period 2 1,.period 0 1,.period 0 1,.factor 601,.factor 761,.period 1 1,.period 19 1,.factor 311,.period 1 1,.factor 283,.period 2 1,.factor 463,.period 2 1,.factor 3623,.factor 1013,.period 7 1,.period 0 1,.factor 787,.period 0 1,.period 10 1,.period 4 1,.factor 353,.factor 2389,.factor 701,.period 19 1,.period 2 1,.period 0 1,.period 1 1,.factor 181,.period 8 1,.period 8 2,.period 1 1,.factor 1571,.period 1 1,.period 0 1,.factor 1823,.factor 787,.period 8 2,.factor 3583]
theorem good2 : checked 2944 2480 marks2480 keys2 decisions2=true := by decide +kernel
def batch2 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys2 decisions2 good2
#print axioms good2
end CubicPhase2480
