import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions11 : List Decision := [.factor 7547,.factor 4721,.factor 1093,.factor 3499,.period 0 1,.period 0 1,.factor 3559,.period 1 1,.period 1 1,.factor 5861,.factor 10313,.period 1 1,.period 0 1,.period 1 1,.period 1 1,.period 0 1,.factor 8893,.factor 683,.period 1 1,.factor 257,.factor 241,.factor 863,.factor 9871,.period 8 2,.factor 379,.period 22 1,.factor 937,.factor 479,.factor 907,.factor 2389,.period 2 1,.period 0 1,.period 0 1,.factor 3089,.period 2 1,.factor 5227,.factor 1483,.factor 3823,.period 0 1,.factor 257,.period 8 1,.factor 283,.factor 4253,.factor 2659,.period 1 1,.factor 4973,.factor 2887,.factor 191,.period 2 1,.factor 839,.period 2 1,.factor 9277,.factor 1231,.factor 6151,.factor 509,.period 2 1,.factor 829,.factor 2131,.period 1 1,.factor 1609,.factor 229,.period 1 1,.period 0 1,.factor 10433]
theorem good11 : checked 2944 2480 marks2480 keys11 decisions11=true := by decide +kernel
def batch11 : CheckedBatch 2944 2480 := pack 2944 2480 marks2480 keys11 decisions11 good11
#print axioms good11
end CubicPhase2480
