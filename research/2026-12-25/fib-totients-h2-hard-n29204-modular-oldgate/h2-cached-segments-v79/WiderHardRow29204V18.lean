import WiderWheelStream49PlusV16
import WiderWheelStream49MinusV17
import WiderWheelStream149PlusV14
import WiderWheelStream149MinusV15

namespace WiderHardRow29204V18
open WiderModularData29204V7 WiderResidualData

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem actualOriginalPrimeLists : WiderResidualBatch.primeLists r = true := by
  decide +kernel
#print axioms actualOriginalPrimeLists

theorem actualOriginalWheel : WiderResidualBatch.wheeled r = true :=
  WiderWheelEligible29204V13.oldWheelByFour
    WiderWheelStream49PlusV16.original49Plus
    WiderWheelStream49MinusV17.original49Minus
    WiderWheelStream149PlusV14.original149Plus
    WiderWheelStream149MinusV15.original149Minus
#print axioms actualOriginalWheel

theorem actualComparison : (Nat.fib 29204).totient ≠ (Nat.fib 29205).totient :=
  WiderResidualBatch.certifiedRow r (by decide) (by decide) (by decide)
    actualOriginalPrimeLists WiderOldSmallGate29204V10.exactOldSmallGate
    actualOriginalWheel WiderWheelSlices29204V11.actualOldGap
#print axioms actualComparison

end WiderHardRow29204V18
