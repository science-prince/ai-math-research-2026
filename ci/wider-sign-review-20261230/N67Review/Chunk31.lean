import N67Review.Core

namespace N67Sign
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked31 : (List.range' 496 16).all verifyRow = true := by decide +kernel
end N67Sign
