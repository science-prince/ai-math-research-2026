import N67Review.Core

namespace N67Sign
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked12 : (List.range' 192 16).all verifyRow = true := by decide +kernel
end N67Sign
