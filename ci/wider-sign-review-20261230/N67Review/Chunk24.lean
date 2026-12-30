import N67Review.Core

namespace N67Sign
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked24 : (List.range' 384 16).all verifyRow = true := by decide +kernel
end N67Sign
