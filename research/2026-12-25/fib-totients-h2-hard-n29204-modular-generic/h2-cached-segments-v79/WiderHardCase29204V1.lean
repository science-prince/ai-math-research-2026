import WiderH2AdaptiveDevCore

namespace WiderHardCase29204V1
open WiderResidualData WiderResidualBatch

def r : Row := ⟨29204,1793133,false,[3, 13, 29, 97, 281, 5881, 110557, 162709, 183569, 952111, 1280803],[2, 5, 17, 61, 89, 197, 353, 661, 1181, 1297, 3541, 7433, 7789, 19801, 35401, 75521, 86461, 109441, 160481, 233641, 468577, 474541, 518101, 737501, 900241]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem boundGate : [r].all staticBounds = true := by decide +kernel
#print axioms boundGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem primeGate : [r].all primeLists = true := by decide +kernel
#print axioms primeGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem smallGate : [r].all (fun q => decide (smallCoprime q)) = true := by decide +kernel
#print axioms smallGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem wheelGate : [r].all wheeled = true := by decide +kernel
#print axioms wheelGate

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem gapGate : [r].all (fun q => decide q.cheapGap) = true := by decide +kernel
#print axioms gapGate

theorem certified : (Nat.fib 29204).totient ≠ (Nat.fib 29205).totient :=
  allCertified [r] boundGate primeGate smallGate wheelGate gapGate 29204 (by decide)
#print axioms certified

end WiderHardCase29204V1
