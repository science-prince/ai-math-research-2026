import WiderH2MemoKnownDataV1
import WiderH2OrdinaryMemoV3

namespace WiderH2MemoKnownOldV3
open WiderH2MemoKnownDataV1
open WiderH2Route WiderResidualData WiderOrdinaryWheelRankCounts WiderWheeledDyadicEuler

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old0 : rows0.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old1 : rows1.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old2 : rows2.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old3 : rows3.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old4 : rows4.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old5 : rows5.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old6 : rows6.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem old7 : rows7.all (fun e => WiderH2Route.check e.n e.code) = true := by decide +kernel
#print axioms old7

end WiderH2MemoKnownOldV3
