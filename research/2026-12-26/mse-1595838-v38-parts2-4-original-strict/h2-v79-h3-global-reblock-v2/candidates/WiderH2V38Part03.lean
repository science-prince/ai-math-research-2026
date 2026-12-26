import WiderH2AdaptiveDevCore

namespace WiderH2V38Part03
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList20929 : List Row := [⟨20929,224073,true,[5, 11, 13, 29, 71, 131, 139, 233, 461, 521, 599, 911, 1151, 1289, 1381, 2081, 3221, 5981, 8693, 8971, 17291, 24571, 28657, 50051, 113621, 141961, 202021],[]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20929 : rowList20929.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20929 : rowList20929.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20929 : rowList20929.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20929 : rowList20929.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20929 : rowList20929.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20929 : Packet :=
  ⟨rowList20929.map Row.n, allCertified rowList20929 bound20929 prime20929 small20929 wheel20929 gap20929⟩

private def residualPacket : Packet := rowPacket20929

private def word20917 : Nat := 3636171636755647833456381197188119825393165632995673565659752253543770621700
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20917 : WiderH2Route.verifyBlock 20917 32 word20917 = true := by decide +kernel
private theorem marked20917 : WiderH2VerifiedChunk.markerOK 20917 32 word20917 residualPacket.indices = true := by decide +kernel
private theorem interval20917 : Claim 20917 20948 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20917 marked20917
    residualPacket.sound (x-20917) (by omega)
  have hn : 20917+(x-20917)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 20917 20948 := interval20917

#print axioms covered
end WiderH2V38Part03
