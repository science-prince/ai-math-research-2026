import WiderH2AdaptiveDevCore

namespace WiderH2V38Part11
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList23029 : List Row := [⟨23029,62821,true,[5, 11, 13, 29, 71, 97, 491, 659, 911, 941, 1471, 1973, 6581, 8461, 26321, 46061],[]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound23029 : rowList23029.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime23029 : rowList23029.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small23029 : rowList23029.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel23029 : rowList23029.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap23029 : rowList23029.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket23029 : Packet :=
  ⟨rowList23029.map Row.n, allCertified rowList23029 bound23029 prime23029 small23029 wheel23029 gap23029⟩

private def rowList23045 : List Row := [⟨23045,201721,true,[2, 137, 139, 461, 691, 829, 15031, 18077, 28657, 153641, 184369],[5, 89, 661, 27653]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound23045 : rowList23045.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime23045 : rowList23045.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small23045 : rowList23045.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel23045 : rowList23045.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap23045 : rowList23045.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket23045 : Packet :=
  ⟨rowList23045.map Row.n, allCertified rowList23045 bound23045 prime23045 small23045 wheel23045 gap23045⟩

private def residualPacket : Packet := (unite rowPacket23029 rowPacket23045)

private def word23029 : Nat := 12368118173086646590577651432167474635785879101591132136511760296875133183
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked23029 : WiderH2Route.verifyBlock 23029 32 word23029 = true := by decide +kernel
private theorem marked23029 : WiderH2VerifiedChunk.markerOK 23029 32 word23029 residualPacket.indices = true := by decide +kernel
private theorem interval23029 : Claim 23029 23060 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked23029 marked23029
    residualPacket.sound (x-23029) (by omega)
  have hn : 23029+(x-23029)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 23029 23060 := interval23029

#print axioms covered
end WiderH2V38Part11
