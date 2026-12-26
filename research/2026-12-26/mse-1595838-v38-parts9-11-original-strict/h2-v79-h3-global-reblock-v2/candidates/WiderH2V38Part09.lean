import WiderH2AdaptiveDevCore

namespace WiderH2V38Part09
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList22784 : List Row := [⟨22784,22561,true,[2, 5, 13, 61, 97, 293, 421, 433, 557, 2417, 3037, 3529, 5209, 5581, 21701],[3, 7, 47, 127, 179, 1069, 1087, 1423, 2207, 4481, 8543]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22784 : rowList22784.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22784 : rowList22784.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22784 : rowList22784.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22784 : rowList22784.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22784 : rowList22784.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22784 : Packet :=
  ⟨rowList22784.map Row.n, allCertified rowList22784 bound22784 prime22784 small22784 wheel22784 gap22784⟩

private def rowList22865 : List Row := [⟨22865,72541,false,[5, 1597, 5381, 9521],[2, 73, 149, 617, 619, 1031, 2221, 4441, 68597]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22865 : rowList22865.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22865 : rowList22865.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22865 : rowList22865.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22865 : rowList22865.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22865 : rowList22865.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22865 : Packet :=
  ⟨rowList22865.map Row.n, allCertified rowList22865 bound22865 prime22865 small22865 wheel22865 gap22865⟩

private def rowList22868 : List Row := [⟨22868,274981,true,[2, 13, 17, 53, 89, 109, 197, 421, 593, 1693, 4157, 19801, 38933, 45737, 87121],[3]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22868 : rowList22868.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22868 : rowList22868.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22868 : rowList22868.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22868 : rowList22868.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22868 : rowList22868.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22868 : Packet :=
  ⟨rowList22868.map Row.n, allCertified rowList22868 bound22868 prime22868 small22868 wheel22868 gap22868⟩

private def residualPacket : Packet := (unite rowPacket22784 (unite rowPacket22865 rowPacket22868))

private def word22773 : Nat := 62277477222135942255661546347631920002198062637686290709197079560914432
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22773 : WiderH2Route.verifyBlock 22773 32 word22773 = true := by decide +kernel
private theorem marked22773 : WiderH2VerifiedChunk.markerOK 22773 32 word22773 residualPacket.indices = true := by decide +kernel
private theorem interval22773 : Claim 22773 22804 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22773 marked22773
    residualPacket.sound (x-22773) (by omega)
  have hn : 22773+(x-22773)=x := by omega
  simpa only [hn] using h

private def word22805 : Nat := 12409340567928327510888488087452656673943386735346080657322518601878142983
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22805 : WiderH2Route.verifyBlock 22805 32 word22805 = true := by decide +kernel
private theorem marked22805 : WiderH2VerifiedChunk.markerOK 22805 32 word22805 residualPacket.indices = true := by decide +kernel
private theorem interval22805 : Claim 22805 22836 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22805 marked22805
    residualPacket.sound (x-22805) (by omega)
  have hn : 22805+(x-22805)=x := by omega
  simpa only [hn] using h

private def word22837 : Nat := 115357451734168782648197334992682576579809565162008848431376841956098201487622
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22837 : WiderH2Route.verifyBlock 22837 32 word22837 = true := by decide +kernel
private theorem marked22837 : WiderH2VerifiedChunk.markerOK 22837 32 word22837 residualPacket.indices = true := by decide +kernel
private theorem interval22837 : Claim 22837 22868 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22837 marked22837
    residualPacket.sound (x-22837) (by omega)
  have hn : 22837+(x-22837)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 22773 22868 := (glue interval22773 (glue interval22805 interval22837))

#print axioms covered
end WiderH2V38Part09
