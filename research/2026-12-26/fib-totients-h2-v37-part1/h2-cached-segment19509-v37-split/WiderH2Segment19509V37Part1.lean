import WiderH2AdaptiveDevCore

namespace WiderH2Segment19509V37Part1
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨19550,464561,true,[2, 13, 37, 97, 113, 293, 421, 797, 3457, 3529, 13033, 42293, 46649, 54833, 91237],[5, 11, 101, 139, 151, 461, 1151, 1381, 1597, 3001, 3571, 3911, 5981, 9521, 10949, 28657, 51001, 66701, 324301]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds0 : rows0.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes0 : rows0.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri0 : rows0.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel0 : rows0.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap0 : rows0.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet0 : Packet :=
  ⟨rows0.map Row.n, allCertified rows0 bounds0 primes0 copri0 wheel0 gap0⟩

private def rows1 : List Row := [
  ⟨19565,46285,false,[5, 13, 233, 1117, 14533],[2, 17, 19, 4349]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds1 : rows1.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes1 : rows1.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri1 : rows1.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel1 : rows1.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap1 : rows1.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet1 : Packet :=
  ⟨rows1.map Row.n, allCertified rows1 bounds1 primes1 copri1 wheel1 gap1⟩

private def residualPacket : Packet := (unite packet0 packet1)

private def word19509 : Nat := 7115808323748757786717327421574402463373405197926488515835243895210442752
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19509 : WiderH2Route.verifyBlock 19509 32 word19509 = true := by decide +kernel
private theorem marked19509 : WiderH2VerifiedChunk.markerOK 19509 32 word19509 residualPacket.indices = true := by decide +kernel
private theorem interval19509 : Claim 19509 19540 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19509 marked19509
    residualPacket.sound (n-19509) (by omega)
  have hn : 19509+(n-19509)=n := by omega
  simpa only [hn] using h

private def word19541 : Nat := 1766847700356120255844279743657490462411637144523425295972461898994483207
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19541 : WiderH2Route.verifyBlock 19541 32 word19541 = true := by decide +kernel
private theorem marked19541 : WiderH2VerifiedChunk.markerOK 19541 32 word19541 residualPacket.indices = true := by decide +kernel
private theorem interval19541 : Claim 19541 19572 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19541 marked19541
    residualPacket.sound (n-19541) (by omega)
  have hn : 19541+(n-19541)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 19509 19572 := (glue interval19509 interval19541)

#print axioms covered
end WiderH2Segment19509V37Part1
