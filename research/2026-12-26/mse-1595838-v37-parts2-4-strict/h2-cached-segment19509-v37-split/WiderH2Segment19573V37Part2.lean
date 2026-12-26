import WiderH2AdaptiveDevCore

namespace WiderH2Segment19573V37Part2
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows2 : List Row := [
  ⟨19599,11177,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 97, 101, 151, 281, 401, 491, 701, 911, 1471, 1601, 2161, 2801, 3001, 3041, 5881, 7841],[2, 277, 9173]⟩,
  ⟨19603,19989,true,[3, 59, 233, 337, 347, 521, 2027, 9049, 19489, 19603],[]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds2 : rows2.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes2 : rows2.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri2 : rows2.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel2 : rows2.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap2 : rows2.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet2 : Packet :=
  ⟨rows2.map Row.n, allCertified rows2 bounds2 primes2 copri2 wheel2 gap2⟩

private def rows3 : List Row := [
  ⟨19604,52865,false,[3, 59, 233, 337, 347, 521, 2027, 9049, 19489, 19603, 39209],[2, 5, 61, 26141]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds3 : rows3.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes3 : rows3.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri3 : rows3.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel3 : rows3.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap3 : rows3.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet3 : Packet :=
  ⟨rows3.map Row.n, allCertified rows3 bounds3 primes3 copri3 wheel3 gap3⟩

private def residualPacket : Packet := (unite packet2 packet3)

private def word19573 : Nat := 115790322579075959112376585143202995782086415316654212977911602072160613434628
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19573 : WiderH2Route.verifyBlock 19573 32 word19573 = true := by decide +kernel
private theorem marked19573 : WiderH2VerifiedChunk.markerOK 19573 32 word19573 residualPacket.indices = true := by decide +kernel
private theorem interval19573 : Claim 19573 19604 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19573 marked19573
    residualPacket.sound (n-19573) (by omega)
  have hn : 19573+(n-19573)=n := by omega
  simpa only [hn] using h

private def word19605 : Nat := 34616571931997709766084796926785683697299069214197388508894019511715328
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19605 : WiderH2Route.verifyBlock 19605 32 word19605 = true := by decide +kernel
private theorem marked19605 : WiderH2VerifiedChunk.markerOK 19605 32 word19605 residualPacket.indices = true := by decide +kernel
private theorem interval19605 : Claim 19605 19636 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19605 marked19605
    residualPacket.sound (n-19605) (by omega)
  have hn : 19605+(n-19605)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 19573 19636 := (glue interval19573 interval19605)

#print axioms covered
end WiderH2Segment19573V37Part2
