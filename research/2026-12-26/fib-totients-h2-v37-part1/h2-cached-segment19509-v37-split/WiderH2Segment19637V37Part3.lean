import WiderH2AdaptiveDevCore

namespace WiderH2Segment19637V37Part3
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows4 : List Row := [
  ⟨19664,41177,true,[2, 5, 17, 37, 61, 113, 137, 761, 797, 829, 1381, 6841, 18077, 28657, 29641],[3, 7, 47, 2459]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds4 : rows4.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes4 : rows4.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri4 : rows4.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel4 : rows4.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap4 : rows4.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet4 : Packet :=
  ⟨rows4.map Row.n, allCertified rows4 bounds4 primes4 copri4 wheel4 gap4⟩

private def rows5 : List Row := [
  ⟨19685,74141,true,[2, 919, 1597, 3469, 3571],[5, 557, 2417, 7873, 21701, 27941, 55117]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds5 : rows5.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes5 : rows5.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri5 : rows5.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel5 : rows5.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap5 : rows5.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet5 : Packet :=
  ⟨rows5.map Row.n, allCertified rows5 bounds5 primes5 copri5 wheel5 gap5⟩

private def residualPacket : Packet := (unite packet4 packet5)

private def word19637 : Nat := 1766873926406198120570489540552121778670082662686004562245039262376853511
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19637 : WiderH2Route.verifyBlock 19637 32 word19637 = true := by decide +kernel
private theorem marked19637 : WiderH2VerifiedChunk.markerOK 19637 32 word19637 residualPacket.indices = true := by decide +kernel
private theorem interval19637 : Claim 19637 19668 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19637 marked19637
    residualPacket.sound (n-19637) (by omega)
  have hn : 19637+(n-19637)=n := by omega
  simpa only [hn] using h

private def word19669 : Nat := 12368118173083420160285662678210261549604479204060484112685466766754973232
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19669 : WiderH2Route.verifyBlock 19669 32 word19669 = true := by decide +kernel
private theorem marked19669 : WiderH2VerifiedChunk.markerOK 19669 32 word19669 residualPacket.indices = true := by decide +kernel
private theorem interval19669 : Claim 19669 19700 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19669 marked19669
    residualPacket.sound (n-19669) (by omega)
  have hn : 19669+(n-19669)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 19637 19700 := (glue interval19637 interval19669)

#print axioms covered
end WiderH2Segment19637V37Part3
