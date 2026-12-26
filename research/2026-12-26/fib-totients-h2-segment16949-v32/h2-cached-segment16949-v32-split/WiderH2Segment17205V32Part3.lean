import WiderH2AdaptiveDevCore

namespace WiderH2Segment17205V32Part3
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows4 : List Row := [
  ⟨17285,236121,true,[2, 257, 269, 4021, 5417, 6709, 8513, 116849, 144481, 167099],[5]⟩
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
  ⟨17450,39857,false,[5, 11, 101, 151, 3001, 3491],[2, 13, 17, 421, 3877, 11633]⟩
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

private def word17205 : Nat := 34616571931997708712486804984097458267221977058053370265316939710660608
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17205 : WiderH2Route.verifyBlock 17205 32 word17205 = true := by decide +kernel
private theorem marked17205 : WiderH2VerifiedChunk.markerOK 17205 32 word17205 residualPacket.indices = true := by decide +kernel
private theorem interval17205 : Claim 17205 17236 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17205 marked17205
    residualPacket.sound (n-17205) (by omega)
  have hn : 17205+(n-17205)=n := by omega
  simpa only [hn] using h

private def word17237 : Nat := 1766847910979109209500988807796700652323739272783176592112697095018053639
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17237 : WiderH2Route.verifyBlock 17237 32 word17237 = true := by decide +kernel
private theorem marked17237 : WiderH2VerifiedChunk.markerOK 17237 32 word17237 residualPacket.indices = true := by decide +kernel
private theorem interval17237 : Claim 17237 17268 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17237 marked17237
    residualPacket.sound (n-17237) (by omega)
  have hn : 17237+(n-17237)=n := by omega
  simpa only [hn] using h

private def word17269 : Nat := 12368118173083420160285662678210261549604479204060484112541351578678858246
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17269 : WiderH2Route.verifyBlock 17269 32 word17269 = true := by decide +kernel
private theorem marked17269 : WiderH2VerifiedChunk.markerOK 17269 32 word17269 residualPacket.indices = true := by decide +kernel
private theorem interval17269 : Claim 17269 17300 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17269 marked17269
    residualPacket.sound (n-17269) (by omega)
  have hn : 17269+(n-17269)=n := by omega
  simpa only [hn] using h

private def word17301 : Nat := 55375730865703775297287330510944023633499184702336273988936540708995072
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17301 : WiderH2Route.verifyBlock 17301 32 word17301 = true := by decide +kernel
private theorem marked17301 : WiderH2VerifiedChunk.markerOK 17301 32 word17301 residualPacket.indices = true := by decide +kernel
private theorem interval17301 : Claim 17301 17332 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17301 marked17301
    residualPacket.sound (n-17301) (by omega)
  have hn : 17301+(n-17301)=n := by omega
  simpa only [hn] using h

private def word17333 : Nat := 1766847065189804408627623286171641294555195193884228683870765923919593479
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17333 : WiderH2Route.verifyBlock 17333 32 word17333 = true := by decide +kernel
private theorem marked17333 : WiderH2VerifiedChunk.markerOK 17333 32 word17333 residualPacket.indices = true := by decide +kernel
private theorem interval17333 : Claim 17333 17364 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17333 marked17333
    residualPacket.sound (n-17333) (by omega)
  have hn : 17333+(n-17333)=n := by omega
  simpa only [hn] using h

private def word17365 : Nat := 3625570365646532951068281965033887166308021447365916756695169099105229080320
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17365 : WiderH2Route.verifyBlock 17365 32 word17365 = true := by decide +kernel
private theorem marked17365 : WiderH2VerifiedChunk.markerOK 17365 32 word17365 residualPacket.indices = true := by decide +kernel
private theorem interval17365 : Claim 17365 17396 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17365 marked17365
    residualPacket.sound (n-17365) (by omega)
  have hn : 17365+(n-17365)=n := by omega
  simpa only [hn] using h

private def word17397 : Nat := 48312224848551714778375772868657860777065398551511530021351294339448832
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17397 : WiderH2Route.verifyBlock 17397 32 word17397 = true := by decide +kernel
private theorem marked17397 : WiderH2VerifiedChunk.markerOK 17397 32 word17397 residualPacket.indices = true := by decide +kernel
private theorem interval17397 : Claim 17397 17428 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17397 marked17397
    residualPacket.sound (n-17397) (by omega)
  have hn : 17397+(n-17397)=n := by omega
  simpa only [hn] using h

private def word17429 : Nat := 1766847699943187395376395998246730579103893700247801556968927626510663681
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17429 : WiderH2Route.verifyBlock 17429 32 word17429 = true := by decide +kernel
private theorem marked17429 : WiderH2VerifiedChunk.markerOK 17429 32 word17429 residualPacket.indices = true := by decide +kernel
private theorem interval17429 : Claim 17429 17460 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17429 marked17429
    residualPacket.sound (n-17429) (by omega)
  have hn : 17429+(n-17429)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 17205 17460 := (glue (glue (glue interval17205 interval17237) (glue interval17269 interval17301)) (glue (glue interval17333 interval17365) (glue interval17397 interval17429)))

#print axioms covered
end WiderH2Segment17205V32Part3
