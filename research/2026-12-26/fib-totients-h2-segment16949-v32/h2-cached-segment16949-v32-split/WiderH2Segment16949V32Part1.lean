import WiderH2AdaptiveDevCore

namespace WiderH2Segment16949V32Part1
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨17144,40145,true,[2, 5, 17, 53, 61, 109, 6857, 7621, 27941],[3, 7]⟩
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
  ⟨17149,61617,true,[5, 11, 13, 29, 71, 97, 101, 151, 491, 701, 911, 1471, 3001, 13721, 34301, 46649, 54601],[89, 34297]⟩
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

private def word16949 : Nat := 1766847488495851779509002986798208306678698019095710336559720045304545281
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16949 : WiderH2Route.verifyBlock 16949 32 word16949 = true := by decide +kernel
private theorem marked16949 : WiderH2VerifiedChunk.markerOK 16949 32 word16949 residualPacket.indices = true := by decide +kernel
private theorem interval16949 : Claim 16949 16980 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16949 marked16949
    residualPacket.sound (n-16949) (by omega)
  have hn : 16949+(n-16949)=n := by omega
  simpa only [hn] using h

private def word16981 : Nat := 2731545589108985593810146027338653923431535354911189976084657850242375354116
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16981 : WiderH2Route.verifyBlock 16981 32 word16981 = true := by decide +kernel
private theorem marked16981 : WiderH2VerifiedChunk.markerOK 16981 32 word16981 residualPacket.indices = true := by decide +kernel
private theorem interval16981 : Claim 16981 17012 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16981 marked16981
    residualPacket.sound (n-16981) (by omega)
  have hn : 16981+(n-16981)=n := by omega
  simpa only [hn] using h

private def word17013 : Nat := 48420064625578885135648758806021130097725763034711985834364740319643136
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17013 : WiderH2Route.verifyBlock 17013 32 word17013 = true := by decide +kernel
private theorem marked17013 : WiderH2VerifiedChunk.markerOK 17013 32 word17013 residualPacket.indices = true := by decide +kernel
private theorem interval17013 : Claim 17013 17044 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17013 marked17013
    residualPacket.sound (n-17013) (by omega)
  have hn : 17013+(n-17013)=n := by omega
  simpa only [hn] using h

private def word17045 : Nat := 8875646437548806573063534931403752644176513829070312765428563510234251279
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17045 : WiderH2Route.verifyBlock 17045 32 word17045 = true := by decide +kernel
private theorem marked17045 : WiderH2VerifiedChunk.markerOK 17045 32 word17045 residualPacket.indices = true := by decide +kernel
private theorem interval17045 : Claim 17045 17076 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17045 marked17045
    residualPacket.sound (n-17045) (by omega)
  have hn : 17045+(n-17045)=n := by omega
  simpa only [hn] using h

private def word17077 : Nat := 2733312732733177341905172511180019276822638631764908725564541012014520862468
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17077 : WiderH2Route.verifyBlock 17077 32 word17077 = true := by decide +kernel
private theorem marked17077 : WiderH2VerifiedChunk.markerOK 17077 32 word17077 residualPacket.indices = true := by decide +kernel
private theorem interval17077 : Claim 17077 17108 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17077 marked17077
    residualPacket.sound (n-17077) (by omega)
  have hn : 17077+(n-17077)=n := by omega
  simpa only [hn] using h

private def word17109 : Nat := 7129611816442338910460958081045031387588195660971291546785584008667398144
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17109 : WiderH2Route.verifyBlock 17109 32 word17109 = true := by decide +kernel
private theorem marked17109 : WiderH2VerifiedChunk.markerOK 17109 32 word17109 residualPacket.indices = true := by decide +kernel
private theorem interval17109 : Claim 17109 17140 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17109 marked17109
    residualPacket.sound (n-17109) (by omega)
  have hn : 17109+(n-17109)=n := by omega
  simpa only [hn] using h

private def word17141 : Nat := 1766847489730024137211678157757350675136691442270281635410385689815941127
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17141 : WiderH2Route.verifyBlock 17141 32 word17141 = true := by decide +kernel
private theorem marked17141 : WiderH2VerifiedChunk.markerOK 17141 32 word17141 residualPacket.indices = true := by decide +kernel
private theorem interval17141 : Claim 17141 17172 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17141 marked17141
    residualPacket.sound (n-17141) (by omega)
  have hn : 17141+(n-17141)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 16949 17172 := (glue (glue interval16949 (glue interval16981 interval17013)) (glue (glue interval17045 interval17077) (glue interval17109 interval17141)))

#print axioms covered
end WiderH2Segment16949V32Part1
