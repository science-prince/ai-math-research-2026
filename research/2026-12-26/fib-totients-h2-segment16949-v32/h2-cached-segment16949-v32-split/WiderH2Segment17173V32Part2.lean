import WiderH2AdaptiveDevCore

namespace WiderH2Segment17173V32Part2
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows2 : List Row := [
  ⟨17203,229065,true,[3, 43, 67, 89, 139, 199, 307, 373, 461, 1597, 1871, 2243, 3571, 4049, 4969, 10949, 17203, 28657, 49369, 63443, 77419],[103217]⟩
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
  ⟨17204,243313,true,[2, 5, 61, 73, 149, 557, 2221, 2293, 2417, 5581, 21701, 27529, 68821, 76261, 206461],[3, 43, 67, 89, 139, 199, 307, 373, 461, 1597, 1871, 2243, 3571, 4049, 4969, 10949, 17203, 28657, 49369, 63443, 77419]⟩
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

private def word17173 : Nat := 115790322578973520025931163031083403635018113682548930717963659919507933103364
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17173 : WiderH2Route.verifyBlock 17173 32 word17173 = true := by decide +kernel
private theorem marked17173 : WiderH2VerifiedChunk.markerOK 17173 32 word17173 residualPacket.indices = true := by decide +kernel
private theorem interval17173 : Claim 17173 17204 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17173 marked17173
    residualPacket.sound (n-17173) (by omega)
  have hn : 17173+(n-17173)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 17173 17204 := interval17173

#print axioms covered
end WiderH2Segment17173V32Part2
