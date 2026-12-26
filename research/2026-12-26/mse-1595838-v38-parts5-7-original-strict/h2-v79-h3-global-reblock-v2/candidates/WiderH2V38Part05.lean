import WiderH2AdaptiveDevCore

namespace WiderH2V38Part05
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList21279 : List Row := [⟨21279,16545,true,[3, 5, 7, 11, 13, 29, 37, 41, 47, 71, 113, 191, 223, 281, 449, 607, 761, 911, 1063, 1601, 1823, 2129, 2161, 2207, 2281, 3041, 3457, 4561, 9349, 14503],[2, 2789, 6229]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21279 : rowList21279.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21279 : rowList21279.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21279 : rowList21279.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21279 : rowList21279.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21279 : rowList21279.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21279 : Packet :=
  ⟨rowList21279.map Row.n, allCertified rowList21279 bound21279 prime21279 small21279 wheel21279 gap21279⟩

private def rowList21305 : List Row := [⟨21305,273005,true,[2, 269, 317, 953, 4021, 116849],[5]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21305 : rowList21305.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21305 : rowList21305.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21305 : rowList21305.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21305 : rowList21305.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21305 : rowList21305.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21305 : Packet :=
  ⟨rowList21305.map Row.n, allCertified rowList21305 bound21305 prime21305 small21305 wheel21305 gap21305⟩

private def residualPacket : Packet := (unite rowPacket21279 rowPacket21305)

private def word21237 : Nat := 76027050019168696590337426435440448791538956699920746742447351265296384
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21237 : WiderH2Route.verifyBlock 21237 32 word21237 = true := by decide +kernel
private theorem marked21237 : WiderH2VerifiedChunk.markerOK 21237 32 word21237 residualPacket.indices = true := by decide +kernel
private theorem interval21237 : Claim 21237 21268 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21237 marked21237
    residualPacket.sound (x-21237) (by omega)
  have hn : 21237+(x-21237)=x := by omega
  simpa only [hn] using h

private def word21269 : Nat := 1808258182137692171312354256114944134901093101997277671996652158613913601
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21269 : WiderH2Route.verifyBlock 21269 32 word21269 = true := by decide +kernel
private theorem marked21269 : WiderH2VerifiedChunk.markerOK 21269 32 word21269 residualPacket.indices = true := by decide +kernel
private theorem interval21269 : Claim 21269 21300 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21269 marked21269
    residualPacket.sound (x-21269) (by omega)
  have hn : 21269+(x-21269)=x := by omega
  simpa only [hn] using h

private def word21301 : Nat := 3636171286275518370556792851141485381161810053277087395478601280998728533764
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21301 : WiderH2Route.verifyBlock 21301 32 word21301 = true := by decide +kernel
private theorem marked21301 : WiderH2VerifiedChunk.markerOK 21301 32 word21301 residualPacket.indices = true := by decide +kernel
private theorem interval21301 : Claim 21301 21332 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21301 marked21301
    residualPacket.sound (x-21301) (by omega)
  have hn : 21301+(x-21301)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 21237 21332 := (glue interval21237 (glue interval21269 interval21301))

#print axioms covered
end WiderH2V38Part05
