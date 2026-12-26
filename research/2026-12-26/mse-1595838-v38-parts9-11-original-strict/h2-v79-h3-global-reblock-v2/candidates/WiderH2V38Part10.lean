import WiderH2AdaptiveDevCore

namespace WiderH2V38Part10
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList22959 : List Row := [⟨22959,6429,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 163, 281, 821, 911, 1231, 1601, 2161, 2789, 3041, 5741],[2, 17]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22959 : rowList22959.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22959 : rowList22959.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22959 : rowList22959.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22959 : rowList22959.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22959 : rowList22959.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22959 : Packet :=
  ⟨rowList22959.map Row.n, allCertified rowList22959 bound22959 prime22959 small22959 wheel22959 gap22959⟩

private def rowList23023 : List Row := [⟨23023,222345,false,[13, 89, 233, 6577, 8009, 8581, 8693, 24793, 28657, 171029],[3, 7, 47, 2879, 46049]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound23023 : rowList23023.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime23023 : rowList23023.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small23023 : rowList23023.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel23023 : rowList23023.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap23023 : rowList23023.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket23023 : Packet :=
  ⟨rowList23023.map Row.n, allCertified rowList23023 bound23023 prime23023 small23023 wheel23023 gap23023⟩

private def residualPacket : Packet := (unite rowPacket22959 rowPacket23023)

private def word22869 : Nat := 10663305946002321495139052256096072367408249276297827974053809234863259648
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22869 : WiderH2Route.verifyBlock 22869 32 word22869 = true := by decide +kernel
private theorem marked22869 : WiderH2VerifiedChunk.markerOK 22869 32 word22869 residualPacket.indices = true := by decide +kernel
private theorem interval22869 : Claim 22869 22900 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22869 marked22869
    residualPacket.sound (x-22869) (by omega)
  have hn : 22869+(x-22869)=x := by omega
  simpa only [hn] using h

private def word22901 : Nat := 1766847701177334644579715950951109947087462926116201715601037096674459655
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22901 : WiderH2Route.verifyBlock 22901 32 word22901 = true := by decide +kernel
private theorem marked22901 : WiderH2VerifiedChunk.markerOK 22901 32 word22901 residualPacket.indices = true := by decide +kernel
private theorem interval22901 : Claim 22901 22932 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22901 marked22901
    residualPacket.sound (x-22901) (by omega)
  have hn : 22901+(x-22901)=x := by omega
  simpa only [hn] using h

private def word22933 : Nat := 5897735744974679098263625031622533470951054975175395715443242957442807498500
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22933 : WiderH2Route.verifyBlock 22933 32 word22933 = true := by decide +kernel
private theorem marked22933 : WiderH2VerifiedChunk.markerOK 22933 32 word22933 residualPacket.indices = true := by decide +kernel
private theorem interval22933 : Claim 22933 22964 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22933 marked22933
    residualPacket.sound (x-22933) (by omega)
  have hn : 22933+(x-22933)=x := by omega
  simpa only [hn] using h

private def word22965 : Nat := 34670491825332010470983918672115123334558059122552842596537146191971840
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22965 : WiderH2Route.verifyBlock 22965 32 word22965 = true := by decide +kernel
private theorem marked22965 : WiderH2VerifiedChunk.markerOK 22965 32 word22965 residualPacket.indices = true := by decide +kernel
private theorem interval22965 : Claim 22965 22996 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22965 marked22965
    residualPacket.sound (x-22965) (by omega)
  have hn : 22965+(x-22965)=x := by omega
  simpa only [hn] using h

private def word22997 : Nat := 1808258490258420530282494410035200513708774756850915100020703549291167753
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22997 : WiderH2Route.verifyBlock 22997 32 word22997 = true := by decide +kernel
private theorem marked22997 : WiderH2VerifiedChunk.markerOK 22997 32 word22997 residualPacket.indices = true := by decide +kernel
private theorem interval22997 : Claim 22997 23028 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22997 marked22997
    residualPacket.sound (x-22997) (by omega)
  have hn : 22997+(x-22997)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 22869 23028 := (glue (glue interval22869 interval22901) (glue interval22933 (glue interval22965 interval22997)))

#print axioms covered
end WiderH2V38Part10
