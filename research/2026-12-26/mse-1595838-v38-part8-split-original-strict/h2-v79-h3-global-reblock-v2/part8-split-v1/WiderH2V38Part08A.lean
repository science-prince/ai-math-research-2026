import WiderH2AdaptiveDevCore

namespace WiderH2V38Part08A
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList22495 : List Row := [⟨22495,13945,true,[3, 7, 37, 47, 73, 113, 149, 607, 1823, 2207, 2221, 5623, 9349, 11987],[5, 89, 661, 4909]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22495 : rowList22495.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22495 : rowList22495.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22495 : rowList22495.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22495 : rowList22495.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22495 : rowList22495.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22495 : Packet :=
  ⟨rowList22495.map Row.n, allCertified rowList22495 bound22495 prime22495 small22495 wheel22495 gap22495⟩

private def rowList22505 : List Row := [⟨22505,14685,true,[2, 89, 199, 557, 2417, 2729, 9439, 9901, 12959],[5, 13]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22505 : rowList22505.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22505 : rowList22505.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22505 : rowList22505.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22505 : rowList22505.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22505 : rowList22505.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22505 : Packet :=
  ⟨rowList22505.map Row.n, allCertified rowList22505 bound22505 prime22505 small22505 wheel22505 gap22505⟩

private def residualPacket : Packet := (unite rowPacket22495 rowPacket22505)

private def word22261 : Nat := 3636171286276341147943862640575800861363128822943423012363425592007708772614
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22261 : WiderH2Route.verifyBlock 22261 32 word22261 = true := by decide +kernel
private theorem marked22261 : WiderH2VerifiedChunk.markerOK 22261 32 word22261 residualPacket.indices = true := by decide +kernel
private theorem interval22261 : Claim 22261 22292 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22261 marked22261
    residualPacket.sound (x-22261) (by omega)
  have hn : 22261+(x-22261)=x := by omega
  simpa only [hn] using h

private def word22293 : Nat := 48473984528554765832499592482065673484494464066367729631841626852755456
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22293 : WiderH2Route.verifyBlock 22293 32 word22293 = true := by decide +kernel
private theorem marked22293 : WiderH2VerifiedChunk.markerOK 22293 32 word22293 residualPacket.indices = true := by decide +kernel
private theorem interval22293 : Claim 22293 22324 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22293 marked22293
    residualPacket.sound (x-22293) (by omega)
  have hn : 22293+(x-22293)=x := by omega
  simpa only [hn] using h

private def word22325 : Nat := 1808258180080773812049306104072630170257158448127409812880996138708828174
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22325 : WiderH2Route.verifyBlock 22325 32 word22325 = true := by decide +kernel
private theorem marked22325 : WiderH2VerifiedChunk.markerOK 22325 32 word22325 residualPacket.indices = true := by decide +kernel
private theorem interval22325 : Claim 22325 22356 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22325 marked22325
    residualPacket.sound (x-22325) (by omega)
  have hn : 22325+(x-22325)=x := by omega
  simpa only [hn] using h

private def word22357 : Nat := 3650306332393212154362469835038455368136517959049554149016205611446336752390
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22357 : WiderH2Route.verifyBlock 22357 32 word22357 = true := by decide +kernel
private theorem marked22357 : WiderH2VerifiedChunk.markerOK 22357 32 word22357 residualPacket.indices = true := by decide +kernel
private theorem interval22357 : Claim 22357 22388 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22357 marked22357
    residualPacket.sound (x-22357) (by omega)
  have hn : 22357+(x-22357)=x := by omega
  simpa only [hn] using h

private def word22389 : Nat := 10649556373198860792755254097761405450785889514871145039903775500770803712
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22389 : WiderH2Route.verifyBlock 22389 32 word22389 = true := by decide +kernel
private theorem marked22389 : WiderH2VerifiedChunk.markerOK 22389 32 word22389 residualPacket.indices = true := by decide +kernel
private theorem interval22389 : Claim 22389 22420 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22389 marked22389
    residualPacket.sound (x-22389) (by omega)
  have hn : 22389+(x-22389)=x := by omega
  simpa only [hn] using h

private def word22421 : Nat := 1766847700354576088819622409708324463275772037367487482520879091040321545
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22421 : WiderH2Route.verifyBlock 22421 32 word22421 = true := by decide +kernel
private theorem marked22421 : WiderH2VerifiedChunk.markerOK 22421 32 word22421 residualPacket.indices = true := by decide +kernel
private theorem interval22421 : Claim 22421 22452 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22421 marked22421
    residualPacket.sound (x-22421) (by omega)
  have hn : 22421+(x-22421)=x := by omega
  simpa only [hn] using h

private def word22453 : Nat := 3637938295101625501332608512942430724398131084894740080815852179566375208710
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22453 : WiderH2Route.verifyBlock 22453 32 word22453 = true := by decide +kernel
private theorem marked22453 : WiderH2VerifiedChunk.markerOK 22453 32 word22453 residualPacket.indices = true := by decide +kernel
private theorem interval22453 : Claim 22453 22484 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22453 marked22453
    residualPacket.sound (x-22453) (by omega)
  have hn : 22453+(x-22453)=x := by omega
  simpa only [hn] using h

private def word22485 : Nat := 48473984518913187181848315764138625833554434986314974883753113096881664
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22485 : WiderH2Route.verifyBlock 22485 32 word22485 = true := by decide +kernel
private theorem marked22485 : WiderH2VerifiedChunk.markerOK 22485 32 word22485 residualPacket.indices = true := by decide +kernel
private theorem interval22485 : Claim 22485 22516 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22485 marked22485
    residualPacket.sound (x-22485) (by omega)
  have hn : 22485+(x-22485)=x := by omega
  simpa only [hn] using h

private def word22517 : Nat := 1808259021756392545223607968698482592344692752439076753648551078092275719
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22517 : WiderH2Route.verifyBlock 22517 32 word22517 = true := by decide +kernel
private theorem marked22517 : WiderH2VerifiedChunk.markerOK 22517 32 word22517 residualPacket.indices = true := by decide +kernel
private theorem interval22517 : Claim 22517 22548 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22517 marked22517
    residualPacket.sound (x-22517) (by omega)
  have hn : 22517+(x-22517)=x := by omega
  simpa only [hn] using h

private def word22549 : Nat := 2726245263592575097255713683926680120753577183144057070224450867389765257228
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22549 : WiderH2Route.verifyBlock 22549 32 word22549 = true := by decide +kernel
private theorem marked22549 : WiderH2VerifiedChunk.markerOK 22549 32 word22549 residualPacket.indices = true := by decide +kernel
private theorem interval22549 : Claim 22549 22580 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22549 marked22549
    residualPacket.sound (x-22549) (by omega)
  have hn : 22549+(x-22549)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 22261 22580 := (glue (glue (glue interval22261 interval22293) (glue interval22325 (glue interval22357 interval22389))) (glue (glue interval22421 interval22453) (glue interval22485 (glue interval22517 interval22549))))

#print axioms covered
end WiderH2V38Part08A
