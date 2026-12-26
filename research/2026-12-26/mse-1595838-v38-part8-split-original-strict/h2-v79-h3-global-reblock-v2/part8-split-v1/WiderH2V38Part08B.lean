import WiderH2AdaptiveDevCore

namespace WiderH2V38Part08B
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList22723 : List Row := [⟨22723,42993,true,[3, 37, 113, 139, 233, 461, 521, 599, 1747, 4969, 9349, 28657],[557, 2417]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22723 : rowList22723.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22723 : rowList22723.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22723 : rowList22723.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22723 : rowList22723.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22723 : rowList22723.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22723 : Packet :=
  ⟨rowList22723.map Row.n, allCertified rowList22723 bound22723 prime22723 small22723 wheel22723 gap22723⟩

private def rowList22724 : List Row := [⟨22724,20029,false,[3, 37, 113, 139, 233, 461, 521, 599, 1747, 4969, 9349],[2, 5, 17, 61, 3001, 18181]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22724 : rowList22724.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22724 : rowList22724.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22724 : rowList22724.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22724 : rowList22724.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22724 : rowList22724.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22724 : Packet :=
  ⟨rowList22724.map Row.n, allCertified rowList22724 bound22724 prime22724 small22724 wheel22724 gap22724⟩

private def rowList22745 : List Row := [⟨22745,109753,true,[2, 919, 1597, 3469, 3571, 4013, 13381, 108377],[5]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22745 : rowList22745.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22745 : rowList22745.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22745 : rowList22745.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22745 : rowList22745.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22745 : rowList22745.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22745 : Packet :=
  ⟨rowList22745.map Row.n, allCertified rowList22745 bound22745 prime22745 small22745 wheel22745 gap22745⟩

private def rowList22747 : List Row := [⟨22747,35113,true,[3, 43, 89, 199, 307, 563, 1033, 2069, 5641, 15511],[28657]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22747 : rowList22747.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22747 : rowList22747.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22747 : rowList22747.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22747 : rowList22747.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22747 : rowList22747.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22747 : Packet :=
  ⟨rowList22747.map Row.n, allCertified rowList22747 bound22747 prime22747 small22747 wheel22747 gap22747⟩

private def residualPacket : Packet := (unite (unite rowPacket22723 rowPacket22724) (unite rowPacket22745 rowPacket22747))

private def word22581 : Nat := 41868797595102981682449443100671331896278791734974504910589586246270976
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22581 : WiderH2Route.verifyBlock 22581 32 word22581 = true := by decide +kernel
private theorem marked22581 : WiderH2VerifiedChunk.markerOK 22581 32 word22581 residualPacket.indices = true := by decide +kernel
private theorem interval22581 : Claim 22581 22612 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22581 marked22581
    residualPacket.sound (x-22581) (by omega)
  have hn : 22581+(x-22581)=x := by omega
  simpa only [hn] using h

private def word22613 : Nat := 1808257545738804627334043807581031885580604597855184671826969150184095753
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22613 : WiderH2Route.verifyBlock 22613 32 word22613 = true := by decide +kernel
private theorem marked22613 : WiderH2VerifiedChunk.markerOK 22613 32 word22613 residualPacket.indices = true := by decide +kernel
private theorem interval22613 : Claim 22613 22644 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22613 marked22613
    residualPacket.sound (x-22613) (by omega)
  have hn : 22613+(x-22613)=x := by omega
  simpa only [hn] using h

private def word22645 : Nat := 3629104113695995896978878750506872604672292678427557436549926900740860938496
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22645 : WiderH2Route.verifyBlock 22645 32 word22645 = true := by decide +kernel
private theorem marked22645 : WiderH2VerifiedChunk.markerOK 22645 32 word22645 residualPacket.indices = true := by decide +kernel
private theorem interval22645 : Claim 22645 22676 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22645 marked22645
    residualPacket.sound (x-22645) (by omega)
  have hn : 22645+(x-22645)=x := by omega
  simpa only [hn] using h

private def word22677 : Nat := 48312224848551861897947695994163168314977367404606178712030680723816448
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22677 : WiderH2Route.verifyBlock 22677 32 word22677 = true := by decide +kernel
private theorem marked22677 : WiderH2VerifiedChunk.markerOK 22677 32 word22677 residualPacket.indices = true := by decide +kernel
private theorem interval22677 : Claim 22677 22708 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22677 marked22677
    residualPacket.sound (x-22677) (by omega)
  have hn : 22677+(x-22677)=x := by omega
  simpa only [hn] using h

private def word22709 : Nat := 1808257548207061463316975304071478796164828877522040518376010507421941761
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22709 : WiderH2Route.verifyBlock 22709 32 word22709 = true := by decide +kernel
private theorem marked22709 : WiderH2VerifiedChunk.markerOK 22709 32 word22709 residualPacket.indices = true := by decide +kernel
private theorem interval22709 : Claim 22709 22740 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22709 marked22709
    residualPacket.sound (x-22709) (by omega)
  have hn : 22709+(x-22709)=x := by omega
  simpa only [hn] using h

private def word22741 : Nat := 3632637592145964840882121715667273684078062235204359325710240117322374186758
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22741 : WiderH2Route.verifyBlock 22741 32 word22741 = true := by decide +kernel
private theorem marked22741 : WiderH2VerifiedChunk.markerOK 22741 32 word22741 residualPacket.indices = true := by decide +kernel
private theorem interval22741 : Claim 22741 22772 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22741 marked22741
    residualPacket.sound (x-22741) (by omega)
  have hn : 22741+(x-22741)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 22581 22772 := (glue (glue interval22581 (glue interval22613 interval22645)) (glue interval22677 (glue interval22709 interval22741)))

#print axioms covered
end WiderH2V38Part08B
