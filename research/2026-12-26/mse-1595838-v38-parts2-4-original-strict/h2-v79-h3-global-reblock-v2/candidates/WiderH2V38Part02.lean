import WiderH2AdaptiveDevCore

namespace WiderH2V38Part02
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList20444 : List Row := [⟨20444,57661,false,[3, 37, 113, 5381, 9349, 13451, 20443],[2, 5, 61, 173, 6961, 28201, 49069, 54521]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20444 : rowList20444.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20444 : rowList20444.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20444 : rowList20444.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20444 : rowList20444.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20444 : rowList20444.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20444 : Packet :=
  ⟨rowList20444.map Row.n, allCertified rowList20444 bound20444 prime20444 small20444 wheel20444 gap20444⟩

private def rowList20509 : List Row := [⟨20509,29133,true,[5, 11, 13, 29, 71, 911, 5861],[]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20509 : rowList20509.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20509 : rowList20509.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20509 : rowList20509.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20509 : rowList20509.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20509 : rowList20509.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20509 : Packet :=
  ⟨rowList20509.map Row.n, allCertified rowList20509 bound20509 prime20509 small20509 wheel20509 gap20509⟩

private def rowList20585 : List Row := [⟨20585,88125,true,[2, 439],[5, 1381, 8233, 21481, 28657]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20585 : rowList20585.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20585 : rowList20585.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20585 : rowList20585.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20585 : rowList20585.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20585 : rowList20585.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20585 : Packet :=
  ⟨rowList20585.map Row.n, allCertified rowList20585 bound20585 prime20585 small20585 wheel20585 gap20585⟩

private def rowList20804 : List Row := [⟨20804,27365,true,[2, 5, 37, 61, 113, 761, 797],[3, 13, 29, 281]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20804 : rowList20804.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20804 : rowList20804.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20804 : rowList20804.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20804 : rowList20804.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20804 : rowList20804.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20804 : Packet :=
  ⟨rowList20804.map Row.n, allCertified rowList20804 bound20804 prime20804 small20804 wheel20804 gap20804⟩

private def rowList20825 : List Row := [⟨20825,24897,false,[5, 13, 97, 701, 1597, 2381, 3001, 9521, 23801],[2, 17, 19, 79, 179, 233, 521, 859, 1069, 3739, 8011]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20825 : rowList20825.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20825 : rowList20825.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20825 : rowList20825.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20825 : rowList20825.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20825 : rowList20825.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20825 : Packet :=
  ⟨rowList20825.map Row.n, allCertified rowList20825 bound20825 prime20825 small20825 wheel20825 gap20825⟩

private def rowList20885 : List Row := [⟨20885,123145,true,[2, 353, 709, 8969, 62659],[5, 8353, 58477]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20885 : rowList20885.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20885 : rowList20885.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20885 : rowList20885.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20885 : rowList20885.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20885 : rowList20885.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20885 : Packet :=
  ⟨rowList20885.map Row.n, allCertified rowList20885 bound20885 prime20885 small20885 wheel20885 gap20885⟩

private def residualPacket : Packet := (unite (unite rowPacket20444 (unite rowPacket20509 rowPacket20585)) (unite rowPacket20804 (unite rowPacket20825 rowPacket20885)))

private def word20405 : Nat := 12409340567105575232228633355212962836570537626409591836358391358384963630
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20405 : WiderH2Route.verifyBlock 20405 32 word20405 = true := by decide +kernel
private theorem marked20405 : WiderH2VerifiedChunk.markerOK 20405 32 word20405 residualPacket.indices = true := by decide +kernel
private theorem interval20405 : Claim 20405 20436 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20405 marked20405
    residualPacket.sound (x-20405) (by omega)
  have hn : 20405+(x-20405)=x := by omega
  simpa only [hn] using h

private def word20437 : Nat := 2736846345982894109112419722180459853475965460627900278877983904918915254020
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20437 : WiderH2Route.verifyBlock 20437 32 word20437 = true := by decide +kernel
private theorem marked20437 : WiderH2VerifiedChunk.markerOK 20437 32 word20437 residualPacket.indices = true := by decide +kernel
private theorem interval20437 : Claim 20437 20468 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20437 marked20437
    residualPacket.sound (x-20437) (by omega)
  have hn : 20437+(x-20437)=x := by omega
  simpa only [hn] using h

private def word20469 : Nat := 10663359865892442018409838224992048056289534584794776340567992574668767232
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20469 : WiderH2Route.verifyBlock 20469 32 word20469 = true := by decide +kernel
private theorem marked20469 : WiderH2VerifiedChunk.markerOK 20469 32 word20469 residualPacket.indices = true := by decide +kernel
private theorem interval20469 : Claim 20469 20500 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20469 marked20469
    residualPacket.sound (x-20469) (by omega)
  have hn : 20469+(x-20469)=x := by omega
  simpa only [hn] using h

private def word20501 : Nat := 1766847700354852281677603808197981269831856239332974414299428407816814599
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20501 : WiderH2Route.verifyBlock 20501 32 word20501 = true := by decide +kernel
private theorem marked20501 : WiderH2VerifiedChunk.markerOK 20501 32 word20501 residualPacket.indices = true := by decide +kernel
private theorem interval20501 : Claim 20501 20532 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20501 marked20501
    residualPacket.sound (x-20501) (by omega)
  have hn : 20501+(x-20501)=x := by omega
  simpa only [hn] using h

private def word20533 : Nat := 5000177382044933865840210549959084549444955175960282394318517674793328706820
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20533 : WiderH2Route.verifyBlock 20533 32 word20533 = true := by decide +kernel
private theorem marked20533 : WiderH2VerifiedChunk.markerOK 20533 32 word20533 residualPacket.indices = true := by decide +kernel
private theorem interval20533 : Claim 20533 20564 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20533 marked20533
    residualPacket.sound (x-20533) (by omega)
  have hn : 20533+(x-20533)=x := by omega
  simpa only [hn] using h

private def word20565 : Nat := 48473984518913186607162487939255398812658066774538785715380716868534272
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20565 : WiderH2Route.verifyBlock 20565 32 word20565 = true := by decide +kernel
private theorem marked20565 : WiderH2VerifiedChunk.markerOK 20565 32 word20565 residualPacket.indices = true := by decide +kernel
private theorem interval20565 : Claim 20565 20596 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20565 marked20565
    residualPacket.sound (x-20565) (by omega)
  have hn : 20565+(x-20565)=x := by omega
  simpa only [hn] using h

private def word20597 : Nat := 1766848122426482487886380467931902758489915868374857887735212330617077767
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20597 : WiderH2Route.verifyBlock 20597 32 word20597 = true := by decide +kernel
private theorem marked20597 : WiderH2VerifiedChunk.markerOK 20597 32 word20597 residualPacket.indices = true := by decide +kernel
private theorem interval20597 : Claim 20597 20628 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20597 marked20597
    residualPacket.sound (x-20597) (by omega)
  have hn : 20597+(x-20597)=x := by omega
  simpa only [hn] using h

private def word20629 : Nat := 12368172092976754461565252012240351879403563927487317203534011470826441222
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20629 : WiderH2Route.verifyBlock 20629 32 word20629 = true := by decide +kernel
private theorem marked20629 : WiderH2VerifiedChunk.markerOK 20629 32 word20629 residualPacket.indices = true := by decide +kernel
private theorem interval20629 : Claim 20629 20660 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20629 marked20629
    residualPacket.sound (x-20629) (by omega)
  have hn : 20629+(x-20629)=x := by omega
  simpa only [hn] using h

private def word20661 : Nat := 131348860573734277855535093899071014244095536982632473106768828355903488
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20661 : WiderH2Route.verifyBlock 20661 32 word20661 = true := by decide +kernel
private theorem marked20661 : WiderH2VerifiedChunk.markerOK 20661 32 word20661 residualPacket.indices = true := by decide +kernel
private theorem interval20661 : Claim 20661 20692 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20661 marked20661
    residualPacket.sound (x-20661) (by omega)
  have hn : 20661+(x-20661)=x := by omega
  simpa only [hn] using h

private def word20693 : Nat := 1766847065189804408627623286171641299892876364462876634011542605403914247
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20693 : WiderH2Route.verifyBlock 20693 32 word20693 = true := by decide +kernel
private theorem marked20693 : WiderH2VerifiedChunk.markerOK 20693 32 word20693 residualPacket.indices = true := by decide +kernel
private theorem interval20693 : Claim 20693 20724 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20693 marked20693
    residualPacket.sound (x-20693) (by omega)
  have hn : 20693+(x-20693)=x := by omega
  simpa only [hn] using h

private def word20725 : Nat := 3629104059776086505851360042066284502447546857722929379052967742866905368320
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20725 : WiderH2Route.verifyBlock 20725 32 word20725 = true := by decide +kernel
private theorem marked20725 : WiderH2VerifiedChunk.markerOK 20725 32 word20725 residualPacket.indices = true := by decide +kernel
private theorem interval20725 : Claim 20725 20756 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20725 marked20725
    residualPacket.sound (x-20725) (by omega)
  have hn : 20725+(x-20725)=x := by omega
  simpa only [hn] using h

private def word20757 : Nat := 62223557328801542992141491073896492081305672433215953262367935624708096
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20757 : WiderH2Route.verifyBlock 20757 32 word20757 = true := by decide +kernel
private theorem marked20757 : WiderH2VerifiedChunk.markerOK 20757 32 word20757 residualPacket.indices = true := by decide +kernel
private theorem interval20757 : Claim 20757 20788 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20757 marked20757
    residualPacket.sound (x-20757) (by omega)
  have hn : 20757+(x-20757)=x := by omega
  simpa only [hn] using h

private def word20789 : Nat := 1766847699943187395286227193229963520992099030355999408849680068661411841
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20789 : WiderH2Route.verifyBlock 20789 32 word20789 = true := by decide +kernel
private theorem marked20789 : WiderH2VerifiedChunk.markerOK 20789 32 word20789 residualPacket.indices = true := by decide +kernel
private theorem interval20789 : Claim 20789 20820 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20789 marked20789
    residualPacket.sound (x-20789) (by omega)
  have hn : 20789+(x-20789)=x := by omega
  simpa only [hn] using h

private def word20821 : Nat := 5448956374738147145569842309278059941859217949812451251943627614827967678726
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20821 : WiderH2Route.verifyBlock 20821 32 word20821 = true := by decide +kernel
private theorem marked20821 : WiderH2VerifiedChunk.markerOK 20821 32 word20821 residualPacket.indices = true := by decide +kernel
private theorem interval20821 : Claim 20821 20852 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20821 marked20821
    residualPacket.sound (x-20821) (by omega)
  have hn : 20821+(x-20821)=x := by omega
  simpa only [hn] using h

private def word20853 : Nat := 62223557319159963670660962822305938107508327741461912249068973476349440
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20853 : WiderH2Route.verifyBlock 20853 32 word20853 = true := by decide +kernel
private theorem marked20853 : WiderH2VerifiedChunk.markerOK 20853 32 word20853 residualPacket.indices = true := by decide +kernel
private theorem interval20853 : Claim 20853 20884 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20853 marked20853
    residualPacket.sound (x-20853) (by omega)
  have hn : 20853+(x-20853)=x := by omega
  simpa only [hn] using h

private def word20885 : Nat := 1808258179258021533388697236988073581651219819416821789908658500621893887
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20885 : WiderH2Route.verifyBlock 20885 32 word20885 = true := by decide +kernel
private theorem marked20885 : WiderH2VerifiedChunk.markerOK 20885 32 word20885 residualPacket.indices = true := by decide +kernel
private theorem interval20885 : Claim 20885 20916 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20885 marked20885
    residualPacket.sound (x-20885) (by omega)
  have hn : 20885+(x-20885)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 20405 20916 := (glue (glue (glue (glue interval20405 interval20437) (glue interval20469 interval20501)) (glue (glue interval20533 interval20565) (glue interval20597 interval20629))) (glue (glue (glue interval20661 interval20693) (glue interval20725 interval20757)) (glue (glue interval20789 interval20821) (glue interval20853 interval20885))))

#print axioms covered
end WiderH2V38Part02
