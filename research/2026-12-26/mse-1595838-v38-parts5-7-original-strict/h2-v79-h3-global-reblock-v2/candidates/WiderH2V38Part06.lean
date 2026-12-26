import WiderH2AdaptiveDevCore

namespace WiderH2V38Part06
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList21349 : List Row := [⟨21349,29185,true,[5, 11, 13, 29, 71, 101, 151, 701, 853, 911, 1709, 2441, 3001, 4271, 4513, 6101, 9151],[73, 149, 1153, 2221, 2309]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21349 : rowList21349.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21349 : rowList21349.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21349 : rowList21349.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21349 : rowList21349.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21349 : rowList21349.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21349 : Packet :=
  ⟨rowList21349.map Row.n, allCertified rowList21349 bound21349 prime21349 small21349 wheel21349 gap21349⟩

private def rowList21410 : List Row := [⟨21410,74501,true,[2, 17, 53, 109, 233, 1097, 4513, 28549, 29717, 30133],[5, 11, 42821, 64231]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21410 : rowList21410.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21410 : rowList21410.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21410 : rowList21410.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21410 : rowList21410.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21410 : rowList21410.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21410 : Packet :=
  ⟨rowList21410.map Row.n, allCertified rowList21410 bound21410 prime21410 small21410 wheel21410 gap21410⟩

private def rowList21464 : List Row := [⟨21464,66205,true,[2, 5, 17, 53, 61, 109, 317, 953, 2269, 3181, 4373, 12721, 15901, 19441, 28621],[3, 7, 16097, 42929]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21464 : rowList21464.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21464 : rowList21464.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21464 : rowList21464.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21464 : rowList21464.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21464 : rowList21464.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21464 : Packet :=
  ⟨rowList21464.map Row.n, allCertified rowList21464 bound21464 prime21464 small21464 wheel21464 gap21464⟩

private def rowList21605 : List Row := [⟨21605,91109,false,[5],[2, 79, 233, 521, 859, 1109, 23269, 64817]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21605 : rowList21605.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21605 : rowList21605.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21605 : rowList21605.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21605 : rowList21605.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21605 : rowList21605.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21605 : Packet :=
  ⟨rowList21605.map Row.n, allCertified rowList21605 bound21605 prime21605 small21605 wheel21605 gap21605⟩

private def rowList21691 : List Row := [⟨21691,168513,false,[397],[3, 43, 59, 67, 89, 199, 307, 347, 373, 1597, 1871, 1913, 2243, 3571, 17747, 19489, 49369, 63443, 108461, 162691]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21691 : rowList21691.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21691 : rowList21691.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21691 : rowList21691.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21691 : rowList21691.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21691 : rowList21691.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21691 : Packet :=
  ⟨rowList21691.map Row.n, allCertified rowList21691 bound21691 prime21691 small21691 wheel21691 gap21691⟩

private def residualPacket : Packet := (unite (unite rowPacket21349 rowPacket21410) (unite rowPacket21464 (unite rowPacket21605 rowPacket21691)))

private def word21333 : Nat := 7129665736335673358668569087694601009691165366885504380847442190686815744
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21333 : WiderH2Route.verifyBlock 21333 32 word21333 = true := by decide +kernel
private theorem marked21333 : WiderH2VerifiedChunk.markerOK 21333 32 word21333 residualPacket.indices = true := by decide +kernel
private theorem interval21333 : Claim 21333 21364 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21333 marked21333
    residualPacket.sound (x-21333) (by omega)
  have hn : 21333+(x-21333)=x := by omega
  simpa only [hn] using h

private def word21365 : Nat := 12409340566282822953568024488129277365496620023308736905508789813139669001
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21365 : WiderH2Route.verifyBlock 21365 32 word21365 = true := by decide +kernel
private theorem marked21365 : WiderH2VerifiedChunk.markerOK 21365 32 word21365 residualPacket.indices = true := by decide +kernel
private theorem interval21365 : Claim 21365 21396 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21365 marked21365
    residualPacket.sound (x-21365) (by omega)
  have hn : 21365+(x-21365)=x := by omega
  simpa only [hn] using h

private def word21397 : Nat := 3632637996545161634265631614303901778343637229816044677367903920998398166788
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21397 : WiderH2Route.verifyBlock 21397 32 word21397 = true := by decide +kernel
private theorem marked21397 : WiderH2VerifiedChunk.markerOK 21397 32 word21397 residualPacket.indices = true := by decide +kernel
private theorem interval21397 : Claim 21397 21428 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21397 marked21397
    residualPacket.sound (x-21397) (by omega)
  have hn : 21397+(x-21397)=x := by omega
  simpa only [hn] using h

private def word21429 : Nat := 10649502453308740367372620801763280848079045431393890951069551949615529984
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21429 : WiderH2Route.verifyBlock 21429 32 word21429 = true := by decide +kernel
private theorem marked21429 : WiderH2VerifiedChunk.markerOK 21429 32 word21429 residualPacket.indices = true := by decide +kernel
private theorem interval21429 : Claim 21429 21460 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21429 marked21429
    residualPacket.sound (x-21429) (by omega)
  have hn : 21429+(x-21429)=x := by omega
  simpa only [hn] using h

private def word21461 : Nat := 1766847700354620028529525249958556817051367156476623382501239382082256903
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21461 : WiderH2Route.verifyBlock 21461 32 word21461 = true := by decide +kernel
private theorem marked21461 : WiderH2VerifiedChunk.markerOK 21461 32 word21461 residualPacket.indices = true := by decide +kernel
private theorem interval21461 : Claim 21461 21492 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21461 marked21461
    residualPacket.sound (x-21461) (by omega)
  have hn : 21461+(x-21461)=x := by omega
  simpa only [hn] using h

private def word21493 : Nat := 4088484296619290765651892243384270492740432261994840191194987937709128943366
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21493 : WiderH2Route.verifyBlock 21493 32 word21493 = true := by decide +kernel
private theorem marked21493 : WiderH2VerifiedChunk.markerOK 21493 32 word21493 residualPacket.indices = true := by decide +kernel
private theorem interval21493 : Claim 21493 21524 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21493 marked21493
    residualPacket.sound (x-21493) (by omega)
  have hn : 21493+(x-21493)=x := by omega
  simpa only [hn] using h

private def word21525 : Nat := 34616571931997757943903132386705352017528003915835244565534957432276480
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21525 : WiderH2Route.verifyBlock 21525 32 word21525 = true := by decide +kernel
private theorem marked21525 : WiderH2VerifiedChunk.markerOK 21525 32 word21525 residualPacket.indices = true := by decide +kernel
private theorem interval21525 : Claim 21525 21556 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21525 marked21525
    residualPacket.sound (x-21525) (by omega)
  have hn : 21525+(x-21525)=x := by omega
  simpa only [hn] using h

private def word21557 : Nat := 1794454896366309127452702093938453654054161523513940596903581700816175111
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21557 : WiderH2Route.verifyBlock 21557 32 word21557 = true := by decide +kernel
private theorem marked21557 : WiderH2VerifiedChunk.markerOK 21557 32 word21557 residualPacket.indices = true := by decide +kernel
private theorem interval21557 : Claim 21557 21588 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21557 marked21557
    residualPacket.sound (x-21557) (by omega)
  have hn : 21557+(x-21557)=x := by omega
  simpa only [hn] using h

private def word21589 : Nat := 12368118173086646590577651443540854687015727716340199700315336940317838344
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21589 : WiderH2Route.verifyBlock 21589 32 word21589 = true := by decide +kernel
private theorem marked21589 : WiderH2VerifiedChunk.markerOK 21589 32 word21589 residualPacket.indices = true := by decide +kernel
private theorem interval21589 : Claim 21589 21620 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21589 marked21589
    residualPacket.sound (x-21589) (by omega)
  have hn : 21589+(x-21589)=x := by omega
  simpa only [hn] using h

private def word21621 : Nat := 83036636152629064796581697568656077869346018049553282586470221153895936
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21621 : WiderH2Route.verifyBlock 21621 32 word21621 = true := by decide +kernel
private theorem marked21621 : WiderH2VerifiedChunk.markerOK 21621 32 word21621 residualPacket.indices = true := by decide +kernel
private theorem interval21621 : Claim 21621 21652 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21621 marked21621
    residualPacket.sound (x-21621) (by omega)
  have hn : 21621+(x-21621)=x := by omega
  simpa only [hn] using h

private def word21653 : Nat := 1766847067658073798813651411603936164933028793214390128131580871186055175
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21653 : WiderH2Route.verifyBlock 21653 32 word21653 = true := by decide +kernel
private theorem marked21653 : WiderH2VerifiedChunk.markerOK 21653 32 word21653 residualPacket.indices = true := by decide +kernel
private theorem interval21653 : Claim 21653 21684 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21653 marked21653
    residualPacket.sound (x-21653) (by omega)
  have hn : 21653+(x-21653)=x := by omega
  simpa only [hn] using h

private def word21685 : Nat := 4533729756942619270043807136516976231382672420181180397863149855116517182212
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21685 : WiderH2Route.verifyBlock 21685 32 word21685 = true := by decide +kernel
private theorem marked21685 : WiderH2VerifiedChunk.markerOK 21685 32 word21685 residualPacket.indices = true := by decide +kernel
private theorem interval21685 : Claim 21685 21716 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21685 marked21685
    residualPacket.sound (x-21685) (by omega)
  have hn : 21685+(x-21685)=x := by omega
  simpa only [hn] using h

private def word21717 : Nat := 62115717532491214087691342939960139127920639021391211495161456836544000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21717 : WiderH2Route.verifyBlock 21717 32 word21717 = true := by decide +kernel
private theorem marked21717 : WiderH2VerifiedChunk.markerOK 21717 32 word21717 residualPacket.indices = true := by decide +kernel
private theorem interval21717 : Claim 21717 21748 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21717 marked21717
    residualPacket.sound (x-21717) (by omega)
  have hn : 21717+(x-21717)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 21333 21748 := (glue (glue (glue interval21333 (glue interval21365 interval21397)) (glue interval21429 (glue interval21461 interval21493))) (glue (glue interval21525 (glue interval21557 interval21589)) (glue (glue interval21621 interval21653) (glue interval21685 interval21717))))

#print axioms covered
end WiderH2V38Part06
