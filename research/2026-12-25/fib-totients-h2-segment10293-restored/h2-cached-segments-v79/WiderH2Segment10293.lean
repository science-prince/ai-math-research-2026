import WiderH2AdaptiveDevCore

namespace WiderH2Segment10293
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨10423,273457,true,[3, 7, 7817, 20849],[13, 107209]⟩,
  ⟨10429,15725,true,[5, 11, 13, 29, 71, 911, 7451],[]⟩,
  ⟨10505,27977,true,[2, 617, 619, 919, 1031, 1597, 3469, 3571, 14009],[5, 89, 661]⟩,
  ⟨10610,29261,true,[2, 17, 53, 109, 2269, 2357, 4373, 19441],[5, 11, 21221]⟩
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
  ⟨10664,29533,true,[2, 5, 17, 53, 61, 109, 157, 14221],[3, 7, 557, 743, 2417, 6709, 10663]⟩,
  ⟨10724,9597,true,[2, 5, 61, 89, 233, 661, 857, 1301, 3001, 8581],[3, 13, 29, 281]⟩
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

private def word10293 : Nat := 34508732145329105770172559694614759925987685320657413702070755202761728
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10293 : WiderH2Route.verifyBlock 10293 32 word10293 = true := by decide +kernel
private theorem marked10293 : WiderH2VerifiedChunk.markerOK 10293 32 word10293 residualPacket.indices = true := by decide +kernel
private theorem interval10293 : Claim 10293 10324 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10293 marked10293
    residualPacket.sound (n-10293) (by omega)
  have hn : 10293+(n-10293)=n := by omega
  simpa only [hn] using h

private def word10325 : Nat := 1794454475117104790039599597188292994410513245651859372750740896141082632
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10325 : WiderH2Route.verifyBlock 10325 32 word10325 = true := by decide +kernel
private theorem marked10325 : WiderH2VerifiedChunk.markerOK 10325 32 word10325 residualPacket.indices = true := by decide +kernel
private theorem interval10325 : Claim 10325 10356 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10325 marked10325
    residualPacket.sound (n-10325) (by omega)
  have hn : 10325+(n-10325)=n := by omega
  simpa only [hn] using h

private def word10357 : Nat := 1828686954685159034040876659198259126741184711754528033472372888027917845760
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10357 : WiderH2Route.verifyBlock 10357 32 word10357 = true := by decide +kernel
private theorem marked10357 : WiderH2VerifiedChunk.markerOK 10357 32 word10357 residualPacket.indices = true := by decide +kernel
private theorem interval10357 : Claim 10357 10388 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10357 marked10357
    residualPacket.sound (n-10357) (by omega)
  have hn : 10357+(n-10357)=n := by omega
  simpa only [hn] using h

private def word10389 : Nat := 7101896991265294180494761261149213428966881919170812688055828785194401792
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10389 : WiderH2Route.verifyBlock 10389 32 word10389 = true := by decide +kernel
private theorem marked10389 : WiderH2VerifiedChunk.markerOK 10389 32 word10389 residualPacket.indices = true := by decide +kernel
private theorem interval10389 : Claim 10389 10420 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10389 marked10389
    residualPacket.sound (n-10389) (by omega)
  have hn : 10389+(n-10389)=n := by omega
  simpa only [hn] using h

private def word10421 : Nat := 1766847489730024137211672311750801346197721892213056891598884124391047169
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10421 : WiderH2Route.verifyBlock 10421 32 word10421 = true := by decide +kernel
private theorem marked10421 : WiderH2VerifiedChunk.markerOK 10421 32 word10421 residualPacket.indices = true := by decide +kernel
private theorem interval10421 : Claim 10421 10452 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10421 marked10421
    residualPacket.sound (n-10421) (by omega)
  have hn : 10421+(n-10421)=n := by omega
  simpa only [hn] using h

private def word10453 : Nat := 3180324851402478668250774253214953691545154197590992549239055351526260211968
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10453 : WiderH2Route.verifyBlock 10453 32 word10453 = true := by decide +kernel
private theorem marked10453 : WiderH2VerifiedChunk.markerOK 10453 32 word10453 residualPacket.indices = true := by decide +kernel
private theorem interval10453 : Claim 10453 10484 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10453 marked10453
    residualPacket.sound (n-10453) (by omega)
  have hn : 10453+(n-10453)=n := by omega
  simpa only [hn] using h

private def word10485 : Nat := 34616571931997708521284391778469167388975499031473582456045806437859328
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10485 : WiderH2Route.verifyBlock 10485 32 word10485 = true := by decide +kernel
private theorem marked10485 : WiderH2VerifiedChunk.markerOK 10485 32 word10485 residualPacket.indices = true := by decide +kernel
private theorem interval10485 : Claim 10485 10516 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10485 marked10485
    residualPacket.sound (n-10485) (by omega)
  have hn : 10485+(n-10485)=n := by omega
  simpa only [hn] using h

private def word10517 : Nat := 1766848121603717654638425730294302174899290090383070906281404396596166661
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10517 : WiderH2Route.verifyBlock 10517 32 word10517 = true := by decide +kernel
private theorem marked10517 : WiderH2VerifiedChunk.markerOK 10517 32 word10517 residualPacket.indices = true := by decide +kernel
private theorem interval10517 : Claim 10517 10548 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10517 marked10517
    residualPacket.sound (n-10517) (by omega)
  have hn : 10517+(n-10517)=n := by omega
  simpa only [hn] using h

private def word10549 : Nat := 8834424043520198640535090157436533904350676360013337505315578749223175684
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10549 : WiderH2Route.verifyBlock 10549 32 word10549 = true := by decide +kernel
private theorem marked10549 : WiderH2VerifiedChunk.markerOK 10549 32 word10549 residualPacket.indices = true := by decide +kernel
private theorem interval10549 : Claim 10549 10580 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10549 marked10549
    residualPacket.sound (n-10549) (by omega)
  have hn : 10549+(n-10549)=n := by omega
  simpa only [hn] using h

private def word10581 : Nat := 1760107078522973030793663259483545324971373313322351610299321448380039168
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10581 : WiderH2Route.verifyBlock 10581 32 word10581 = true := by decide +kernel
private theorem marked10581 : WiderH2VerifiedChunk.markerOK 10581 32 word10581 residualPacket.indices = true := by decide +kernel
private theorem interval10581 : Claim 10581 10612 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10581 marked10581
    residualPacket.sound (n-10581) (by omega)
  have hn : 10581+(n-10581)=n := by omega
  simpa only [hn] using h

private def word10613 : Nat := 1766847065189791854424146666803564299364675805355740511712142492080406533
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10613 : WiderH2Route.verifyBlock 10613 32 word10613 = true := by decide +kernel
private theorem marked10613 : WiderH2VerifiedChunk.markerOK 10613 32 word10613 residualPacket.indices = true := by decide +kernel
private theorem interval10613 : Claim 10613 10644 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10613 marked10613
    residualPacket.sound (n-10613) (by omega)
  have hn : 10613+(n-10613)=n := by omega
  simpa only [hn] using h

private def word10645 : Nat := 1816318917391922118410004023561192505530186936833779879054337584216705860864
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10645 : WiderH2Route.verifyBlock 10645 32 word10645 = true := by decide +kernel
private theorem marked10645 : WiderH2VerifiedChunk.markerOK 10645 32 word10645 residualPacket.indices = true := by decide +kernel
private theorem interval10645 : Claim 10645 10676 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10645 marked10645
    residualPacket.sound (n-10645) (by omega)
  have hn : 10645+(n-10645)=n := by omega
  simpa only [hn] using h

private def word10677 : Nat := 48312224838910086321259888606820170655030319180761554408410730131947520
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10677 : WiderH2Route.verifyBlock 10677 32 word10677 = true := by decide +kernel
private theorem marked10677 : WiderH2VerifiedChunk.markerOK 10677 32 word10677 residualPacket.indices = true := by decide +kernel
private theorem interval10677 : Claim 10677 10708 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10677 marked10677
    residualPacket.sound (n-10677) (by omega)
  have hn : 10677+(n-10677)=n := by omega
  simpa only [hn] using h

private def word10709 : Nat := 1766847068069424829738887943521956325086153662798900680485334605766393857
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10709 : WiderH2Route.verifyBlock 10709 32 word10709 = true := by decide +kernel
private theorem marked10709 : WiderH2VerifiedChunk.markerOK 10709 32 word10709 residualPacket.indices = true := by decide +kernel
private theorem interval10709 : Claim 10709 10740 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10709 marked10709
    residualPacket.sound (n-10709) (by omega)
  have hn : 10709+(n-10709)=n := by omega
  simpa only [hn] using h

private def word10741 : Nat := 5894201835060648039206925851048735673035815246761347275122401684689032054528
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10741 : WiderH2Route.verifyBlock 10741 32 word10741 = true := by decide +kernel
private theorem marked10741 : WiderH2VerifiedChunk.markerOK 10741 32 word10741 residualPacket.indices = true := by decide +kernel
private theorem interval10741 : Claim 10741 10772 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10741 marked10741
    residualPacket.sound (n-10741) (by omega)
  have hn : 10741+(n-10741)=n := by omega
  simpa only [hn] using h

private def word10773 : Nat := 48312224838910233345047917425718134442562718009164755223495894032778240
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10773 : WiderH2Route.verifyBlock 10773 32 word10773 = true := by decide +kernel
private theorem marked10773 : WiderH2VerifiedChunk.markerOK 10773 32 word10773 residualPacket.indices = true := by decide +kernel
private theorem interval10773 : Claim 10773 10804 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10773 marked10773
    residualPacket.sound (n-10773) (by omega)
  have hn : 10773+(n-10773)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 10293 10804 := (glue (glue (glue (glue interval10293 interval10325) (glue interval10357 interval10389)) (glue (glue interval10421 interval10453) (glue interval10485 interval10517))) (glue (glue (glue interval10549 interval10581) (glue interval10613 interval10645)) (glue (glue interval10677 interval10709) (glue interval10741 interval10773))))

#print axioms covered
end WiderH2Segment10293
