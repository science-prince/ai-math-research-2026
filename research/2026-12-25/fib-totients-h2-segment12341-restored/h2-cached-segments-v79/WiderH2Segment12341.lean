import WiderH2AdaptiveDevCore

namespace WiderH2Segment12341
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨12349,7057,true,[5, 11, 37, 101, 113, 131, 151, 191, 233, 521, 761, 1301, 1901, 2081, 3001, 3251, 4751, 5701],[953]⟩,
  ⟨12410,16677,false,[5, 11, 1597, 3571, 9521, 9929],[2, 13, 17, 421, 4729, 8273, 15761]⟩,
  ⟨12425,12213,true,[2, 37, 113, 229, 653, 797, 9349],[5, 13, 701, 3001, 4261, 6673]⟩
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
  ⟨12655,194573,true,[3, 7, 13, 29, 47, 281, 677, 3163, 6329, 14503],[5, 20249, 45557]⟩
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

private def rows2 : List Row := [
  ⟨12704,17237,true,[2, 5, 13, 61, 89, 421, 661, 1693],[3, 7, 47, 2207, 12703]⟩,
  ⟨12830,30133,true,[2, 13, 233, 421, 1973, 26321],[5, 11]⟩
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

private def residualPacket : Packet := (unite packet0 (unite packet1 packet2))

private def word12341 : Nat := 1766847700354563534614652135666372606259961344598509860968198912474677255
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12341 : WiderH2Route.verifyBlock 12341 32 word12341 = true := by decide +kernel
private theorem marked12341 : WiderH2VerifiedChunk.markerOK 12341 32 word12341 residualPacket.indices = true := by decide +kernel
private theorem interval12341 : Claim 12341 12372 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12341 marked12341
    residualPacket.sound (n-12341) (by omega)
  have hn : 12341+(n-12341)=n := by omega
  simpa only [hn] using h

private def word12373 : Nat := 3641471935311285696705808497139959410525490434751923019056445788770143305988
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12373 : WiderH2Route.verifyBlock 12373 32 word12373 = true := by decide +kernel
private theorem marked12373 : WiderH2VerifiedChunk.markerOK 12373 32 word12373 residualPacket.indices = true := by decide +kernel
private theorem interval12373 : Claim 12373 12404 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12373 marked12373
    residualPacket.sound (n-12373) (by omega)
  have hn : 12373+(n-12373)=n := by omega
  simpa only [hn] using h

private def word12405 : Nat := 34616571931997708904408276995116967679893460066198016551925114761969664
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12405 : WiderH2Route.verifyBlock 12405 32 word12405 = true := by decide +kernel
private theorem marked12405 : WiderH2VerifiedChunk.markerOK 12405 32 word12405 residualPacket.indices = true := by decide +kernel
private theorem interval12405 : Claim 12405 12436 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12405 marked12405
    residualPacket.sound (n-12405) (by omega)
  have hn : 12405+(n-12405)=n := by omega
  simpa only [hn] using h

private def word12437 : Nat := 1766847910156394593642360049411686731097675518930237985687567436372836357
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12437 : WiderH2Route.verifyBlock 12437 32 word12437 = true := by decide +kernel
private theorem marked12437 : WiderH2VerifiedChunk.markerOK 12437 32 word12437 residualPacket.indices = true := by decide +kernel
private theorem interval12437 : Claim 12437 12468 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12437 marked12437
    residualPacket.sound (n-12437) (by omega)
  have hn : 12437+(n-12437)=n := by omega
  simpa only [hn] using h

private def word12469 : Nat := 8834424043520223748942031681279026375227784452155672284016164121465587208
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12469 : WiderH2Route.verifyBlock 12469 32 word12469 = true := by decide +kernel
private theorem marked12469 : WiderH2VerifiedChunk.markerOK 12469 32 word12469 residualPacket.indices = true := by decide +kernel
private theorem interval12469 : Claim 12469 12500 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12469 marked12469
    residualPacket.sound (n-12469) (by omega)
  have hn : 12469+(n-12469)=n := by omega
  simpa only [hn] using h

private def word12501 : Nat := 42650636038809653728226768297317953167224217992168494536296118070870016
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12501 : WiderH2Route.verifyBlock 12501 32 word12501 = true := by decide +kernel
private theorem marked12501 : WiderH2VerifiedChunk.markerOK 12501 32 word12501 residualPacket.indices = true := by decide +kernel
private theorem interval12501 : Claim 12501 12532 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12501 marked12501
    residualPacket.sound (n-12501) (by omega)
  have hn : 12501+(n-12501)=n := by omega
  simpa only [hn] using h

private def word12533 : Nat := 1766847065189791854422655935133486778388108205287530708626203439612166151
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12533 : WiderH2Route.verifyBlock 12533 32 word12533 = true := by decide +kernel
private theorem marked12533 : WiderH2VerifiedChunk.markerOK 12533 32 word12533 residualPacket.indices = true := by decide +kernel
private theorem interval12533 : Claim 12533 12564 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12533 marked12533
    residualPacket.sound (n-12533) (by omega)
  have hn : 12533+(n-12533)=n := by omega
  simpa only [hn] using h

private def word12565 : Nat := 2720944722398247978957185086375784469783074109077270784697027432684665702144
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12565 : WiderH2Route.verifyBlock 12565 32 word12565 = true := by decide +kernel
private theorem marked12565 : WiderH2VerifiedChunk.markerOK 12565 32 word12565 residualPacket.indices = true := by decide +kernel
private theorem interval12565 : Claim 12565 12596 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12565 marked12565
    residualPacket.sound (n-12565) (by omega)
  have hn : 12565+(n-12565)=n := by omega
  simpa only [hn] using h

private def word12597 : Nat := 48312224838910086321256965603895319122388636558790062749987198455578624
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12597 : WiderH2Route.verifyBlock 12597 32 word12597 = true := by decide +kernel
private theorem marked12597 : WiderH2VerifiedChunk.markerOK 12597 32 word12597 residualPacket.indices = true := by decide +kernel
private theorem interval12597 : Claim 12597 12628 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12597 marked12597
    residualPacket.sound (n-12597) (by omega)
  have hn : 12597+(n-12597)=n := by omega
  simpa only [hn] using h

private def word12629 : Nat := 1766847169679306135914174633353307413656824009233427254463149876741472257
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12629 : WiderH2Route.verifyBlock 12629 32 word12629 = true := by decide +kernel
private theorem marked12629 : WiderH2VerifiedChunk.markerOK 12629 32 word12629 residualPacket.indices = true := by decide +kernel
private theorem interval12629 : Claim 12629 12660 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12629 marked12629
    residualPacket.sound (n-12629) (by omega)
  have hn : 12629+(n-12629)=n := by omega
  simpa only [hn] using h

private def word12661 : Nat := 2724478200848226551934490134715850653341079827928523412855523126415298921732
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12661 : WiderH2Route.verifyBlock 12661 32 word12661 = true := by decide +kernel
private theorem marked12661 : WiderH2VerifiedChunk.markerOK 12661 32 word12661 residualPacket.indices = true := by decide +kernel
private theorem interval12661 : Claim 12661 12692 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12661 marked12661
    residualPacket.sound (n-12661) (by omega)
  have hn : 12661+(n-12661)=n := by omega
  simpa only [hn] using h

private def word12693 : Nat := 48420064625578836095791451097229213486893930302416911590854070615737344
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12693 : WiderH2Route.verifyBlock 12693 32 word12693 = true := by decide +kernel
private theorem marked12693 : WiderH2VerifiedChunk.markerOK 12693 32 word12693 residualPacket.indices = true := by decide +kernel
private theorem interval12693 : Claim 12693 12724 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12693 marked12693
    residualPacket.sound (n-12693) (by omega)
  have hn : 12693+(n-12693)=n := by omega
  simpa only [hn] using h

private def word12725 : Nat := 1794454475117104790038103019511666149801503643405362506419097901568950279
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12725 : WiderH2Route.verifyBlock 12725 32 word12725 = true := by decide +kernel
private theorem marked12725 : WiderH2VerifiedChunk.markerOK 12725 32 word12725 residualPacket.indices = true := by decide +kernel
private theorem interval12725 : Claim 12725 12756 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12725 marked12725
    residualPacket.sound (n-12725) (by omega)
  have hn : 12725+(n-12725)=n := by omega
  simpa only [hn] using h

private def word12757 : Nat := 21728685580083841526751339360908651030837511382165485169825555454769655973636
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12757 : WiderH2Route.verifyBlock 12757 32 word12757 = true := by decide +kernel
private theorem marked12757 : WiderH2VerifiedChunk.markerOK 12757 32 word12757 residualPacket.indices = true := by decide +kernel
private theorem interval12757 : Claim 12757 12788 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12757 marked12757
    residualPacket.sound (n-12757) (by omega)
  have hn : 12757+(n-12757)=n := by omega
  simpa only [hn] using h

private def word12789 : Nat := 7115700483962089180326909901260129258160598894444424871213387881660874752
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12789 : WiderH2Route.verifyBlock 12789 32 word12789 = true := by decide +kernel
private theorem marked12789 : WiderH2VerifiedChunk.markerOK 12789 32 word12789 residualPacket.indices = true := by decide +kernel
private theorem interval12789 : Claim 12789 12820 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12789 marked12789
    residualPacket.sound (n-12789) (by omega)
  have hn : 12789+(n-12789)=n := by omega
  simpa only [hn] using h

private def word12821 : Nat := 1766847067658067521711167736084858904159874654679130400886343244970393607
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12821 : WiderH2Route.verifyBlock 12821 32 word12821 = true := by decide +kernel
private theorem marked12821 : WiderH2VerifiedChunk.markerOK 12821 32 word12821 residualPacket.indices = true := by decide +kernel
private theorem interval12821 : Claim 12821 12852 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12821 marked12821
    residualPacket.sound (n-12821) (by omega)
  have hn : 12821+(n-12821)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 12341 12852 := (glue (glue (glue (glue interval12341 interval12373) (glue interval12405 interval12437)) (glue (glue interval12469 interval12501) (glue interval12533 interval12565))) (glue (glue (glue interval12597 interval12629) (glue interval12661 interval12693)) (glue (glue interval12725 interval12757) (glue interval12789 interval12821))))

#print axioms covered
end WiderH2Segment12341
