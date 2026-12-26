import WiderHardWheel11570V22

namespace WiderH2Segment11317ModularV23
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨11324,48861,false,[3, 37, 113, 9349],[2, 5, 61, 3001, 5737, 18121]⟩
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
  ⟨11345,63077,true,[2, 557, 1097, 2417, 4513, 34039],[5]⟩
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
  ⟨11384,25749,true,[2, 5, 17, 61, 89, 137, 197, 661, 829, 1381, 18077, 19801],[3, 7, 11383, 22769]⟩,
  ⟨11431,298637,true,[3, 7, 2857, 8573],[13, 6673, 8693, 28657]⟩,
  ⟨11491,11585,true,[3, 67, 233, 337, 521, 883, 1597, 2027, 3571],[]⟩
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
  ⟨11525,63305,true,[2, 677, 919, 1597, 3469, 3571],[5, 3001, 9221, 26737]⟩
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

private def packet4 : Packet :=
  ⟨[11570], by
    intro i hi
    have h : i=11570 := List.mem_singleton.mp hi
    subst i
    exact WiderHardWheel11570V22.actualComparison⟩

private def rows5 : List Row := [
  ⟨11689,17693,true,[5, 11, 13, 29, 71, 911, 2339, 7013, 14029],[]⟩,
  ⟨11744,15501,true,[2, 5, 17, 53, 61, 109, 173, 2089, 2269, 4373, 6961],[3, 7, 47, 733, 2207, 11743]⟩,
  ⟨11765,52597,false,[5, 233, 8689],[2, 73, 149, 317, 953, 2221, 4441]⟩,
  ⟨11767,236881,true,[3, 7, 20593, 44131],[13, 2789, 59369]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds5 : rows5.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes5 : rows5.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri5 : rows5.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel5 : rows5.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap5 : rows5.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet5 : Packet :=
  ⟨rows5.map Row.n, allCertified rows5 bounds5 primes5 copri5 wheel5 gap5⟩

private def rows6 : List Row := [
  ⟨11815,18909,true,[3, 7, 13, 29, 281, 2953, 9283, 14503],[5, 277, 1597, 9521]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds6 : rows6.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes6 : rows6.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri6 : rows6.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel6 : rows6.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap6 : rows6.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet6 : Packet :=
  ⟨rows6.map Row.n, allCertified rows6 bounds6 primes6 copri6 wheel6 gap6⟩

private def residualPacket : Packet := (unite (unite packet0 (unite packet1 packet2)) (unite (unite packet3 packet4) (unite packet5 packet6)))

private def word11317 : Nat := 3629110745841209571067557782537662057723147780481363461428187240005703566592
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11317 : WiderH2Route.verifyBlock 11317 32 word11317 = true := by decide +kernel
private theorem marked11317 : WiderH2VerifiedChunk.markerOK 11317 32 word11317 residualPacket.indices = true := by decide +kernel
private theorem interval11317 : Claim 11317 11348 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11317 marked11317
    residualPacket.sound (n-11317) (by omega)
  have hn : 11317+(n-11317)=n := by omega
  simpa only [hn] using h

private def word11349 : Nat := 7115700483962089180326909901259955033588735373951131623414382816336609280
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11349 : WiderH2Route.verifyBlock 11349 32 word11349 = true := by decide +kernel
private theorem marked11349 : WiderH2VerifiedChunk.markerOK 11349 32 word11349 residualPacket.indices = true := by decide +kernel
private theorem interval11349 : Claim 11349 11380 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11349 marked11349
    residualPacket.sound (n-11349) (by omega)
  have hn : 11349+(n-11349)=n := by omega
  simpa only [hn] using h

private def word11381 : Nat := 1766847068480857462982177231240377178629586738587271597054888408525635589
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11381 : WiderH2Route.verifyBlock 11381 32 word11381 = true := by decide +kernel
private theorem marked11381 : WiderH2VerifiedChunk.markerOK 11381 32 word11381 residualPacket.indices = true := by decide +kernel
private theorem interval11381 : Claim 11381 11412 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11381 marked11381
    residualPacket.sound (n-11381) (by omega)
  have hn : 11381+(n-11381)=n := by omega
  simpa only [hn] using h

private def word11413 : Nat := 3180324905325669464527280232169530176523985357803458331655559242966548612356
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11413 : WiderH2Route.verifyBlock 11413 32 word11413 = true := by decide +kernel
private theorem marked11413 : WiderH2VerifiedChunk.markerOK 11413 32 word11413 residualPacket.indices = true := by decide +kernel
private theorem interval11413 : Claim 11413 11444 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11413 marked11413
    residualPacket.sound (n-11413) (by omega)
  have hn : 11413+(n-11413)=n := by omega
  simpa only [hn] using h

private def word11445 : Nat := 6901746758166851195125210076328061617843555627169388038825702435389440
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11445 : WiderH2Route.verifyBlock 11445 32 word11445 = true := by decide +kernel
private theorem marked11445 : WiderH2VerifiedChunk.markerOK 11445 32 word11445 residualPacket.indices = true := by decide +kernel
private theorem interval11445 : Claim 11445 11476 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11445 marked11445
    residualPacket.sound (n-11445) (by omega)
  have hn : 11445+(n-11445)=n := by omega
  simpa only [hn] using h

private def word11477 : Nat := 1766847910979134317907924508512858221152766299579607869708992294684786695
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11477 : WiderH2Route.verifyBlock 11477 32 word11477 = true := by decide +kernel
private theorem marked11477 : WiderH2VerifiedChunk.markerOK 11477 32 word11477 residualPacket.indices = true := by decide +kernel
private theorem interval11477 : Claim 11477 11508 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11477 marked11477
    residualPacket.sound (n-11477) (by omega)
  have hn : 11477+(n-11477)=n := by omega
  simpa only [hn] using h

private def word11509 : Nat := 8834370123633292091432536795881992154736389377607801135981090602670361094
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11509 : WiderH2Route.verifyBlock 11509 32 word11509 = true := by decide +kernel
private theorem marked11509 : WiderH2VerifiedChunk.markerOK 11509 32 word11509 residualPacket.indices = true := by decide +kernel
private theorem interval11509 : Claim 11509 11540 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11509 marked11509
    residualPacket.sound (n-11509) (by omega)
  have hn : 11509+(n-11509)=n := by omega
  simpa only [hn] using h

private def word11541 : Nat := 1760160998416307454577123660490358378969264087014589181297957737439756288
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11541 : WiderH2Route.verifyBlock 11541 32 word11541 = true := by decide +kernel
private theorem marked11541 : WiderH2VerifiedChunk.markerOK 11541 32 word11541 residualPacket.indices = true := by decide +kernel
private theorem interval11541 : Claim 11541 11572 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11541 marked11541
    residualPacket.sound (n-11541) (by omega)
  have hn : 11541+(n-11541)=n := by omega
  simpa only [hn] using h

private def word11573 : Nat := 1766847065189804408627623286171641294555195114656056651086481898200236037
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11573 : WiderH2Route.verifyBlock 11573 32 word11573 = true := by decide +kernel
private theorem marked11573 : WiderH2VerifiedChunk.markerOK 11573 32 word11573 residualPacket.indices = true := by decide +kernel
private theorem interval11573 : Claim 11573 11604 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11573 marked11573
    residualPacket.sound (n-11573) (by omega)
  have hn : 11573+(n-11573)=n := by omega
  simpa only [hn] using h

private def word11605 : Nat := 3625570311724990873225185710119009900916083227698554315879296846323595086080
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11605 : WiderH2Route.verifyBlock 11605 32 word11605 = true := by decide +kernel
private theorem marked11605 : WiderH2VerifiedChunk.markerOK 11605 32 word11605 residualPacket.indices = true := by decide +kernel
private theorem interval11605 : Claim 11605 11636 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11605 marked11605
    residualPacket.sound (n-11605) (by omega)
  have hn : 11605+(n-11605)=n := by omega
  simpa only [hn] using h

private def word11637 : Nat := 48312224838910086321256965603546869978661594327009825374956411003404288
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11637 : WiderH2Route.verifyBlock 11637 32 word11637 = true := by decide +kernel
private theorem marked11637 : WiderH2VerifiedChunk.markerOK 11637 32 word11637 residualPacket.indices = true := by decide +kernel
private theorem interval11637 : Claim 11637 11668 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11637 marked11637
    residualPacket.sound (n-11637) (by omega)
  have hn : 11637+(n-11637)=n := by omega
  simpa only [hn] using h

private def word11669 : Nat := 1766847491786860894151030696177528646973982540887871867246683757119864833
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11669 : WiderH2Route.verifyBlock 11669 32 word11669 = true := by decide +kernel
private theorem marked11669 : WiderH2VerifiedChunk.markerOK 11669 32 word11669 residualPacket.indices = true := by decide +kernel
private theorem interval11669 : Claim 11669 11700 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11669 marked11669
    residualPacket.sound (n-11669) (by omega)
  have hn : 11669+(n-11669)=n := by omega
  simpa only [hn] using h

private def word11701 : Nat := 1828686739005585696835758301839190963774851290686953820307621137769331689220
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11701 : WiderH2Route.verifyBlock 11701 32 word11701 = true := by decide +kernel
private theorem marked11701 : WiderH2VerifiedChunk.markerOK 11701 32 word11701 residualPacket.indices = true := by decide +kernel
private theorem interval11701 : Claim 11701 11732 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11701 marked11701
    residualPacket.sound (n-11701) (by omega)
  have hn : 11701+(n-11701)=n := by omega
  simpa only [hn] using h

private def word11733 : Nat := 34508732145329105770178405700642090386803857523638610978601576735769600
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11733 : WiderH2Route.verifyBlock 11733 32 word11733 = true := by decide +kernel
private theorem marked11733 : WiderH2VerifiedChunk.markerOK 11733 32 word11733 residualPacket.indices = true := by decide +kernel
private theorem interval11733 : Claim 11733 11764 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11733 marked11733
    residualPacket.sound (n-11733) (by omega)
  have hn : 11733+(n-11733)=n := by omega
  simpa only [hn] using h

private def word11765 : Nat := 8875645804852304283057561010296612360370826236392594669681099736814125311
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11765 : WiderH2Route.verifyBlock 11765 32 word11765 = true := by decide +kernel
private theorem marked11765 : WiderH2VerifiedChunk.markerOK 11765 32 word11765 residualPacket.indices = true := by decide +kernel
private theorem interval11765 : Claim 11765 11796 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11765 marked11765
    residualPacket.sound (n-11765) (by omega)
  have hn : 11765+(n-11765)=n := by omega
  simpa only [hn] using h

private def word11797 : Nat := 2728012110657353469031093510625293547229180034766982184555911952084507034884
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11797 : WiderH2Route.verifyBlock 11797 32 word11797 = true := by decide +kernel
private theorem marked11797 : WiderH2VerifiedChunk.markerOK 11797 32 word11797 residualPacket.indices = true := by decide +kernel
private theorem interval11797 : Claim 11797 11828 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11797 marked11797
    residualPacket.sound (n-11797) (by omega)
  have hn : 11797+(n-11797)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 11317 11828 := (glue (glue (glue (glue interval11317 interval11349) (glue interval11381 interval11413)) (glue (glue interval11445 interval11477) (glue interval11509 interval11541))) (glue (glue (glue interval11573 interval11605) (glue interval11637 interval11669)) (glue (glue interval11701 interval11733) (glue interval11765 interval11797))))

#print axioms covered
end WiderH2Segment11317ModularV23
