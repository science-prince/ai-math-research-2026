import WiderH2AdaptiveDevCore

namespace WiderH2Segment13365
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨13369,19773,true,[5, 11, 13, 29, 71, 911, 3821],[]⟩,
  ⟨13375,20417,true,[3, 7, 37, 43, 47, 89, 113, 199, 263, 307, 419, 607, 881, 967, 1087, 1409, 1823, 2207, 3343, 4481, 6689, 9349, 12161, 20063],[5, 2141, 3001]⟩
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
  ⟨13447,192181,false,[13, 677, 1597, 26893],[3, 7, 163, 2789, 40343, 59369]⟩,
  ⟨13495,24501,true,[3, 7, 13, 29, 281, 3373, 14503],[5, 16193]⟩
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
  ⟨13604,83621,false,[3, 37, 113, 359, 9349, 21481],[2, 5, 61]⟩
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
  ⟨13719,5413,true,[3, 5, 7, 11, 13, 29, 41, 71, 97, 281, 491, 911, 1471, 2161],[2, 1597, 1613, 3229, 5381]⟩,
  ⟨13789,20245,true,[5, 11, 13, 29, 71, 911, 15761],[]⟩,
  ⟨13796,27977,true,[2, 13, 17, 53, 109, 421, 20441],[3, 6899]⟩,
  ⟨13850,180993,false,[5, 11, 101, 151, 1109, 3001, 27701, 36011],[2, 17, 37, 53, 109, 113, 797, 2269, 4373, 6841, 8209, 19441, 33857, 54833]⟩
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

private def residualPacket : Packet := (unite (unite packet0 packet1) (unite packet2 packet3))

private def word13365 : Nat := 34616571931997708712492650990472557307031270983725608507024481233993728
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13365 : WiderH2Route.verifyBlock 13365 32 word13365 = true := by decide +kernel
private theorem marked13365 : WiderH2VerifiedChunk.markerOK 13365 32 word13365 residualPacket.indices = true := by decide +kernel
private theorem interval13365 : Claim 13365 13396 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13365 marked13365
    residualPacket.sound (n-13365) (by omega)
  have hn : 13365+(n-13365)=n := by omega
  simpa only [hn] using h

private def word13397 : Nat := 1766847910979146871727528953826149575534202061177522664305121742876114949
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13397 : WiderH2Route.verifyBlock 13397 32 word13397 = true := by decide +kernel
private theorem marked13397 : WiderH2VerifiedChunk.markerOK 13397 32 word13397 residualPacket.indices = true := by decide +kernel
private theorem interval13397 : Claim 13397 13428 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13397 marked13397
    residualPacket.sound (n-13397) (by omega)
  have hn : 13397+(n-13397)=n := by omega
  simpa only [hn] using h

private def word13429 : Nat := 12368118173083420160285662672233577446371275809389972698568384675196176904
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13429 : WiderH2Route.verifyBlock 13429 32 word13429 = true := by decide +kernel
private theorem marked13429 : WiderH2VerifiedChunk.markerOK 13429 32 word13429 residualPacket.indices = true := by decide +kernel
private theorem interval13429 : Claim 13429 13460 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13429 marked13429
    residualPacket.sound (n-13429) (by omega)
  have hn : 13429+(n-13429)=n := by omega
  simpa only [hn] using h

private def word13461 : Nat := 55375730865703823954011983992917066552838899468973854577662887448346624
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13461 : WiderH2Route.verifyBlock 13461 32 word13461 = true := by decide +kernel
private theorem marked13461 : WiderH2VerifiedChunk.markerOK 13461 32 word13461 residualPacket.indices = true := by decide +kernel
private theorem interval13461 : Claim 13461 13492 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13461 marked13461
    residualPacket.sound (n-13461) (by omega)
  have hn : 13461+(n-13461)=n := by omega
  simpa only [hn] using h

private def word13493 : Nat := 1766847065189804408627623286171641297234420452116362254456835225243549703
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13493 : WiderH2Route.verifyBlock 13493 32 word13493 = true := by decide +kernel
private theorem marked13493 : WiderH2VerifiedChunk.markerOK 13493 32 word13493 residualPacket.indices = true := by decide +kernel
private theorem interval13493 : Claim 13493 13524 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13493 marked13493
    residualPacket.sound (n-13493) (by omega)
  have hn : 13493+(n-13493)=n := by omega
  simpa only [hn] using h

private def word13525 : Nat := 2720944614560103613590062066571279090659583962397948552699451794999037920512
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13525 : WiderH2Route.verifyBlock 13525 32 word13525 = true := by decide +kernel
private theorem marked13525 : WiderH2VerifiedChunk.markerOK 13525 32 word13525 residualPacket.indices = true := by decide +kernel
private theorem interval13525 : Claim 13525 13556 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13525 marked13525
    residualPacket.sound (n-13525) (by omega)
  have hn : 13525+(n-13525)=n := by omega
  simpa only [hn] using h

private def word13557 : Nat := 34508732145328958746390376882614568893855142225424980961370281982623744
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13557 : WiderH2Route.verifyBlock 13557 32 word13557 = true := by decide +kernel
private theorem marked13557 : WiderH2VerifiedChunk.markerOK 13557 32 word13557 residualPacket.indices = true := by decide +kernel
private theorem interval13557 : Claim 13557 13588 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13557 marked13557
    residualPacket.sound (n-13557) (by omega)
  have hn : 13557+(n-13557)=n := by omega
  simpa only [hn] using h

private def word13589 : Nat := 1766847489318604058169606007875693225155152109017776108854266659112288257
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13589 : WiderH2Route.verifyBlock 13589 32 word13589 = true := by decide +kernel
private theorem marked13589 : WiderH2VerifiedChunk.markerOK 13589 32 word13589 residualPacket.indices = true := by decide +kernel
private theorem interval13589 : Claim 13589 13620 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13589 marked13589
    residualPacket.sound (n-13589) (by omega)
  have hn : 13589+(n-13589)=n := by omega
  simpa only [hn] using h

private def word13621 : Nat := 3632637592144316097340305050097710770476406470109865792780548483631477164292
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13621 : WiderH2Route.verifyBlock 13621 32 word13621 = true := by decide +kernel
private theorem marked13621 : WiderH2VerifiedChunk.markerOK 13621 32 word13621 residualPacket.indices = true := by decide +kernel
private theorem interval13621 : Claim 13621 13652 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13621 marked13621
    residualPacket.sound (n-13621) (by omega)
  have hn : 13621+(n-13621)=n := by omega
  simpa only [hn] using h

private def word13653 : Nat := 48420064625578836095791451097489869779955292101244522492507269646845440
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13653 : WiderH2Route.verifyBlock 13653 32 word13653 = true := by decide +kernel
private theorem marked13653 : WiderH2VerifiedChunk.markerOK 13653 32 word13653 residualPacket.indices = true := by decide +kernel
private theorem interval13653 : Claim 13653 13684 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13653 marked13653
    residualPacket.sound (n-13653) (by omega)
  have hn : 13653+(n-13653)=n := by omega
  simpa only [hn] using h

private def word13685 : Nat := 1808257967810685917614469108912847045325800057313288764371034710699737096
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13685 : WiderH2Route.verifyBlock 13685 32 word13685 = true := by decide +kernel
private theorem marked13685 : WiderH2VerifiedChunk.markerOK 13685 32 word13685 residualPacket.indices = true := by decide +kernel
private theorem interval13685 : Claim 13685 13716 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13685 marked13685
    residualPacket.sound (n-13685) (by omega)
  have hn : 13685+(n-13685)=n := by omega
  simpa only [hn] using h

private def word13717 : Nat := 1832220756654499257426513914887298829417574793582754214774271661263881701124
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13717 : WiderH2Route.verifyBlock 13717 32 word13717 = true := by decide +kernel
private theorem marked13717 : WiderH2VerifiedChunk.markerOK 13717 32 word13717 residualPacket.indices = true := by decide +kernel
private theorem interval13717 : Claim 13717 13748 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13717 marked13717
    residualPacket.sound (n-13717) (by omega)
  have hn : 13717+(n-13717)=n := by omega
  simpa only [hn] using h

private def word13749 : Nat := 7115808323748757783269212454536949551272880199809692366301485224066875392
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13749 : WiderH2Route.verifyBlock 13749 32 word13749 = true := by decide +kernel
private theorem marked13749 : WiderH2VerifiedChunk.markerOK 13749 32 word13749 residualPacket.indices = true := by decide +kernel
private theorem interval13749 : Claim 13749 13780 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13749 marked13749
    residualPacket.sound (n-13749) (by omega)
  have hn : 13749+(n-13749)=n := by omega
  simpa only [hn] using h

private def word13781 : Nat := 1766847489729992751703001224353531819181593785950852880722759504265871367
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13781 : WiderH2Route.verifyBlock 13781 32 word13781 = true := by decide +kernel
private theorem marked13781 : WiderH2VerifiedChunk.markerOK 13781 32 word13781 residualPacket.indices = true := by decide +kernel
private theorem interval13781 : Claim 13781 13812 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13781 marked13781
    residualPacket.sound (n-13781) (by omega)
  have hn : 13781+(n-13781)=n := by omega
  simpa only [hn] using h

private def word13813 : Nat := 4989576245735547460728950225677075778147120892002021277943686901294367245572
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13813 : WiderH2Route.verifyBlock 13813 32 word13813 = true := by decide +kernel
private theorem marked13813 : WiderH2VerifiedChunk.markerOK 13813 32 word13813 residualPacket.indices = true := by decide +kernel
private theorem interval13813 : Claim 13813 13844 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13813 marked13813
    residualPacket.sound (n-13813) (by omega)
  have hn : 13813+(n-13813)=n := by omega
  simpa only [hn] using h

private def word13845 : Nat := 34616571931997757560789477592491472954124485279352159885306172308258816
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13845 : WiderH2Route.verifyBlock 13845 32 word13845 = true := by decide +kernel
private theorem marked13845 : WiderH2VerifiedChunk.markerOK 13845 32 word13845 residualPacket.indices = true := by decide +kernel
private theorem interval13845 : Claim 13845 13876 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13845 marked13845
    residualPacket.sound (n-13845) (by omega)
  have hn : 13845+(n-13845)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 13365 13876 := (glue (glue (glue (glue interval13365 interval13397) (glue interval13429 interval13461)) (glue (glue interval13493 interval13525) (glue interval13557 interval13589))) (glue (glue (glue interval13621 interval13653) (glue interval13685 interval13717)) (glue (glue interval13749 interval13781) (glue interval13813 interval13845))))

#print axioms covered
end WiderH2Segment13365
