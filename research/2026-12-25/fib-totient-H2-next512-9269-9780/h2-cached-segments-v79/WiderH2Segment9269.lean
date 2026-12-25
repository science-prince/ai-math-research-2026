import WiderH2AdaptiveDevCore

namespace WiderH2Segment9269
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨9284,104365,false,[3, 43, 89, 199, 307, 9283],[2, 5, 61, 1237]⟩,
  ⟨9295,18825,true,[3, 7, 13, 29, 47, 281, 1327, 4649, 11621, 14503],[5, 89, 233, 337, 661, 6761, 8581]⟩,
  ⟨9470,34569,true,[2, 13, 89, 421, 2789, 19801],[5, 11]⟩,
  ⟨9519,3749,true,[3, 5, 7, 11, 13, 29, 41, 47, 67, 71, 239, 281, 911, 1361, 1597, 1601, 2161, 2381, 3041, 3571],[2, 37, 113, 797]⟩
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
  ⟨9545,31949,false,[5, 1381, 28657],[2, 73, 149, 257, 2221, 4441, 5417, 6709, 8513]⟩,
  ⟨9583,234285,true,[3, 7, 47, 7187, 81463],[13, 73, 149, 1553, 2221]⟩,
  ⟨9589,14573,true,[5, 11, 13, 29, 71, 911, 2741],[4013]⟩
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
  ⟨9751,162193,true,[3, 7, 139, 461, 953, 1483, 2437, 2969, 4969, 28657],[13, 97, 397]⟩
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

private def word9269 : Nat := 1766847169679331244321858622908127179807825778964367786458317902884306945
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9269 : WiderH2Route.verifyBlock 9269 32 word9269 = true := by decide +kernel
private theorem marked9269 : WiderH2VerifiedChunk.markerOK 9269 32 word9269 residualPacket.indices = true := by decide +kernel
private theorem interval9269 : Claim 9269 9300 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9269 marked9269
    residualPacket.sound (n-9269) (by omega)
  have hn : 9269+(n-9269)=n := by omega
  simpa only [hn] using h

private def word9301 : Nat := 2724478200848223338058401616735299569416895064473679953842710312772435969280
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9301 : WiderH2Route.verifyBlock 9301 32 word9301 = true := by decide +kernel
private theorem marked9301 : WiderH2VerifiedChunk.markerOK 9301 32 word9301 residualPacket.indices = true := by decide +kernel
private theorem interval9301 : Claim 9301 9332 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9301 marked9301
    residualPacket.sound (n-9301) (by omega)
  have hn : 9301+(n-9301)=n := by omega
  simpa only [hn] using h

private def word9333 : Nat := 34508732145329056730321097992375569750497800888500358319077807867626496
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9333 : WiderH2Route.verifyBlock 9333 32 word9333 = true := by decide +kernel
private theorem marked9333 : WiderH2VerifiedChunk.markerOK 9333 32 word9333 residualPacket.indices = true := by decide +kernel
private theorem interval9333 : Claim 9333 9364 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9333 marked9333
    residualPacket.sound (n-9333) (by omega)
  have hn : 9333+(n-9333)=n := by omega
  simpa only [hn] using h

private def word9365 : Nat := 1766847067658023581999014183312962722031294204075937450133255815911112711
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9365 : WiderH2Route.verifyBlock 9365 32 word9365 = true := by decide +kernel
private theorem marked9365 : WiderH2VerifiedChunk.markerOK 9365 32 word9365 residualPacket.indices = true := by decide +kernel
private theorem interval9365 : Claim 9365 9396 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9365 marked9365
    residualPacket.sound (n-9365) (by omega)
  have hn : 9365+(n-9365)=n := by omega
  simpa only [hn] using h

private def word9397 : Nat := 2724478497407636701823846299619300083660288720790428157353698735114888152832
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9397 : WiderH2Route.verifyBlock 9397 32 word9397 = true := by decide +kernel
private theorem marked9397 : WiderH2VerifiedChunk.markerOK 9397 32 word9397 residualPacket.indices = true := by decide +kernel
private theorem interval9397 : Claim 9397 9428 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9397 marked9397
    residualPacket.sound (n-9397) (by omega)
  have hn : 9397+(n-9397)=n := by omega
  simpa only [hn] using h

private def word9429 : Nat := 34508732151756809673598983520671742311697131276954031935095832492179456
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9429 : WiderH2Route.verifyBlock 9429 32 word9429 = true := by decide +kernel
private theorem marked9429 : WiderH2VerifiedChunk.markerOK 9429 32 word9429 residualPacket.indices = true := by decide +kernel
private theorem interval9429 : Claim 9429 9460 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9429 marked9429
    residualPacket.sound (n-9429) (by omega)
  have hn : 9429+(n-9429)=n := by omega
  simpa only [hn] using h

private def word9461 : Nat := 1766847067658098907219838823482128759495317878271880047531486941311991813
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9461 : WiderH2Route.verifyBlock 9461 32 word9461 = true := by decide +kernel
private theorem marked9461 : WiderH2VerifiedChunk.markerOK 9461 32 word9461 residualPacket.indices = true := by decide +kernel
private theorem interval9461 : Claim 9461 9492 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9461 marked9461
    residualPacket.sound (n-9461) (by omega)
  have hn : 9461+(n-9461)=n := by omega
  simpa only [hn] using h

private def word9493 : Nat := 4084950440832480187366769074095372504349469543468071710061294701204589248768
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9493 : WiderH2Route.verifyBlock 9493 32 word9493 = true := by decide +kernel
private theorem marked9493 : WiderH2VerifiedChunk.markerOK 9493 32 word9493 residualPacket.indices = true := by decide +kernel
private theorem interval9493 : Claim 9493 9524 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9493 marked9493
    residualPacket.sound (n-9493) (by omega)
  have hn : 9493+(n-9493)=n := by omega
  simpa only [hn] using h

private def word9525 : Nat := 6901746758166801868290363864687573236768334949684396695789425221763072
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9525 : WiderH2Route.verifyBlock 9525 32 word9525 = true := by decide +kernel
private theorem marked9525 : WiderH2VerifiedChunk.markerOK 9525 32 word9525 residualPacket.indices = true := by decide +kernel
private theorem interval9525 : Claim 9525 9556 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9525 marked9525
    residualPacket.sound (n-9525) (by omega)
  have hn : 9525+(n-9525)=n := by omega
  simpa only [hn] using h

private def word9557 : Nat := 1766848644051427158324814887858371081206602325671406011314315012673175557
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9557 : WiderH2Route.verifyBlock 9557 32 word9557 = true := by decide +kernel
private theorem marked9557 : WiderH2VerifiedChunk.markerOK 9557 32 word9557 residualPacket.indices = true := by decide +kernel
private theorem interval9557 : Claim 9557 9588 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9557 marked9557
    residualPacket.sound (n-9557) (by omega)
  have hn : 9557+(n-9557)=n := by omega
  simpa only [hn] using h

private def word9589 : Nat := 8834262283846648597280299640335274276774902367859224215850920257693680895
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9589 : WiderH2Route.verifyBlock 9589 32 word9589 = true := by decide +kernel
private theorem marked9589 : WiderH2VerifiedChunk.markerOK 9589 32 word9589 residualPacket.indices = true := by decide +kernel
private theorem interval9589 : Claim 9589 9620 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9589 marked9589
    residualPacket.sound (n-9589) (by omega)
  have hn : 9589+(n-9589)=n := by omega
  simpa only [hn] using h

private def word9621 : Nat := 41572238172122647339291010432488814868754772325309344849719833820987392
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9621 : WiderH2Route.verifyBlock 9621 32 word9621 = true := by decide +kernel
private theorem marked9621 : WiderH2VerifiedChunk.markerOK 9621 32 word9621 residualPacket.indices = true := by decide +kernel
private theorem interval9621 : Claim 9621 9652 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9621 marked9621
    residualPacket.sound (n-9621) (by omega)
  have hn : 9621+(n-9621)=n := by omega
  simpa only [hn] using h

private def word9653 : Nat := 1766847065189791854424152512810113622965964026377992276854194383928950791
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9653 : WiderH2Route.verifyBlock 9653 32 word9653 = true := by decide +kernel
private theorem marked9653 : WiderH2VerifiedChunk.markerOK 9653 32 word9653 residualPacket.indices = true := by decide +kernel
private theorem interval9653 : Claim 9653 9684 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9653 marked9653
    residualPacket.sound (n-9653) (by omega)
  have hn : 9653+(n-9653)=n := by omega
  simpa only [hn] using h

private def word9685 : Nat := 1819852611521488503589029229536069835014408015712796998316642846570920806144
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9685 : WiderH2Route.verifyBlock 9685 32 word9685 = true := by decide +kernel
private theorem marked9685 : WiderH2VerifiedChunk.markerOK 9685 32 word9685 residualPacket.indices = true := by decide +kernel
private theorem interval9685 : Claim 9685 9716 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9685 marked9685
    residualPacket.sound (n-9685) (by omega)
  have hn : 9685+(n-9685)=n := by omega
  simpa only [hn] using h

private def word9717 : Nat := 34508732145328958746387453878991457944291692628815290999919805007462400
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9717 : WiderH2Route.verifyBlock 9717 32 word9717 = true := by decide +kernel
private theorem marked9717 : WiderH2VerifiedChunk.markerOK 9717 32 word9717 residualPacket.indices = true := by decide +kernel
private theorem interval9717 : Claim 9717 9748 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9717 marked9717
    residualPacket.sound (n-9717) (by omega)
  have hn : 9717+(n-9717)=n := by omega
  simpa only [hn] using h

private def word9749 : Nat := 1766847069714904278650904649435654903475038074584803015671976813639172097
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9749 : WiderH2Route.verifyBlock 9749 32 word9749 = true := by decide +kernel
private theorem marked9749 : WiderH2VerifiedChunk.markerOK 9749 32 word9749 residualPacket.indices = true := by decide +kernel
private theorem interval9749 : Claim 9749 9780 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9749 marked9749
    residualPacket.sound (n-9749) (by omega)
  have hn : 9749+(n-9749)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 9269 9780 := (glue (glue (glue (glue interval9269 interval9301) (glue interval9333 interval9365)) (glue (glue interval9397 interval9429) (glue interval9461 interval9493))) (glue (glue (glue interval9525 interval9557) (glue interval9589 interval9621)) (glue (glue interval9653 interval9685) (glue interval9717 interval9749))))

#print axioms covered
end WiderH2Segment9269
