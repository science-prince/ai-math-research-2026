import WiderH2AdaptiveDevCore

namespace WiderH2Segment18485
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨18584,29841,false,[3, 7, 139, 461, 809, 4969, 7879, 18583, 28657],[2, 5, 13, 17, 61, 353, 421, 1181, 2477, 3541, 7433]⟩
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
  ⟨18785,54157,true,[2, 557, 809, 2417, 7879],[5, 233, 577, 1597, 1733, 4421, 9521]⟩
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
  ⟨18836,15733,true,[2, 13, 17, 137, 233, 421, 829, 1637, 2897, 8693],[3, 67, 1109, 1597, 3323, 3571, 9419]⟩,
  ⟨18905,27261,true,[2, 137, 139, 461, 691, 829, 18077],[5, 37, 113, 397, 761]⟩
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

private def word18485 : Nat := 12423144059799156359803497020930967558536470452757859152731382810032209929
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18485 : WiderH2Route.verifyBlock 18485 32 word18485 = true := by decide +kernel
private theorem marked18485 : WiderH2VerifiedChunk.markerOK 18485 32 word18485 residualPacket.indices = true := by decide +kernel
private theorem interval18485 : Claim 18485 18516 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18485 marked18485
    residualPacket.sound (n-18485) (by omega)
  have hn : 18485+(n-18485)=n := by omega
  simpa only [hn] using h

private def word18517 : Nat := 3636171771554558404376716096718185695004358147240767099339559260300020942596
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18517 : WiderH2Route.verifyBlock 18517 32 word18517 = true := by decide +kernel
private theorem marked18517 : WiderH2VerifiedChunk.markerOK 18517 32 word18517 residualPacket.indices = true := by decide +kernel
private theorem interval18517 : Claim 18517 18548 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18517 marked18517
    residualPacket.sound (n-18517) (by omega)
  have hn : 18517+(n-18517)=n := by omega
  simpa only [hn] using h

private def word18549 : Nat := 7129665736335673260780404722872851875110851426269752280224028844093407232
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18549 : WiderH2Route.verifyBlock 18549 32 word18549 = true := by decide +kernel
private theorem marked18549 : WiderH2VerifiedChunk.markerOK 18549 32 word18549 residualPacket.indices = true := by decide +kernel
private theorem interval18549 : Claim 18549 18580 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18549 marked18549
    residualPacket.sound (n-18549) (by omega)
  have hn : 18549+(n-18549)=n := by omega
  simpa only [hn] using h

private def word18581 : Nat := 1766847700354576088817374620189935304698799108007905996719938733450264583
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18581 : WiderH2Route.verifyBlock 18581 32 word18581 = true := by decide +kernel
private theorem marked18581 : WiderH2VerifiedChunk.markerOK 18581 32 word18581 residualPacket.indices = true := by decide +kernel
private theorem interval18581 : Claim 18581 18612 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18581 marked18581
    residualPacket.sound (n-18581) (by omega)
  have hn : 18581+(n-18581)=n := by omega
  simpa only [hn] using h

private def word18613 : Nat := 21283439984962417169027531121194314946000613650560124091187530963406129464580
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18613 : WiderH2Route.verifyBlock 18613 32 word18613 = true := by decide +kernel
private theorem marked18613 : WiderH2VerifiedChunk.markerOK 18613 32 word18613 residualPacket.indices = true := by decide +kernel
private theorem interval18613 : Claim 18613 18644 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18613 marked18613
    residualPacket.sound (n-18613) (by omega)
  have hn : 18613+(n-18613)=n := by omega
  simpa only [hn] using h

private def word18645 : Nat := 34616571931997806983763363098946835570671988996997164693015913616703488
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18645 : WiderH2Route.verifyBlock 18645 32 word18645 = true := by decide +kernel
private theorem marked18645 : WiderH2VerifiedChunk.markerOK 18645 32 word18645 residualPacket.indices = true := by decide +kernel
private theorem interval18645 : Claim 18645 18676 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18645 marked18645
    residualPacket.sound (n-18645) (by omega)
  have hn : 18645+(n-18645)=n := by omega
  simpa only [hn] using h

private def word18677 : Nat := 1766847699531811256527986653575805590976745799490938226217368234745987079
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18677 : WiderH2Route.verifyBlock 18677 32 word18677 = true := by decide +kernel
private theorem marked18677 : WiderH2VerifiedChunk.markerOK 18677 32 word18677 residualPacket.indices = true := by decide +kernel
private theorem interval18677 : Claim 18677 18708 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18677 marked18677
    residualPacket.sound (n-18677) (by omega)
  have hn : 18677+(n-18677)=n := by omega
  simpa only [hn] using h

private def word18709 : Nat := 12368118173086634036374180658761261424044572622284260368341729412103801608
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18709 : WiderH2Route.verifyBlock 18709 32 word18709 = true := by decide +kernel
private theorem marked18709 : WiderH2VerifiedChunk.markerOK 18709 32 word18709 residualPacket.indices = true := by decide +kernel
private theorem interval18709 : Claim 18709 18740 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18709 marked18709
    residualPacket.sound (n-18709) (by omega)
  have hn : 18709+(n-18709)=n := by omega
  simpa only [hn] using h

private def word18741 : Nat := 55429650765465828562350683213281540985799195641638314260413055225626624
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18741 : WiderH2Route.verifyBlock 18741 32 word18741 = true := by decide +kernel
private theorem marked18741 : WiderH2VerifiedChunk.markerOK 18741 32 word18741 residualPacket.indices = true := by decide +kernel
private theorem interval18741 : Claim 18741 18772 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18741 marked18741
    residualPacket.sound (n-18741) (by omega)
  have hn : 18741+(n-18741)=n := by omega
  simpa only [hn] using h

private def word18773 : Nat := 1766847066835308965948829328326610477117757485853477886159919897396117509
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18773 : WiderH2Route.verifyBlock 18773 32 word18773 = true := by decide +kernel
private theorem marked18773 : WiderH2VerifiedChunk.markerOK 18773 32 word18773 residualPacket.indices = true := by decide +kernel
private theorem interval18773 : Claim 18773 18804 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18773 marked18773
    residualPacket.sound (n-18773) (by omega)
  have hn : 18773+(n-18773)=n := by omega
  simpa only [hn] using h

private def word18805 : Nat := 115350377659842881232740542561812571778215326435012234697576841540663960143616
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18805 : WiderH2Route.verifyBlock 18805 32 word18805 = true := by decide +kernel
private theorem marked18805 : WiderH2VerifiedChunk.markerOK 18805 32 word18805 residualPacket.indices = true := by decide +kernel
private theorem interval18805 : Claim 18805 18836 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18805 marked18805
    residualPacket.sound (n-18805) (by omega)
  have hn : 18805+(n-18805)=n := by omega
  simpa only [hn] using h

private def word18837 : Nat := 48312224838910086512821831215406088223018422936378312058647931667939328
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18837 : WiderH2Route.verifyBlock 18837 32 word18837 = true := by decide +kernel
private theorem marked18837 : WiderH2VerifiedChunk.markerOK 18837 32 word18837 residualPacket.indices = true := by decide +kernel
private theorem interval18837 : Claim 18837 18868 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18837 marked18837
    residualPacket.sound (n-18837) (by omega)
  have hn : 18837+(n-18837)=n := by omega
  simpa only [hn] using h

private def word18869 : Nat := 1766847699943199949488201388914864023635496851825206310298562337083686913
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18869 : WiderH2Route.verifyBlock 18869 32 word18869 = true := by decide +kernel
private theorem marked18869 : WiderH2VerifiedChunk.markerOK 18869 32 word18869 residualPacket.indices = true := by decide +kernel
private theorem interval18869 : Claim 18869 18900 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18869 marked18869
    residualPacket.sound (n-18869) (by omega)
  have hn : 18869+(n-18869)=n := by omega
  simpa only [hn] using h

private def word18901 : Nat := 2728011894979428825150977935759491459555292187267445569026470908360162281220
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18901 : WiderH2Route.verifyBlock 18901 32 word18901 = true := by decide +kernel
private theorem marked18901 : WiderH2VerifiedChunk.markerOK 18901 32 word18901 residualPacket.indices = true := by decide +kernel
private theorem interval18901 : Claim 18901 18932 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18901 marked18901
    residualPacket.sound (n-18901) (by omega)
  have hn : 18901+(n-18901)=n := by omega
  simpa only [hn] using h

private def word18933 : Nat := 48420064625578836287353393794667621011075882942624080012343068355266560
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18933 : WiderH2Route.verifyBlock 18933 32 word18933 = true := by decide +kernel
private theorem marked18933 : WiderH2VerifiedChunk.markerOK 18933 32 word18933 residualPacket.indices = true := by decide +kernel
private theorem interval18933 : Claim 18933 18964 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18933 marked18933
    residualPacket.sound (n-18933) (by omega)
  have hn : 18933+(n-18933)=n := by omega
  simpa only [hn] using h

private def word18965 : Nat := 12409340569573832068209688283600553867148841838819091670223393120496320527
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18965 : WiderH2Route.verifyBlock 18965 32 word18965 = true := by decide +kernel
private theorem marked18965 : WiderH2VerifiedChunk.markerOK 18965 32 word18965 residualPacket.indices = true := by decide +kernel
private theorem interval18965 : Claim 18965 18996 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18965 marked18965
    residualPacket.sound (n-18965) (by omega)
  have hn : 18965+(n-18965)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 18485 18996 := (glue (glue (glue (glue interval18485 interval18517) (glue interval18549 interval18581)) (glue (glue interval18613 interval18645) (glue interval18677 interval18709))) (glue (glue (glue interval18741 interval18773) (glue interval18805 interval18837)) (glue (glue interval18869 interval18901) (glue interval18933 interval18965))))

#print axioms covered
end WiderH2Segment18485
