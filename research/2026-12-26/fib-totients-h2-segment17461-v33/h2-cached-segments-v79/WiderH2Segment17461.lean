import WiderH2AdaptiveDevCore

namespace WiderH2Segment17461
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨17569,25361,true,[5, 11, 13, 29, 71, 911, 5021, 15061],[]⟩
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
  ⟨17645,93585,true,[2, 919, 1039, 1597, 3469, 3571, 6229, 78889],[5, 7057]⟩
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
  ⟨17744,20713,true,[2, 5, 13, 61, 233, 337, 421, 1013, 6761, 10141],[3, 7, 47, 13309]⟩,
  ⟨17919,4941,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 127, 223, 281, 449, 641, 911, 1087, 1601, 2161, 2207, 2687, 2689, 3041, 3583, 4481],[2, 17, 89, 197, 3257]⟩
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

private def word17461 : Nat := 4540796983440408881730615425006934229859869771882009203550236829685513455364
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17461 : WiderH2Route.verifyBlock 17461 32 word17461 = true := by decide +kernel
private theorem marked17461 : WiderH2VerifiedChunk.markerOK 17461 32 word17461 residualPacket.indices = true := by decide +kernel
private theorem interval17461 : Claim 17461 17492 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17461 marked17461
    residualPacket.sound (n-17461) (by omega)
  have hn : 17461+(n-17461)=n := by omega
  simpa only [hn] using h

private def word17493 : Nat := 48420064625578836095782682176608208863588254574150687436046482431608320
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17493 : WiderH2Route.verifyBlock 17493 32 word17493 = true := by decide +kernel
private theorem marked17493 : WiderH2VerifiedChunk.markerOK 17493 32 word17493 residualPacket.indices = true := by decide +kernel
private theorem interval17493 : Claim 17493 17524 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17493 marked17493
    residualPacket.sound (n-17493) (by omega)
  have hn : 17493+(n-17493)=n := by omega
  simpa only [hn] using h

private def word17525 : Nat := 1808257967810685917613720820074533623031679929135263055993646060224839699
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17525 : WiderH2Route.verifyBlock 17525 32 word17525 = true := by decide +kernel
private theorem marked17525 : WiderH2VerifiedChunk.markerOK 17525 32 word17525 residualPacket.indices = true := by decide +kernel
private theorem interval17525 : Claim 17525 17556 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17525 marked17525
    residualPacket.sound (n-17525) (by omega)
  have hn : 17525+(n-17525)=n := by omega
  simpa only [hn] using h

private def word17557 : Nat := 3636171501955091732870318150070023359573802422190593521685636313966533019396
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17557 : WiderH2Route.verifyBlock 17557 32 word17557 = true := by decide +kernel
private theorem marked17557 : WiderH2VerifiedChunk.markerOK 17557 32 word17557 residualPacket.indices = true := by decide +kernel
private theorem interval17557 : Claim 17557 17588 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17557 marked17557
    residualPacket.sound (n-17557) (by omega)
  have hn : 17557+(n-17557)=n := by omega
  simpa only [hn] using h

private def word17589 : Nat := 7115808323748757783173431483322034478419606003178940915415907474954321920
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17589 : WiderH2Route.verifyBlock 17589 32 word17589 = true := by decide +kernel
private theorem marked17589 : WiderH2VerifiedChunk.markerOK 17589 32 word17589 residualPacket.indices = true := by decide +kernel
private theorem interval17589 : Claim 17589 17620 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17589 marked17589
    residualPacket.sound (n-17589) (by omega)
  have hn : 17589+(n-17589)=n := by omega
  simpa only [hn] using h

private def word17621 : Nat := 1766847702824377091826088806889944233589207068887719916313003397976096775
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17621 : WiderH2Route.verifyBlock 17621 32 word17621 = true := by decide +kernel
private theorem marked17621 : WiderH2VerifiedChunk.markerOK 17621 32 word17621 residualPacket.indices = true := by decide +kernel
private theorem interval17621 : Claim 17621 17652 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17621 marked17621
    residualPacket.sound (n-17621) (by omega)
  have hn : 17621+(n-17621)=n := by omega
  simpa only [hn] using h

private def word17653 : Nat := 4088484296634097080237300295355871177376691561591679801983116250109425223430
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17653 : WiderH2Route.verifyBlock 17653 32 word17653 = true := by decide +kernel
private theorem marked17653 : WiderH2VerifiedChunk.markerOK 17653 32 word17653 residualPacket.indices = true := by decide +kernel
private theorem interval17653 : Claim 17653 17684 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17653 marked17653
    residualPacket.sound (n-17653) (by omega)
  have hn : 17653+(n-17653)=n := by omega
  simpa only [hn] using h

private def word17685 : Nat := 34616571931997712352175406553682144091641794172669685072440843990794240
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17685 : WiderH2Route.verifyBlock 17685 32 word17685 = true := by decide +kernel
private theorem marked17685 : WiderH2VerifiedChunk.markerOK 17685 32 word17685 residualPacket.indices = true := by decide +kernel
private theorem interval17685 : Claim 17685 17716 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17685 marked17685
    residualPacket.sound (n-17685) (by omega)
  have hn : 17685+(n-17685)=n := by omega
  simpa only [hn] using h

private def word17717 : Nat := 1766873923115189005737266725475535390516313874086805107566578889772040201
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17717 : WiderH2Route.verifyBlock 17717 32 word17717 = true := by decide +kernel
private theorem marked17717 : WiderH2VerifiedChunk.markerOK 17717 32 word17717 residualPacket.indices = true := by decide +kernel
private theorem interval17717 : Claim 17717 17748 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17717 marked17717
    residualPacket.sound (n-17717) (by omega)
  have hn : 17717+(n-17717)=n := by omega
  simpa only [hn] using h

private def word17749 : Nat := 8834424043526651501119067676724340127922515017570326169005542764234147848
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17749 : WiderH2Route.verifyBlock 17749 32 word17749 = true := by decide +kernel
private theorem marked17749 : WiderH2VerifiedChunk.markerOK 17749 32 word17749 residualPacket.indices = true := by decide +kernel
private theorem interval17749 : Claim 17749 17780 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17749 marked17749
    residualPacket.sound (n-17749) (by omega)
  have hn : 17749+(n-17749)=n := by omega
  simpa only [hn] using h

private def word17781 : Nat := 69233143452619252808479598802070632523193137357713200780298157509640192
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17781 : WiderH2Route.verifyBlock 17781 32 word17781 = true := by decide +kernel
private theorem marked17781 : WiderH2VerifiedChunk.markerOK 17781 32 word17781 residualPacket.indices = true := by decide +kernel
private theorem interval17781 : Claim 17781 17812 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17781 marked17781
    residualPacket.sound (n-17781) (by omega)
  have hn : 17781+(n-17781)=n := by omega
  simpa only [hn] using h

private def word17813 : Nat := 1794454052222471221098568351775718586908103099328048194557844258137047047
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17813 : WiderH2Route.verifyBlock 17813 32 word17813 = true := by decide +kernel
private theorem marked17813 : WiderH2VerifiedChunk.markerOK 17813 32 word17813 residualPacket.indices = true := by decide +kernel
private theorem interval17813 : Claim 17813 17844 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17813 marked17813
    residualPacket.sound (n-17813) (by omega)
  have hn : 17813+(n-17813)=n := by omega
  simpa only [hn] using h

private def word17845 : Nat := 2724478362607977310329090181417898881573407682114363426086320626434855405312
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17845 : WiderH2Route.verifyBlock 17845 32 word17845 = true := by decide +kernel
private theorem marked17845 : WiderH2VerifiedChunk.markerOK 17845 32 word17845 residualPacket.indices = true := by decide +kernel
private theorem interval17845 : Claim 17845 17876 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17845 marked17845
    residualPacket.sound (n-17845) (by omega)
  have hn : 17845+(n-17845)=n := by omega
  simpa only [hn] using h

private def word17877 : Nat := 62223557319159816646870011000308217650615189458409265905641468266086400
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17877 : WiderH2Route.verifyBlock 17877 32 word17877 = true := by decide +kernel
private theorem marked17877 : WiderH2VerifiedChunk.markerOK 17877 32 word17877 residualPacket.indices = true := by decide +kernel
private theorem interval17877 : Claim 17877 17908 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17877 marked17877
    residualPacket.sound (n-17877) (by omega)
  have hn : 17877+(n-17877)=n := by omega
  simpa only [hn] using h

private def word17909 : Nat := 1766847715575480689835439727187578613201086988481623116882671068515074049
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17909 : WiderH2Route.verifyBlock 17909 32 word17909 = true := by decide +kernel
private theorem marked17909 : WiderH2VerifiedChunk.markerOK 17909 32 word17909 residualPacket.indices = true := by decide +kernel
private theorem interval17909 : Claim 17909 17940 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17909 marked17909
    residualPacket.sound (n-17909) (by omega)
  have hn : 17909+(n-17909)=n := by omega
  simpa only [hn] using h

private def word17941 : Nat := 3636171286275518370556792851141440779671412910901165909435373161538832828164
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17941 : WiderH2Route.verifyBlock 17941 32 word17941 = true := by decide +kernel
private theorem marked17941 : WiderH2VerifiedChunk.markerOK 17941 32 word17941 residualPacket.indices = true := by decide +kernel
private theorem interval17941 : Claim 17941 17972 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17941 marked17941
    residualPacket.sound (n-17941) (by omega)
  have hn : 17941+(n-17941)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 17461 17972 := (glue (glue (glue (glue interval17461 interval17493) (glue interval17525 interval17557)) (glue (glue interval17589 interval17621) (glue interval17653 interval17685))) (glue (glue (glue interval17717 interval17749) (glue interval17781 interval17813)) (glue (glue interval17845 interval17877) (glue interval17909 interval17941))))

#print axioms covered
end WiderH2Segment17461
