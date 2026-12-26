import WiderH2AdaptiveDevCore

namespace WiderH2Segment18997
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨19124,78189,true,[2, 5, 17, 61, 1597, 3001, 3061, 8501, 9001, 9521],[3, 13, 29, 281]⟩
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
  ⟨19135,9985,true,[3, 7, 47, 103, 139, 233, 367, 461, 521, 599, 1087, 2207, 3329, 4481, 4783, 4969, 7489],[5, 1069]⟩,
  ⟨19244,29801,false,[3, 67, 1597, 1699, 3571, 10753],[2, 5, 61]⟩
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
  ⟨19304,26569,true,[2, 5, 17, 53, 61, 89, 109, 197, 233, 593, 661, 857, 2341, 4157, 8581, 19801, 25741],[3, 7, 37, 113, 509, 1523, 5081, 9349]⟩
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
  ⟨19375,121741,true,[3, 7, 13, 29, 47, 281, 2767, 9689, 14503, 29063, 78889],[5, 557, 2417, 3001, 21701, 102301]⟩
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

private def rows4 : List Row := [
  ⟨19424,35413,true,[2, 5, 13, 61, 73, 149, 421, 701, 1553, 2221, 3001, 3109, 3701, 4201, 33301],[3, 7, 47, 1213, 2207, 19423]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds4 : rows4.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes4 : rows4.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri4 : rows4.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel4 : rows4.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap4 : rows4.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet4 : Packet :=
  ⟨rows4.map Row.n, allCertified rows4 bounds4 primes4 copri4 wheel4 gap4⟩

private def residualPacket : Packet := (unite (unite packet0 packet1) (unite packet2 (unite packet3 packet4)))

private def word18997 : Nat := 2738613139127779159140725675213687538219434727297824215924257663960327129862
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18997 : WiderH2Route.verifyBlock 18997 32 word18997 = true := by decide +kernel
private theorem marked18997 : WiderH2VerifiedChunk.markerOK 18997 32 word18997 residualPacket.indices = true := by decide +kernel
private theorem interval18997 : Claim 18997 19028 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18997 marked18997
    residualPacket.sound (n-18997) (by omega)
  have hn : 18997+(n-18997)=n := by omega
  simpa only [hn] using h

private def word19029 : Nat := 7115808323748757832309069762245393018739985068619586242101137133942145024
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19029 : WiderH2Route.verifyBlock 19029 32 word19029 = true := by decide +kernel
private theorem marked19029 : WiderH2VerifiedChunk.markerOK 19029 32 word19029 residualPacket.indices = true := by decide +kernel
private theorem interval19029 : Claim 19029 19060 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19029 marked19029
    residualPacket.sound (n-19029) (by omega)
  have hn : 19029+(n-19029)=n := by omega
  simpa only [hn] using h

private def word19061 : Nat := 1766847910979178257240698543262775503540644168344952431877076146576883719
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19061 : WiderH2Route.verifyBlock 19061 32 word19061 = true := by decide +kernel
private theorem marked19061 : WiderH2VerifiedChunk.markerOK 19061 32 word19061 residualPacket.indices = true := by decide +kernel
private theorem interval19061 : Claim 19061 19092 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19061 marked19061
    residualPacket.sound (n-19061) (by omega)
  have hn : 19061+(n-19061)=n := by omega
  simpa only [hn] using h

private def word19093 : Nat := 115362745589297157445923607386071237961320084723658224687440426696732722595076
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19093 : WiderH2Route.verifyBlock 19093 32 word19093 = true := by decide +kernel
private theorem marked19093 : WiderH2VerifiedChunk.markerOK 19093 32 word19093 residualPacket.indices = true := by decide +kernel
private theorem interval19093 : Claim 19093 19124 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19093 marked19093
    residualPacket.sound (n-19093) (by omega)
  have hn : 19093+(n-19093)=n := by omega
  simpa only [hn] using h

private def word19125 : Nat := 34616571931997708904047286090696234659097152065613979379459668683325440
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19125 : WiderH2Route.verifyBlock 19125 32 word19125 = true := by decide +kernel
private theorem marked19125 : WiderH2VerifiedChunk.markerOK 19125 32 word19125 residualPacket.indices = true := by decide +kernel
private theorem interval19125 : Claim 19125 19156 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19125 marked19125
    residualPacket.sound (n-19125) (by omega)
  have hn : 19125+(n-19125)=n := by omega
  simpa only [hn] using h

private def word19157 : Nat := 1808258389059890255027571605663007704959063741458309777999775863927144455
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19157 : WiderH2Route.verifyBlock 19157 32 word19157 = true := by decide +kernel
private theorem marked19157 : WiderH2VerifiedChunk.markerOK 19157 32 word19157 residualPacket.indices = true := by decide +kernel
private theorem interval19157 : Claim 19157 19188 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19157 marked19157
    residualPacket.sound (n-19157) (by omega)
  have hn : 19157+(n-19157)=n := by omega
  simpa only [hn] using h

private def word19189 : Nat := 12368118173083420160285662666702993317700415112166041493989599202764916746
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19189 : WiderH2Route.verifyBlock 19189 32 word19189 = true := by decide +kernel
private theorem marked19189 : WiderH2VerifiedChunk.markerOK 19189 32 word19189 residualPacket.indices = true := by decide +kernel
private theorem interval19189 : Claim 19189 19220 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19189 marked19189
    residualPacket.sound (n-19189) (by omega)
  have hn : 19189+(n-19189)=n := by omega
  simpa only [hn] using h

private def word19221 : Nat := 55672290285476216031389591745570637629783676315384945181693126864076800
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19221 : WiderH2Route.verifyBlock 19221 32 word19221 = true := by decide +kernel
private theorem marked19221 : WiderH2VerifiedChunk.markerOK 19221 32 word19221 residualPacket.indices = true := by decide +kernel
private theorem interval19221 : Claim 19221 19252 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19221 marked19221
    residualPacket.sound (n-19221) (by omega)
  have hn : 19221+(n-19221)=n := by omega
  simpa only [hn] using h

private def word19253 : Nat := 1766847066835271303338417008242027465044847196618947919882712680403435527
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19253 : WiderH2Route.verifyBlock 19253 32 word19253 = true := by decide +kernel
private theorem marked19253 : WiderH2VerifiedChunk.markerOK 19253 32 word19253 residualPacket.indices = true := by decide +kernel
private theorem interval19253 : Claim 19253 19284 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19253 marked19253
    residualPacket.sound (n-19253) (by omega)
  have hn : 19253+(n-19253)=n := by omega
  simpa only [hn] using h

private def word19285 : Nat := 2724478362609556930426596770280339933735701763139261578982195347784455948032
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19285 : WiderH2Route.verifyBlock 19285 32 word19285 = true := by decide +kernel
private theorem marked19285 : WiderH2VerifiedChunk.markerOK 19285 32 word19285 residualPacket.indices = true := by decide +kernel
private theorem interval19285 : Claim 19285 19316 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19285 marked19285
    residualPacket.sound (n-19285) (by omega)
  have hn : 19285+(n-19285)=n := by omega
  simpa only [hn] using h

private def word19317 : Nat := 7115700483952447551965583757312585459070865979253263185454832461388251136
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19317 : WiderH2Route.verifyBlock 19317 32 word19317 = true := by decide +kernel
private theorem marked19317 : WiderH2VerifiedChunk.markerOK 19317 32 word19317 residualPacket.indices = true := by decide +kernel
private theorem interval19317 : Claim 19317 19348 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19317 marked19317
    residualPacket.sound (n-19317) (by omega)
  have hn : 19317+(n-19317)=n := by omega
  simpa only [hn] using h

private def word19349 : Nat := 1766847590928510472754079110945039976711727212498229260940042124040798209
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19349 : WiderH2Route.verifyBlock 19349 32 word19349 = true := by decide +kernel
private theorem marked19349 : WiderH2VerifiedChunk.markerOK 19349 32 word19349 residualPacket.indices = true := by decide +kernel
private theorem interval19349 : Claim 19349 19380 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19349 marked19349
    residualPacket.sound (n-19349) (by omega)
  have hn : 19349+(n-19349)=n := by omega
  simpa only [hn] using h

private def word19381 : Nat := 3632637592145964815773714774120550628734904501650418128895103010763112974084
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19381 : WiderH2Route.verifyBlock 19381 32 word19381 = true := by decide +kernel
private theorem marked19381 : WiderH2VerifiedChunk.markerOK 19381 32 word19381 residualPacket.indices = true := by decide +kernel
private theorem interval19381 : Claim 19381 19412 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19381 marked19381
    residualPacket.sound (n-19381) (by omega)
  have hn : 19381+(n-19381)=n := by omega
  simpa only [hn] using h

private def word19413 : Nat := 48420064635220513401202700548476564010629150157100300791065166766736896
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19413 : WiderH2Route.verifyBlock 19413 32 word19413 = true := by decide +kernel
private theorem marked19413 : WiderH2VerifiedChunk.markerOK 19413 32 word19413 residualPacket.indices = true := by decide +kernel
private theorem interval19413 : Claim 19413 19444 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19413 marked19413
    residualPacket.sound (n-19413) (by omega)
  have hn : 19413+(n-19413)=n := by omega
  simpa only [hn] using h

private def word19445 : Nat := 1808258178435269254728094215910588990372544566925453857091868568947589129
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19445 : WiderH2Route.verifyBlock 19445 32 word19445 = true := by decide +kernel
private theorem marked19445 : WiderH2VerifiedChunk.markerOK 19445 32 word19445 residualPacket.indices = true := by decide +kernel
private theorem interval19445 : Claim 19445 19476 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19445 marked19445
    residualPacket.sound (n-19445) (by omega)
  have hn : 19445+(n-19445)=n := by omega
  simpa only [hn] using h

private def word19477 : Nat := 3636171690674721629355090198059255624119524228229943971945259764020511377156
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19477 : WiderH2Route.verifyBlock 19477 32 word19477 = true := by decide +kernel
private theorem marked19477 : WiderH2VerifiedChunk.markerOK 19477 32 word19477 residualPacket.indices = true := by decide +kernel
private theorem interval19477 : Claim 19477 19508 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19477 marked19477
    residualPacket.sound (n-19477) (by omega)
  have hn : 19477+(n-19477)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 18997 19508 := (glue (glue (glue (glue interval18997 interval19029) (glue interval19061 interval19093)) (glue (glue interval19125 interval19157) (glue interval19189 interval19221))) (glue (glue (glue interval19253 interval19285) (glue interval19317 interval19349)) (glue (glue interval19381 interval19413) (glue interval19445 interval19477))))

#print axioms covered
end WiderH2Segment18997
