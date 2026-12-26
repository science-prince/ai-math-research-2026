import WiderH2AdaptiveDevCore

namespace WiderH2V38Part01
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList20045 : List Row := [⟨20045,31785,true,[2, 79, 233, 521, 859, 5653, 26729],[5, 37, 113, 761, 8017, 21101, 29641]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20045 : rowList20045.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20045 : rowList20045.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20045 : rowList20045.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20045 : rowList20045.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20045 : rowList20045.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20045 : Packet :=
  ⟨rowList20045.map Row.n, allCertified rowList20045 bound20045 prime20045 small20045 wheel20045 gap20045⟩

private def rowList20089 : List Row := [⟨20089,53589,true,[5, 11, 13, 29, 71, 97, 491, 821, 911, 1231, 1471, 2789, 4019, 5741, 24109],[40177]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20089 : rowList20089.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20089 : rowList20089.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20089 : rowList20089.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20089 : rowList20089.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20089 : rowList20089.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20089 : Packet :=
  ⟨rowList20089.map Row.n, allCertified rowList20089 bound20089 prime20089 small20089 wheel20089 gap20089⟩

private def rowList20215 : List Row := [⟨20215,101853,false,[5, 233],[3, 7, 13, 29, 37, 113, 281, 1063, 2129, 2887, 3457, 9349, 14503, 42293, 60649]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20215 : rowList20215.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20215 : rowList20215.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20215 : rowList20215.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20215 : rowList20215.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20215 : rowList20215.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20215 : Packet :=
  ⟨rowList20215.map Row.n, allCertified rowList20215 bound20215 prime20215 small20215 wheel20215 gap20215⟩

private def rowList20348 : List Row := [⟨20348,80853,true,[2, 13, 17, 37, 113, 421, 797, 1429, 1597, 2393, 3457, 5813, 6841, 40697, 42293, 54833],[3, 20347]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound20348 : rowList20348.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime20348 : rowList20348.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small20348 : rowList20348.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel20348 : rowList20348.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap20348 : rowList20348.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket20348 : Packet :=
  ⟨rowList20348.map Row.n, allCertified rowList20348 bound20348 prime20348 small20348 wheel20348 gap20348⟩

private def residualPacket : Packet := (unite (unite rowPacket20045 rowPacket20089) (unite rowPacket20215 rowPacket20348))

private def word20021 : Nat := 1766847067659617965840556535071839766451911511726356778170548316627730439
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20021 : WiderH2Route.verifyBlock 20021 32 word20021 = true := by decide +kernel
private theorem marked20021 : WiderH2VerifiedChunk.markerOK 20021 32 word20021 residualPacket.indices = true := by decide +kernel
private theorem interval20021 : Claim 20021 20052 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20021 marked20021
    residualPacket.sound (x-20021) (by omega)
  have hn : 20021+(x-20021)=x := by omega
  simpa only [hn] using h

private def word20053 : Nat := 4989576299656263547308507294181265510678411466728515055668706226928158246148
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20053 : WiderH2Route.verifyBlock 20053 32 word20053 = true := by decide +kernel
private theorem marked20053 : WiderH2VerifiedChunk.markerOK 20053 32 word20053 residualPacket.indices = true := by decide +kernel
private theorem interval20053 : Claim 20053 20084 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20053 marked20053
    residualPacket.sound (x-20053) (by omega)
  have hn : 20053+(x-20053)=x := by omega
  simpa only [hn] using h

private def word20085 : Nat := 34616571931997709287172632898183666082321967797170233043075743046762496
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20085 : WiderH2Route.verifyBlock 20085 32 word20085 = true := by decide +kernel
private theorem marked20085 : WiderH2VerifiedChunk.markerOK 20085 32 word20085 residualPacket.indices = true := by decide +kernel
private theorem interval20085 : Claim 20085 20116 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20085 marked20085
    residualPacket.sound (x-20085) (by omega)
  have hn : 20085+(x-20085)=x := by omega
  simpa only [hn] using h

private def word20117 : Nat := 1766848121603730209417336466325400914294271226568469943041539694311964679
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20117 : WiderH2Route.verifyBlock 20117 32 word20117 = true := by decide +kernel
private theorem marked20117 : WiderH2VerifiedChunk.markerOK 20117 32 word20117 residualPacket.indices = true := by decide +kernel
private theorem interval20117 : Claim 20117 20148 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20117 marked20117
    residualPacket.sound (x-20117) (by omega)
  have hn : 20117+(x-20117)=x := by omega
  simpa only [hn] using h

private def word20149 : Nat := 2726245209672684976830522612573401735984157826119493227715515910563995847182
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20149 : WiderH2Route.verifyBlock 20149 32 word20149 = true := by decide +kernel
private theorem marked20149 : WiderH2VerifiedChunk.markerOK 20149 32 word20149 residualPacket.indices = true := by decide +kernel
private theorem interval20149 : Claim 20149 20180 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20149 marked20149
    residualPacket.sound (x-20149) (by omega)
  have hn : 20149+(x-20149)=x := by omega
  simpa only [hn] using h

private def word20181 : Nat := 55429650765465828562350683079477069794656021614049159604597822838603776
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20181 : WiderH2Route.verifyBlock 20181 32 word20181 = true := by decide +kernel
private theorem marked20181 : WiderH2VerifiedChunk.markerOK 20181 32 word20181 residualPacket.indices = true := by decide +kernel
private theorem interval20181 : Claim 20181 20212 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20181 marked20181
    residualPacket.sound (x-20181) (by omega)
  have hn : 20181+(x-20181)=x := by omega
  simpa only [hn] using h

private def word20213 : Nat := 1766847065189816962831094059533168968813267342818169544753749714576277511
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20213 : WiderH2Route.verifyBlock 20213 32 word20213 = true := by decide +kernel
private theorem marked20213 : WiderH2VerifiedChunk.markerOK 20213 32 word20213 residualPacket.indices = true := by decide +kernel
private theorem interval20213 : Claim 20213 20244 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20213 marked20213
    residualPacket.sound (x-20213) (by omega)
  have hn : 20213+(x-20213)=x := by omega
  simpa only [hn] using h

private def word20245 : Nat := 3629104113696805793753185281639999698191765317495729627773663691129999329536
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20245 : WiderH2Route.verifyBlock 20245 32 word20245 = true := by decide +kernel
private theorem marked20245 : WiderH2VerifiedChunk.markerOK 20245 32 word20245 residualPacket.indices = true := by decide +kernel
private theorem interval20245 : Claim 20245 20276 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20245 marked20245
    residualPacket.sound (x-20245) (by omega)
  have hn : 20245+(x-20245)=x := by omega
  simpa only [hn] using h

private def word20277 : Nat := 48312224845337838689857792317573936592383073346467087140290955590043136
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20277 : WiderH2Route.verifyBlock 20277 32 word20277 = true := by decide +kernel
private theorem marked20277 : WiderH2VerifiedChunk.markerOK 20277 32 word20277 residualPacket.indices = true := by decide +kernel
private theorem interval20277 : Claim 20277 20308 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20277 marked20277
    residualPacket.sound (x-20277) (by omega)
  have hn : 20277+(x-20277)=x := by omega
  simpa only [hn] using h

private def word20309 : Nat := 1794454685330349650435220850844032537966411566387489672920218863540174849
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20309 : WiderH2Route.verifyBlock 20309 32 word20309 = true := by decide +kernel
private theorem marked20309 : WiderH2VerifiedChunk.markerOK 20309 32 word20309 residualPacket.indices = true := by decide +kernel
private theorem interval20309 : Claim 20309 20340 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20309 marked20309
    residualPacket.sound (x-20309) (by omega)
  have hn : 20309+(x-20309)=x := by omega
  simpa only [hn] using h

private def word20341 : Nat := 2735079283238542362469313370629111878356675626730424779065240679407398684934
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20341 : WiderH2Route.verifyBlock 20341 32 word20341 = true := by decide +kernel
private theorem marked20341 : WiderH2VerifiedChunk.markerOK 20341 32 word20341 residualPacket.indices = true := by decide +kernel
private theorem interval20341 : Claim 20341 20372 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20341 marked20341
    residualPacket.sound (x-20341) (by omega)
  have hn : 20341+(x-20341)=x := by omega
  simpa only [hn] using h

private def word20373 : Nat := 48420064625578885135648758806195354669710978604597163299168775577863680
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20373 : WiderH2Route.verifyBlock 20373 32 word20373 = true := by decide +kernel
private theorem marked20373 : WiderH2VerifiedChunk.markerOK 20373 32 word20373 residualPacket.indices = true := by decide +kernel
private theorem interval20373 : Claim 20373 20404 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20373 marked20373
    residualPacket.sound (x-20373) (by omega)
  have hn : 20373+(x-20373)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 20021 20404 := (glue (glue (glue interval20021 (glue interval20053 interval20085)) (glue interval20117 (glue interval20149 interval20181))) (glue (glue interval20213 (glue interval20245 interval20277)) (glue interval20309 (glue interval20341 interval20373))))

#print axioms covered
end WiderH2V38Part01
