import WiderH2AdaptiveDevCore
import WiderRankWheel18151V5

namespace WiderH2Segment17973V34Mixed
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨17989,25861,true,[5, 11, 13, 29, 71, 911, 5653],[]⟩,
  ⟨18290,31149,true,[2, 13, 233, 269, 421, 937],[5, 11, 311, 353, 557, 709, 1181, 2417, 3659, 8969, 10973, 12391, 21701]⟩,
  ⟨18326,14241,false,[13, 29, 89, 97, 199, 239, 373, 1597, 1871, 2617, 3571, 6469, 7853, 10711],[2, 2789]⟩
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
  ⟨18332,56513,true,[2, 13, 17, 53, 109, 193, 389, 421, 4073, 5237, 38933],[3]⟩,
  ⟨18409,26801,true,[5, 11, 13, 29, 71, 911, 1579, 4733, 5261],[2789]⟩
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
  ⟨18425,148833,true,[2, 73, 149, 499, 2221, 4441, 146521, 147409],[5, 89, 269, 661, 3001, 6701, 116849]⟩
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

private def known18151 : Packet :=
  ⟨[18151], by
    intro n h
    have hn : n = 18151 := List.mem_singleton.mp h
    subst n
    exact WiderRankWheel18151V5.comparison⟩

private def residualPacket : Packet := unite known18151 (unite packet0 (unite packet1 packet2))

private def word17973 : Nat := 48420064625578885135648758805582506126764674037141858228598995582780928
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked17973 : WiderH2Route.verifyBlock 17973 32 word17973 = true := by decide +kernel
private theorem marked17973 : WiderH2VerifiedChunk.markerOK 17973 32 word17973 residualPacket.indices = true := by decide +kernel
private theorem interval17973 : Claim 17973 18004 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked17973 marked17973
    residualPacket.sound (n-17973) (by omega)
  have hn : 17973+(n-17973)=n := by omega
  simpa only [hn] using h

private def word18005 : Nat := 1808257545738766964724371007324938297071274925694538435394385550143848462
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18005 : WiderH2Route.verifyBlock 18005 32 word18005 = true := by decide +kernel
private theorem marked18005 : WiderH2VerifiedChunk.markerOK 18005 32 word18005 residualPacket.indices = true := by decide +kernel
private theorem interval18005 : Claim 18005 18036 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18005 marked18005
    residualPacket.sound (n-18005) (by omega)
  have hn : 18005+(n-18005)=n := by omega
  simpa only [hn] using h

private def word18037 : Nat := 3632637996543516129708308911684114782445754222862063005705823600671096964868
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18037 : WiderH2Route.verifyBlock 18037 32 word18037 = true := by decide +kernel
private theorem marked18037 : WiderH2VerifiedChunk.markerOK 18037 32 word18037 residualPacket.indices = true := by decide +kernel
private theorem interval18037 : Claim 18037 18068 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18037 marked18037
    residualPacket.sound (n-18037) (by omega)
  have hn : 18037+(n-18037)=n := by omega
  simpa only [hn] using h

private def word18069 : Nat := 7115808323751971708014463857713809199526264375891103365098368832414744576
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18069 : WiderH2Route.verifyBlock 18069 32 word18069 = true := by decide +kernel
private theorem marked18069 : WiderH2VerifiedChunk.markerOK 18069 32 word18069 residualPacket.indices = true := by decide +kernel
private theorem interval18069 : Claim 18069 18100 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18069 marked18069
    residualPacket.sound (n-18069) (by omega)
  have hn : 18069+(n-18069)=n := by omega
  simpa only [hn] using h

private def word18101 : Nat := 1766847489729992751703001224353531488214207429228710737704012389462769671
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18101 : WiderH2Route.verifyBlock 18101 32 word18101 = true := by decide +kernel
private theorem marked18101 : WiderH2VerifiedChunk.markerOK 18101 32 word18101 residualPacket.indices = true := by decide +kernel
private theorem interval18101 : Claim 18101 18132 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18101 marked18101
    residualPacket.sound (n-18101) (by omega)
  have hn : 18101+(n-18101)=n := by omega
  simpa only [hn] using h

private def word18133 : Nat := 5060250182247402146922514306855597318440702430828863847291616032942555399428
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18133 : WiderH2Route.verifyBlock 18133 32 word18133 = true := by decide +kernel
private theorem marked18133 : WiderH2VerifiedChunk.markerOK 18133 32 word18133 residualPacket.indices = true := by decide +kernel
private theorem interval18133 : Claim 18133 18164 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18133 marked18133
    residualPacket.sound (n-18133) (by omega)
  have hn : 18133+(n-18133)=n := by omega
  simpa only [hn] using h

private def word18165 : Nat := 34616571931997757943906055300777033029241918724193507318317838111932416
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18165 : WiderH2Route.verifyBlock 18165 32 word18165 = true := by decide +kernel
private theorem marked18165 : WiderH2VerifiedChunk.markerOK 18165 32 word18165 residualPacket.indices = true := by decide +kernel
private theorem interval18165 : Claim 18165 18196 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18165 marked18165
    residualPacket.sound (n-18165) (by omega)
  have hn : 18165+(n-18165)=n := by omega
  simpa only [hn] using h

private def word18197 : Nat := 1766848753477505328975836257948386252351110388537722271535724808917549063
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18197 : WiderH2Route.verifyBlock 18197 32 word18197 = true := by decide +kernel
private theorem marked18197 : WiderH2VerifiedChunk.markerOK 18197 32 word18197 residualPacket.indices = true := by decide +kernel
private theorem interval18197 : Claim 18197 18228 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18197 marked18197
    residualPacket.sound (n-18197) (by omega)
  have hn : 18197+(n-18197)=n := by omega
  simpa only [hn] using h

private def word18229 : Nat := 12368118173083420160285662678210179541554091981166321771130483604130630152
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18229 : WiderH2Route.verifyBlock 18229 32 word18229 = true := by decide +kernel
private theorem marked18229 : WiderH2VerifiedChunk.markerOK 18229 32 word18229 residualPacket.indices = true := by decide +kernel
private theorem interval18229 : Claim 18229 18260 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18229 marked18229
    residualPacket.sound (n-18229) (by omega)
  have hn : 18229+(n-18229)=n := by omega
  simpa only [hn] using h

private def word18261 : Nat := 1760160998416307405728828295390152379957614628184499838267639945458942976
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18261 : WiderH2Route.verifyBlock 18261 32 word18261 = true := by decide +kernel
private theorem marked18261 : WiderH2VerifiedChunk.markerOK 18261 32 word18261 residualPacket.indices = true := by decide +kernel
private theorem interval18261 : Claim 18261 18292 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18261 marked18261
    residualPacket.sound (n-18261) (by omega)
  have hn : 18261+(n-18261)=n := by omega
  simpa only [hn] using h

private def word18293 : Nat := 1766847067658061244609432349404095068422374890970702179899448002691465223
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18293 : WiderH2Route.verifyBlock 18293 32 word18293 = true := by decide +kernel
private theorem marked18293 : WiderH2VerifiedChunk.markerOK 18293 32 word18293 residualPacket.indices = true := by decide +kernel
private theorem interval18293 : Claim 18293 18324 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18293 marked18293
    residualPacket.sound (n-18293) (by omega)
  have hn : 18293+(n-18293)=n := by omega
  simpa only [hn] using h

private def word18325 : Nat := 2724478308689663596125318676113910267637947739792655038668505172712190443268
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18325 : WiderH2Route.verifyBlock 18325 32 word18325 = true := by decide +kernel
private theorem marked18325 : WiderH2VerifiedChunk.markerOK 18325 32 word18325 residualPacket.indices = true := by decide +kernel
private theorem interval18325 : Claim 18325 18356 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18325 marked18325
    residualPacket.sound (n-18325) (by omega)
  have hn : 18325+(n-18325)=n := by omega
  simpa only [hn] using h

private def word18357 : Nat := 48312224838910086512821831215406088223018422314990569903937051835826176
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18357 : WiderH2Route.verifyBlock 18357 32 word18357 = true := by decide +kernel
private theorem marked18357 : WiderH2VerifiedChunk.markerOK 18357 32 word18357 residualPacket.indices = true := by decide +kernel
private theorem interval18357 : Claim 18357 18388 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18357 marked18357
    residualPacket.sound (n-18357) (by omega)
  have hn : 18357+(n-18357)=n := by omega
  simpa only [hn] using h

private def word18389 : Nat := 1766847699943187395283595028781130240478821579703805227929340507119484929
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18389 : WiderH2Route.verifyBlock 18389 32 word18389 = true := by decide +kernel
private theorem marked18389 : WiderH2VerifiedChunk.markerOK 18389 32 word18389 residualPacket.indices = true := by decide +kernel
private theorem interval18389 : Claim 18389 18420 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18389 marked18389
    residualPacket.sound (n-18389) (by omega)
  have hn : 18389+(n-18389)=n := by omega
  simpa only [hn] using h

private def word18421 : Nat := 2733312436173763978139727828261809418083568720727363036441913808040304576260
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18421 : WiderH2Route.verifyBlock 18421 32 word18421 = true := by decide +kernel
private theorem marked18421 : WiderH2VerifiedChunk.markerOK 18421 32 word18421 residualPacket.indices = true := by decide +kernel
private theorem interval18421 : Claim 18421 18452 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18421 marked18421
    residualPacket.sound (n-18421) (by omega)
  have hn : 18421+(n-18421)=n := by omega
  simpa only [hn] using h

private def word18453 : Nat := 48420064625578885135651681898150323553957622607739518814136021708506624
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked18453 : WiderH2Route.verifyBlock 18453 32 word18453 = true := by decide +kernel
private theorem marked18453 : WiderH2VerifiedChunk.markerOK 18453 32 word18453 residualPacket.indices = true := by decide +kernel
private theorem interval18453 : Claim 18453 18484 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked18453 marked18453
    residualPacket.sound (n-18453) (by omega)
  have hn : 18453+(n-18453)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 17973 18484 := (glue (glue (glue (glue interval17973 interval18005) (glue interval18037 interval18069)) (glue (glue interval18101 interval18133) (glue interval18165 interval18197))) (glue (glue (glue interval18229 interval18261) (glue interval18293 interval18325)) (glue (glue interval18357 interval18389) (glue interval18421 interval18453))))

#print axioms covered
end WiderH2Segment17973V34Mixed
