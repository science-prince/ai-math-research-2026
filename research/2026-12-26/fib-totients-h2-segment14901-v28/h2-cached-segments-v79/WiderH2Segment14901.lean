import WiderH2AdaptiveDevCore

namespace WiderH2Segment14901
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨14984,197157,false,[3, 7, 11239, 14983],[2, 5, 17, 53, 61, 73, 109, 149, 1997, 2221, 2269, 4373, 12653, 19441, 109441]⟩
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
  ⟨15005,66885,true,[2, 1097, 2789, 4513, 59369],[5]⟩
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
  ⟨15049,66597,true,[5, 11, 13, 29, 71, 101, 151, 431, 701, 911, 1291, 1721, 3001, 3011, 6709, 25801, 32251, 54601],[30097]⟩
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
  ⟨15175,26329,true,[3, 7, 13, 29, 281, 3793, 7589, 14503],[5, 1213, 3001]⟩,
  ⟨15308,24545,true,[2, 13, 17, 53, 109, 421, 2269, 4373, 19441],[3, 179, 1069, 6709, 15307]⟩,
  ⟨15399,5725,true,[3, 5, 7, 11, 13, 29, 41, 43, 71, 89, 101, 151, 199, 263, 281, 307, 331, 401, 661, 701, 881, 911, 967, 2161, 2801, 3001, 3851],[2, 17, 173, 353, 2089]⟩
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

private def word14901 : Nat := 62277477212494363508866845919875842815175297832352033334912037062509568
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14901 : WiderH2Route.verifyBlock 14901 32 word14901 = true := by decide +kernel
private theorem marked14901 : WiderH2VerifiedChunk.markerOK 14901 32 word14901 residualPacket.indices = true := by decide +kernel
private theorem interval14901 : Claim 14901 14932 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14901 marked14901
    residualPacket.sound (n-14901) (by omega)
  have hn : 14901+(n-14901)=n := by omega
  simpa only [hn] using h

private def word14933 : Nat := 1766847065189791854424152512810113625832112129973714189115983172418797575
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14933 : WiderH2Route.verifyBlock 14933 32 word14933 = true := by decide +kernel
private theorem marked14933 : WiderH2VerifiedChunk.markerOK 14933 32 word14933 residualPacket.indices = true := by decide +kernel
private theorem interval14933 : Claim 14933 14964 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14933 marked14933
    residualPacket.sound (n-14933) (by omega)
  have hn : 14933+(n-14933)=n := by omega
  simpa only [hn] using h

private def word14965 : Nat := 2724478200848231410411234822040409541608380149563065246797630703601918674688
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14965 : WiderH2Route.verifyBlock 14965 32 word14965 = true := by decide +kernel
private theorem marked14965 : WiderH2VerifiedChunk.markerOK 14965 32 word14965 residualPacket.indices = true := by decide +kernel
private theorem interval14965 : Claim 14965 14996 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14965 marked14965
    residualPacket.sound (n-14965) (by omega)
  have hn : 14965+(n-14965)=n := by omega
  simpa only [hn] using h

private def word14997 : Nat := 48312224838910086512821831215406088223018421077054939390390393519538176
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14997 : WiderH2Route.verifyBlock 14997 32 word14997 = true := by decide +kernel
private theorem marked14997 : WiderH2VerifiedChunk.markerOK 14997 32 word14997 residualPacket.indices = true := by decide +kernel
private theorem interval14997 : Claim 14997 15028 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14997 marked14997
    residualPacket.sound (n-14997) (by omega)
  have hn : 14997+(n-14997)=n := by omega
  simpa only [hn] using h

private def word15029 : Nat := 1766847699943187395283595028781130240468436985943214243166152864171622401
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15029 : WiderH2Route.verifyBlock 15029 32 word15029 = true := by decide +kernel
private theorem marked15029 : WiderH2VerifiedChunk.markerOK 15029 32 word15029 residualPacket.indices = true := by decide +kernel
private theorem interval15029 : Claim 15029 15060 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15029 marked15029
    residualPacket.sound (n-15029) (by omega)
  have hn : 15029+(n-15029)=n := by omega
  simpa only [hn] using h

private def word15061 : Nat := 2729778742042561704923240027218079408207997546094185992860196080508341585668
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15061 : WiderH2Route.verifyBlock 15061 32 word15061 = true := by decide +kernel
private theorem marked15061 : WiderH2VerifiedChunk.markerOK 15061 32 word15061 residualPacket.indices = true := by decide +kernel
private theorem interval15061 : Claim 15061 15092 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15061 marked15061
    residualPacket.sound (n-15061) (by omega)
  have hn : 15061+(n-15061)=n := by omega
  simpa only [hn] using h

private def word15093 : Nat := 48420064625578836095794374101200093015450501944500965480668795251000832
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15093 : WiderH2Route.verifyBlock 15093 32 word15093 = true := by decide +kernel
private theorem marked15093 : WiderH2VerifiedChunk.markerOK 15093 32 word15093 residualPacket.indices = true := by decide +kernel
private theorem interval15093 : Claim 15093 15124 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15093 marked15093
    residualPacket.sound (n-15093) (by omega)
  have hn : 15093+(n-15093)=n := by omega
  simpa only [hn] using h

private def word15125 : Nat := 1808257967810685917612972531236220200737559484044596735291872775066812428
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15125 : WiderH2Route.verifyBlock 15125 32 word15125 = true := by decide +kernel
private theorem marked15125 : WiderH2VerifiedChunk.markerOK 15125 32 word15125 residualPacket.indices = true := by decide +kernel
private theorem interval15125 : Claim 15125 15156 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15125 marked15125
    residualPacket.sound (n-15125) (by omega)
  have hn : 15125+(n-15125)=n := by omega
  simpa only [hn] using h

private def word15157 : Nat := 2728012245457086804784292483960368981646768669269283695358104985628727183108
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15157 : WiderH2Route.verifyBlock 15157 32 word15157 = true := by decide +kernel
private theorem marked15157 : WiderH2VerifiedChunk.markerOK 15157 32 word15157 residualPacket.indices = true := by decide +kernel
private theorem interval15157 : Claim 15157 15188 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15157 marked15157
    residualPacket.sound (n-15157) (by omega)
  have hn : 15157+(n-15157)=n := by omega
  simpa only [hn] using h

private def word15189 : Nat := 7115808323748757782694526626712241229388500064628326459337946200667127808
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15189 : WiderH2Route.verifyBlock 15189 32 word15189 = true := by decide +kernel
private theorem marked15189 : WiderH2VerifiedChunk.markerOK 15189 32 word15189 residualPacket.indices = true := by decide +kernel
private theorem interval15189 : Claim 15189 15220 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15189 marked15189
    residualPacket.sound (n-15189) (by omega)
  have hn : 15189+(n-15189)=n := by omega
  simpa only [hn] using h

private def word15221 : Nat := 1766847489729980197499530450992003819293817005465710278800737582558281735
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15221 : WiderH2Route.verifyBlock 15221 32 word15221 = true := by decide +kernel
private theorem marked15221 : WiderH2VerifiedChunk.markerOK 15221 32 word15221 residualPacket.indices = true := by decide +kernel
private theorem interval15221 : Claim 15221 15252 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15221 marked15221
    residualPacket.sound (n-15221) (by omega)
  have hn : 15221+(n-15221)=n := by omega
  simpa only [hn] using h

private def word15253 : Nat := 4989576299656263547308506545892427197256117305877061497628170521870088537348
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15253 : WiderH2Route.verifyBlock 15253 32 word15253 = true := by decide +kernel
private theorem marked15253 : WiderH2VerifiedChunk.markerOK 15253 32 word15253 residualPacket.indices = true := by decide +kernel
private theorem interval15253 : Claim 15253 15284 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15253 marked15253
    residualPacket.sound (n-15253) (by omega)
  have hn : 15253+(n-15253)=n := by omega
  simpa only [hn] using h

private def word15285 : Nat := 34616571932003814557852807410142251597819438973487161158848448915636224
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15285 : WiderH2Route.verifyBlock 15285 32 word15285 = true := by decide +kernel
private theorem marked15285 : WiderH2VerifiedChunk.markerOK 15285 32 word15285 residualPacket.indices = true := by decide +kernel
private theorem interval15285 : Claim 15285 15316 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15285 marked15285
    residualPacket.sound (n-15285) (by omega)
  have hn : 15285+(n-15285)=n := by omega
  simpa only [hn] using h

private def word15317 : Nat := 1766847910156394593450798106803624848353976473595603275020112524153520133
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15317 : WiderH2Route.verifyBlock 15317 32 word15317 = true := by decide +kernel
private theorem marked15317 : WiderH2VerifiedChunk.markerOK 15317 32 word15317 residualPacket.indices = true := by decide +kernel
private theorem interval15317 : Claim 15317 15348 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15317 marked15317
    residualPacket.sound (n-15317) (by omega)
  have hn : 15317+(n-15317)=n := by omega
  simpa only [hn] using h

private def word15349 : Nat := 12368118173083420160285662666747595828944577121264503320370487836339613704
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15349 : WiderH2Route.verifyBlock 15349 32 word15349 = true := by decide +kernel
private theorem marked15349 : WiderH2VerifiedChunk.markerOK 15349 32 word15349 residualPacket.indices = true := by decide +kernel
private theorem interval15349 : Claim 15349 15380 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15349 marked15349
    residualPacket.sound (n-15349) (by omega)
  have hn : 15349+(n-15349)=n := by omega
  simpa only [hn] using h

private def word15381 : Nat := 55429650765465877410646053687968494024760049983020936687411727479930880
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15381 : WiderH2Route.verifyBlock 15381 32 word15381 = true := by decide +kernel
private theorem marked15381 : WiderH2VerifiedChunk.markerOK 15381 32 word15381 residualPacket.indices = true := by decide +kernel
private theorem interval15381 : Claim 15381 15412 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15381 marked15381
    residualPacket.sound (n-15381) (by omega)
  have hn : 15381+(n-15381)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 14901 15412 := (glue (glue (glue (glue interval14901 interval14933) (glue interval14965 interval14997)) (glue (glue interval15029 interval15061) (glue interval15093 interval15125))) (glue (glue (glue interval15157 interval15189) (glue interval15221 interval15253)) (glue (glue interval15285 interval15317) (glue interval15349 interval15381))))

#print axioms covered
end WiderH2Segment14901
