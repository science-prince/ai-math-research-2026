import WiderH2AdaptiveDevCore

namespace WiderH2Segment10805
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨10849,12609,true,[5, 11, 13, 29, 71, 101, 151, 311, 433, 557, 701, 911, 2417, 3001, 8681, 12401],[37, 113]⟩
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
  ⟨11024,44217,false,[3, 7, 47, 103, 233, 521, 953, 1483, 2969, 3329, 4133, 42719],[2, 5, 13, 17, 61, 97, 293, 421, 701, 3001, 3529, 4201, 6301, 29401]⟩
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
  ⟨11084,18301,false,[3, 67, 977, 1597, 3571, 11083],[2, 5, 61]⟩,
  ⟨11131,23049,true,[3, 43, 89, 139, 199, 307, 461, 4049, 4969],[]⟩,
  ⟨11199,6793,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 101, 151, 223, 281, 401, 449, 641, 701, 911, 1087, 1601, 2161, 2207, 2689, 2801, 3001, 3041, 4481],[2]⟩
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
  ⟨11269,51661,true,[5, 11, 13, 29, 71, 97, 139, 461, 491, 911, 1151, 1289, 1381, 1471, 3221, 5981, 8693, 22541, 28657],[353]⟩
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

private def word10805 : Nat := 1794454053045185837148753206762070823861868144311408363925378272231620622
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10805 : WiderH2Route.verifyBlock 10805 32 word10805 = true := by decide +kernel
private theorem marked10805 : WiderH2VerifiedChunk.markerOK 10805 32 word10805 residualPacket.indices = true := by decide +kernel
private theorem interval10805 : Claim 10805 10836 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10805 marked10805
    residualPacket.sound (n-10805) (by omega)
  have hn : 10805+(n-10805)=n := by omega
  simpa only [hn] using h

private def word10837 : Nat := 1832220783614445924577153709554313916437205405818072669870226656666321159424
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10837 : WiderH2Route.verifyBlock 10837 32 word10837 = true := by decide +kernel
private theorem marked10837 : WiderH2VerifiedChunk.markerOK 10837 32 word10837 residualPacket.indices = true := by decide +kernel
private theorem interval10837 : Claim 10837 10868 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10837 marked10837
    residualPacket.sound (n-10837) (by omega)
  have hn : 10837+(n-10837)=n := by omega
  simpa only [hn] using h

private def word10869 : Nat := 34508732151756809577818012216553688664300442080059634171952740564008960
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10869 : WiderH2Route.verifyBlock 10869 32 word10869 = true := by decide +kernel
private theorem marked10869 : WiderH2VerifiedChunk.markerOK 10869 32 word10869 residualPacket.indices = true := by decide +kernel
private theorem interval10869 : Claim 10869 10900 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10869 marked10869
    residualPacket.sound (n-10869) (by omega)
  have hn : 10869+(n-10869)=n := by omega
  simpa only [hn] using h

private def word10901 : Nat := 1766847087404141040871588844818544700898797967821378126604060856351784965
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10901 : WiderH2Route.verifyBlock 10901 32 word10901 = true := by decide +kernel
private theorem marked10901 : WiderH2VerifiedChunk.markerOK 10901 32 word10901 residualPacket.indices = true := by decide +kernel
private theorem interval10901 : Claim 10901 10932 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10901 marked10901
    residualPacket.sound (n-10901) (by omega)
  have hn : 10901+(n-10901)=n := by omega
  simpa only [hn] using h

private def word10933 : Nat := 4081416746600490760014358151258622750616310607142424172076130807088611853572
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10933 : WiderH2Route.verifyBlock 10933 32 word10933 = true := by decide +kernel
private theorem marked10933 : WiderH2VerifiedChunk.markerOK 10933 32 word10933 residualPacket.indices = true := by decide +kernel
private theorem interval10933 : Claim 10933 10964 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10933 marked10933
    residualPacket.sound (n-10933) (by omega)
  have hn : 10933+(n-10933)=n := by omega
  simpa only [hn] using h

private def word10965 : Nat := 34508732145329204616151022061846297405215011602903393084416909757186048
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10965 : WiderH2Route.verifyBlock 10965 32 word10965 = true := by decide +kernel
private theorem marked10965 : WiderH2VerifiedChunk.markerOK 10965 32 word10965 residualPacket.indices = true := by decide +kernel
private theorem interval10965 : Claim 10965 10996 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10965 marked10965
    residualPacket.sound (n-10965) (by omega)
  have hn : 10965+(n-10965)=n := by omega
  simpa only [hn] using h

private def word10997 : Nat := 1766873922292424172873190008033074241083784997775313395056731053038305285
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10997 : WiderH2Route.verifyBlock 10997 32 word10997 = true := by decide +kernel
private theorem marked10997 : WiderH2VerifiedChunk.markerOK 10997 32 word10997 residualPacket.indices = true := by decide +kernel
private theorem interval10997 : Claim 10997 11028 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10997 marked10997
    residualPacket.sound (n-10997) (by omega)
  have hn : 10997+(n-10997)=n := by omega
  simpa only [hn] using h

private def word11029 : Nat := 1766981864513327020922310820434685801779393498222016591827181016411276806
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11029 : WiderH2Route.verifyBlock 11029 32 word11029 = true := by decide +kernel
private theorem marked11029 : WiderH2VerifiedChunk.markerOK 11029 32 word11029 residualPacket.indices = true := by decide +kernel
private theorem interval11029 : Claim 11029 11060 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11029 marked11029
    residualPacket.sound (n-11029) (by omega)
  have hn : 11029+(n-11029)=n := by omega
  simpa only [hn] using h

private def word11061 : Nat := 41572238172128679624866666879985170512118163032062766364985014607740928
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11061 : WiderH2Route.verifyBlock 11061 32 word11061 = true := by decide +kernel
private theorem marked11061 : WiderH2VerifiedChunk.markerOK 11061 32 word11061 residualPacket.indices = true := by decide +kernel
private theorem interval11061 : Claim 11061 11092 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11061 marked11061
    residualPacket.sound (n-11061) (by omega)
  have hn : 11061+(n-11061)=n := by omega
  simpa only [hn] using h

private def word11093 : Nat := 1766847065189804408626120862488465129013737638989721951671425639272284167
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11093 : WiderH2Route.verifyBlock 11093 32 word11093 = true := by decide +kernel
private theorem marked11093 : WiderH2VerifiedChunk.markerOK 11093 32 word11093 residualPacket.indices = true := by decide +kernel
private theorem interval11093 : Claim 11093 11124 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11093 marked11093
    residualPacket.sound (n-11093) (by omega)
  have hn : 11093+(n-11093)=n := by omega
  simpa only [hn] using h

private def word11125 : Nat := 2720944668478359465470038274001162940088442065360591361108938339390528161536
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11125 : WiderH2Route.verifyBlock 11125 32 word11125 = true := by decide +kernel
private theorem marked11125 : WiderH2VerifiedChunk.markerOK 11125 32 word11125 residualPacket.indices = true := by decide +kernel
private theorem interval11125 : Claim 11125 11156 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11125 marked11125
    residualPacket.sound (n-11125) (by omega)
  have hn : 11125+(n-11125)=n := by omega
  simpa only [hn] using h

private def word11157 : Nat := 48312224838910086512813062205582102805509200208411976271095767733698560
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11157 : WiderH2Route.verifyBlock 11157 32 word11157 = true := by decide +kernel
private theorem marked11157 : WiderH2VerifiedChunk.markerOK 11157 32 word11157 residualPacket.indices = true := by decide +kernel
private theorem interval11157 : Claim 11157 11188 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11157 marked11157
    residualPacket.sound (n-11157) (by omega)
  have hn : 11157+(n-11157)=n := by omega
  simpa only [hn] using h

private def word11189 : Nat := 1766847067246647442669098509206475794103304874807525063742046824102035457
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11189 : WiderH2Route.verifyBlock 11189 32 word11189 = true := by decide +kernel
private theorem marked11189 : WiderH2VerifiedChunk.markerOK 11189 32 word11189 residualPacket.indices = true := by decide +kernel
private theorem interval11189 : Claim 11189 11220 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11189 marked11189
    residualPacket.sound (n-11189) (by omega)
  have hn : 11189+(n-11189)=n := by omega
  simpa only [hn] using h

private def word11221 : Nat := 2795152083439358711241733516765016310049994420348704712167574842329182242048
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11221 : WiderH2Route.verifyBlock 11221 32 word11221 = true := by decide +kernel
private theorem marked11221 : WiderH2VerifiedChunk.markerOK 11221 32 word11221 residualPacket.indices = true := by decide +kernel
private theorem interval11221 : Claim 11221 11252 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11221 marked11221
    residualPacket.sound (n-11221) (by omega)
  have hn : 11221+(n-11221)=n := by omega
  simpa only [hn] using h

private def word11253 : Nat := 48312224838910331424765455845267563204518094702847365361866373171577856
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11253 : WiderH2Route.verifyBlock 11253 32 word11253 = true := by decide +kernel
private theorem marked11253 : WiderH2VerifiedChunk.markerOK 11253 32 word11253 residualPacket.indices = true := by decide +kernel
private theorem interval11253 : Claim 11253 11284 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11253 marked11253
    residualPacket.sound (n-11253) (by omega)
  have hn : 11253+(n-11253)=n := by omega
  simpa only [hn] using h

private def word11285 : Nat := 1794454053045185837149501495600384246155988430945759100831442109693755399
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11285 : WiderH2Route.verifyBlock 11285 32 word11285 = true := by decide +kernel
private theorem marked11285 : WiderH2VerifiedChunk.markerOK 11285 32 word11285 residualPacket.indices = true := by decide +kernel
private theorem interval11285 : Claim 11285 11316 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11285 marked11285
    residualPacket.sound (n-11285) (by omega)
  have hn : 11285+(n-11285)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 10805 11316 := (glue (glue (glue (glue interval10805 interval10837) (glue interval10869 interval10901)) (glue (glue interval10933 interval10965) (glue interval10997 interval11029))) (glue (glue (glue interval11061 interval11093) (glue interval11125 interval11157)) (glue (glue interval11189 interval11221) (glue interval11253 interval11285))))

#print axioms covered
end WiderH2Segment10805
