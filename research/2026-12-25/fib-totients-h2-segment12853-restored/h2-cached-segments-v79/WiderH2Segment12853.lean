import WiderH2AdaptiveDevCore

namespace WiderH2Segment12853
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨13205,13257,true,[2, 557, 1277, 1279, 2417, 6673],[5, 37, 113, 277, 761]⟩,
  ⟨13310,19669,true,[2, 17, 53, 109, 173, 1597, 2089, 2753, 2957],[5, 11, 89, 199, 331, 661, 3631]⟩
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

private def residualPacket : Packet := packet0

private def word12853 : Nat := 4989576299671069874448309630568691167855595259899688346297536688645411439876
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12853 : WiderH2Route.verifyBlock 12853 32 word12853 = true := by decide +kernel
private theorem marked12853 : WiderH2VerifiedChunk.markerOK 12853 32 word12853 residualPacket.indices = true := by decide +kernel
private theorem interval12853 : Claim 12853 12884 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12853 marked12853
    residualPacket.sound (n-12853) (by omega)
  have hn : 12853+(n-12853)=n := by omega
  simpa only [hn] using h

private def word12885 : Nat := 7009586544835404810233387738898688803035055620858339645047148107595776
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12885 : WiderH2Route.verifyBlock 12885 32 word12885 = true := by decide +kernel
private theorem marked12885 : WiderH2VerifiedChunk.markerOK 12885 32 word12885 residualPacket.indices = true := by decide +kernel
private theorem interval12885 : Claim 12885 12916 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12885 marked12885
    residualPacket.sound (n-12885) (by omega)
  have hn : 12885+(n-12885)=n := by omega
  simpa only [hn] using h

private def word12917 : Nat := 1766847702822807816775366021915805952645943495231660153743826464008110087
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12917 : WiderH2Route.verifyBlock 12917 32 word12917 = true := by decide +kernel
private theorem marked12917 : WiderH2VerifiedChunk.markerOK 12917 32 word12917 residualPacket.indices = true := by decide +kernel
private theorem interval12917 : Claim 12917 12948 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12917 marked12917
    residualPacket.sound (n-12917) (by omega)
  have hn : 12917+(n-12917)=n := by omega
  simpa only [hn] using h

private def word12949 : Nat := 8834262283846648597280299674589218901717980394989944843037564775281198643
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12949 : WiderH2Route.verifyBlock 12949 32 word12949 = true := by decide +kernel
private theorem marked12949 : WiderH2VerifiedChunk.markerOK 12949 32 word12949 residualPacket.indices = true := by decide +kernel
private theorem interval12949 : Claim 12949 12980 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12949 marked12949
    residualPacket.sound (n-12949) (by omega)
  have hn : 12949+(n-12949)=n := by omega
  simpa only [hn] using h

private def word12981 : Nat := 55375730865703774914163445294297584472048905557302116439486308418650112
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12981 : WiderH2Route.verifyBlock 12981 32 word12981 = true := by decide +kernel
private theorem marked12981 : WiderH2VerifiedChunk.markerOK 12981 32 word12981 residualPacket.indices = true := by decide +kernel
private theorem interval12981 : Claim 12981 13012 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12981 marked12981
    residualPacket.sound (n-12981) (by omega)
  have hn : 12981+(n-12981)=n := by omega
  simpa only [hn] using h

private def word13013 : Nat := 1766847065189804408627623286171641294544811550905099755052785916451356679
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13013 : WiderH2Route.verifyBlock 13013 32 word13013 = true := by decide +kernel
private theorem marked13013 : WiderH2VerifiedChunk.markerOK 13013 32 word13013 residualPacket.indices = true := by decide +kernel
private theorem interval13013 : Claim 13013 13044 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13013 marked13013
    residualPacket.sound (n-13013) (by omega)
  have hn : 13013+(n-13013)=n := by omega
  simpa only [hn] using h

private def word13045 : Nat := 2724478362607908199438983574074151631883327747001458294459671211478245181184
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13045 : WiderH2Route.verifyBlock 13045 32 word13045 = true := by decide +kernel
private theorem marked13045 : WiderH2VerifiedChunk.markerOK 13045 32 word13045 residualPacket.indices = true := by decide +kernel
private theorem interval13045 : Claim 13045 13076 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13045 marked13045
    residualPacket.sound (n-13045) (by omega)
  have hn : 13045+(n-13045)=n := by omega
  simpa only [hn] using h

private def word13077 : Nat := 48312224838910086321259888606821531784498002937033148865603074273640448
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13077 : WiderH2Route.verifyBlock 13077 32 word13077 = true := by decide +kernel
private theorem marked13077 : WiderH2VerifiedChunk.markerOK 13077 32 word13077 residualPacket.indices = true := by decide +kernel
private theorem interval13077 : Claim 13077 13108 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13077 marked13077
    residualPacket.sound (n-13077) (by omega)
  have hn : 13077+(n-13077)=n := by omega
  simpa only [hn] using h

private def word13109 : Nat := 1766847488495851779509002986798208306678697702180651872596108351093014529
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13109 : WiderH2Route.verifyBlock 13109 32 word13109 = true := by decide +kernel
private theorem marked13109 : WiderH2VerifiedChunk.markerOK 13109 32 word13109 residualPacket.indices = true := by decide +kernel
private theorem interval13109 : Claim 13109 13140 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13109 marked13109
    residualPacket.sound (n-13109) (by omega)
  have hn : 13109+(n-13109)=n := by omega
  simpa only [hn] using h

private def word13141 : Nat := 2795152083439358711241733516765016309369429767636466199847661290045436856068
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13141 : WiderH2Route.verifyBlock 13141 32 word13141 = true := by decide +kernel
private theorem marked13141 : WiderH2VerifiedChunk.markerOK 13141 32 word13141 residualPacket.indices = true := by decide +kernel
private theorem interval13141 : Claim 13141 13172 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13141 marked13141
    residualPacket.sound (n-13141) (by omega)
  have hn : 13141+(n-13141)=n := by omega
  simpa only [hn] using h

private def word13173 : Nat := 62223557319159963479096097210271814726432444163579251561350578367955968
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13173 : WiderH2Route.verifyBlock 13173 32 word13173 = true := by decide +kernel
private theorem marked13173 : WiderH2VerifiedChunk.markerOK 13173 32 word13173 residualPacket.indices = true := by decide +kernel
private theorem interval13173 : Claim 13173 13204 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13173 marked13173
    residualPacket.sound (n-13173) (by omega)
  have hn : 13173+(n-13173)=n := by omega
  simpa only [hn] using h

private def word13205 : Nat := 1808257967810685917613720820074533623021295335418193400736585067667194111
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13205 : WiderH2Route.verifyBlock 13205 32 word13205 = true := by decide +kernel
private theorem marked13205 : WiderH2VerifiedChunk.markerOK 13205 32 word13205 residualPacket.indices = true := by decide +kernel
private theorem interval13205 : Claim 13205 13236 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13205 marked13205
    residualPacket.sound (n-13205) (by omega)
  have hn : 13205+(n-13205)=n := by omega
  simpa only [hn] using h

private def word13237 : Nat := 2735079552836363554526794807971547538326444952818866876650162257663560516864
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13237 : WiderH2Route.verifyBlock 13237 32 word13237 = true := by decide +kernel
private theorem marked13237 : WiderH2VerifiedChunk.markerOK 13237 32 word13237 residualPacket.indices = true := by decide +kernel
private theorem interval13237 : Claim 13237 13268 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13237 marked13237
    residualPacket.sound (n-13237) (by omega)
  have hn : 13237+(n-13237)=n := by omega
  simpa only [hn] using h

private def word13269 : Nat := 14183196582859081323210475207158302859886483483930756447371432130118746112
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13269 : WiderH2Route.verifyBlock 13269 32 word13269 = true := by decide +kernel
private theorem marked13269 : WiderH2VerifiedChunk.markerOK 13269 32 word13269 residualPacket.indices = true := by decide +kernel
private theorem interval13269 : Claim 13269 13300 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13269 marked13269
    residualPacket.sound (n-13269) (by omega)
  have hn : 13269+(n-13269)=n := by omega
  simpa only [hn] using h

private def word13301 : Nat := 1766847067658092630118851725639678346000014957239814718975594462225956869
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13301 : WiderH2Route.verifyBlock 13301 32 word13301 = true := by decide +kernel
private theorem marked13301 : WiderH2VerifiedChunk.markerOK 13301 32 word13301 residualPacket.indices = true := by decide +kernel
private theorem interval13301 : Claim 13301 13332 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13301 marked13301
    residualPacket.sound (n-13301) (by omega)
  have hn : 13301+(n-13301)=n := by omega
  simpa only [hn] using h

private def word13333 : Nat := 4084950602489730745453451283953956481758037199479076503038094856663806771460
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13333 : WiderH2Route.verifyBlock 13333 32 word13333 = true := by decide +kernel
private theorem marked13333 : WiderH2VerifiedChunk.markerOK 13333 32 word13333 residualPacket.indices = true := by decide +kernel
private theorem interval13333 : Claim 13333 13364 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13333 marked13333
    residualPacket.sound (n-13333) (by omega)
  have hn : 13333+(n-13333)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 12853 13364 := (glue (glue (glue (glue interval12853 interval12885) (glue interval12917 interval12949)) (glue (glue interval12981 interval13013) (glue interval13045 interval13077))) (glue (glue (glue interval13109 interval13141) (glue interval13173 interval13205)) (glue (glue interval13237 interval13269) (glue interval13301 interval13333))))

#print axioms covered
end WiderH2Segment12853
