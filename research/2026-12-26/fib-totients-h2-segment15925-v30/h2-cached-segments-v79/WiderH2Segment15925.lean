import WiderH2AdaptiveDevCore

namespace WiderH2Segment15925
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨16124,27433,false,[3, 59, 277, 347, 19489],[2, 5, 61, 257, 3001, 5417, 8513, 9001]⟩,
  ⟨16239,8769,true,[3, 5, 7, 11, 13, 29, 41, 47, 59, 71, 281, 347, 463, 911, 929, 1217, 1601, 2161, 3041, 5801, 7307],[2]⟩,
  ⟨16309,23637,true,[5, 11, 13, 29, 71, 911, 6991],[]⟩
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
  ⟨16316,49509,true,[2, 13, 17, 73, 97, 149, 293, 421, 1553, 2221, 3109, 3529, 12653, 32633],[3]⟩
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

private def residualPacket : Packet := (unite packet0 packet1)

private def word15925 : Nat := 3629104113694331335140688910501918630033015274942908672635379106821089527552
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15925 : WiderH2Route.verifyBlock 15925 32 word15925 = true := by decide +kernel
private theorem marked15925 : WiderH2VerifiedChunk.markerOK 15925 32 word15925 residualPacket.indices = true := by decide +kernel
private theorem interval15925 : Claim 15925 15956 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15925 marked15925
    residualPacket.sound (n-15925) (by omega)
  have hn : 15925+(n-15925)=n := by omega
  simpa only [hn] using h

private def word15957 : Nat := 48312224838910086512821831215406768787752264199170922443631174453624832
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15957 : WiderH2Route.verifyBlock 15957 32 word15957 = true := by decide +kernel
private theorem marked15957 : WiderH2VerifiedChunk.markerOK 15957 32 word15957 residualPacket.indices = true := by decide +kernel
private theorem interval15957 : Claim 15957 15988 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15957 marked15957
    residualPacket.sound (n-15957) (by omega)
  have hn : 15957+(n-15957)=n := by omega
  simpa only [hn] using h

private def word15989 : Nat := 1766847069303565801934008614334749319724088498676680605200214056449409025
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15989 : WiderH2Route.verifyBlock 15989 32 word15989 = true := by decide +kernel
private theorem marked15989 : WiderH2VerifiedChunk.markerOK 15989 32 word15989 residualPacket.indices = true := by decide +kernel
private theorem interval15989 : Claim 15989 16020 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15989 marked15989
    residualPacket.sound (n-15989) (by omega)
  have hn : 15989+(n-15989)=n := by omega
  simpa only [hn] using h

private def word16021 : Nat := 2724478200848226551934490134715939856321873950738002205785815185423574501124
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16021 : WiderH2Route.verifyBlock 16021 32 word16021 = true := by decide +kernel
private theorem marked16021 : WiderH2VerifiedChunk.markerOK 16021 32 word16021 residualPacket.indices = true := by decide +kernel
private theorem interval16021 : Claim 16021 16052 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16021 marked16021
    residualPacket.sound (n-16021) (by omega)
  have hn : 16021+(n-16021)=n := by omega
  simpa only [hn] using h

private def word16053 : Nat := 48420064632006588272824489285324700279810759659174194502124171484530176
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16053 : WiderH2Route.verifyBlock 16053 32 word16053 = true := by decide +kernel
private theorem marked16053 : WiderH2VerifiedChunk.markerOK 16053 32 word16053 residualPacket.indices = true := by decide +kernel
private theorem interval16053 : Claim 16053 16084 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16053 marked16053
    residualPacket.sound (n-16053) (by omega)
  have hn : 16053+(n-16053)=n := by omega
  simpa only [hn] using h

private def word16085 : Nat := 8861842734230642108372041311321653635405559517542189075811586544234987529
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16085 : WiderH2Route.verifyBlock 16085 32 word16085 = true := by decide +kernel
private theorem marked16085 : WiderH2VerifiedChunk.markerOK 16085 32 word16085 residualPacket.indices = true := by decide +kernel
private theorem interval16085 : Claim 16085 16116 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16085 marked16085
    residualPacket.sound (n-16085) (by omega)
  have hn : 16085+(n-16085)=n := by omega
  simpa only [hn] using h

private def word16117 : Nat := 2735079444996580099800324147284038274172106940437037905883139301007845361412
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16117 : WiderH2Route.verifyBlock 16117 32 word16117 = true := by decide +kernel
private theorem marked16117 : WiderH2VerifiedChunk.markerOK 16117 32 word16117 residualPacket.indices = true := by decide +kernel
private theorem interval16117 : Claim 16117 16148 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16117 marked16117
    residualPacket.sound (n-16117) (by omega)
  have hn : 16117+(n-16117)=n := by omega
  simpa only [hn] using h

private def word16149 : Nat := 7115808323748757832117507819637156911445272819869047904108949049373163520
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16149 : WiderH2Route.verifyBlock 16149 32 word16149 = true := by decide +kernel
private theorem marked16149 : WiderH2VerifiedChunk.markerOK 16149 32 word16149 residualPacket.indices = true := by decide +kernel
private theorem interval16149 : Claim 16149 16180 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16149 marked16149
    residualPacket.sound (n-16149) (by omega)
  have hn : 16149+(n-16149)=n := by omega
  simpa only [hn] using h

private def word16181 : Nat := 1766847701177560620242186948455333371042406003162853167324425830495879173
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16181 : WiderH2Route.verifyBlock 16181 32 word16181 = true := by decide +kernel
private theorem marked16181 : WiderH2VerifiedChunk.markerOK 16181 32 word16181 residualPacket.indices = true := by decide +kernel
private theorem interval16181 : Claim 16181 16212 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16181 marked16181
    residualPacket.sound (n-16181) (by omega)
  have hn : 16181+(n-16181)=n := by omega
  simpa only [hn] using h

private def word16213 : Nat := 4088484296721720197914270644926523899220589748574037344719146530760397161732
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16213 : WiderH2Route.verifyBlock 16213 32 word16213 = true := by decide +kernel
private theorem marked16213 : WiderH2VerifiedChunk.markerOK 16213 32 word16213 residualPacket.indices = true := by decide +kernel
private theorem interval16213 : Claim 16213 16244 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16213 marked16213
    residualPacket.sound (n-16213) (by omega)
  have hn : 16213+(n-16213)=n := by omega
  simpa only [hn] using h

private def word16245 : Nat := 34616571931997708999837026404638273724003062456347644925003492015277056
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16245 : WiderH2Route.verifyBlock 16245 32 word16245 = true := by decide +kernel
private theorem marked16245 : WiderH2VerifiedChunk.markerOK 16245 32 word16245 residualPacket.indices = true := by decide +kernel
private theorem interval16245 : Claim 16245 16276 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16245 marked16245
    residualPacket.sound (n-16245) (by omega)
  have hn : 16245+(n-16245)=n := by omega
  simpa only [hn] using h

private def word16277 : Nat := 1766847917561165101396225296500986169862053746022750373649676027874574343
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16277 : WiderH2Route.verifyBlock 16277 32 word16277 = true := by decide +kernel
private theorem marked16277 : WiderH2VerifiedChunk.markerOK 16277 32 word16277 residualPacket.indices = true := by decide +kernel
private theorem interval16277 : Claim 16277 16308 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16277 marked16277
    residualPacket.sound (n-16277) (by omega)
  have hn : 16277+(n-16277)=n := by omega
  simpa only [hn] using h

private def word16309 : Nat := 12368118173083420160285662666747594808097476358449112948189006465068959487
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16309 : WiderH2Route.verifyBlock 16309 32 word16309 = true := by decide +kernel
private theorem marked16309 : WiderH2VerifiedChunk.markerOK 16309 32 word16309 residualPacket.indices = true := by decide +kernel
private theorem interval16309 : Claim 16309 16340 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16309 marked16309
    residualPacket.sound (n-16309) (by omega)
  have hn : 16309+(n-16309)=n := by omega
  simpa only [hn] using h

private def word16341 : Nat := 82982716252866079103756853403973001566829745275220019147956739551330304
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16341 : WiderH2Route.verifyBlock 16341 32 word16341 = true := by decide +kernel
private theorem marked16341 : WiderH2VerifiedChunk.markerOK 16341 32 word16341 residualPacket.indices = true := by decide +kernel
private theorem interval16341 : Claim 16341 16372 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16341 marked16341
    residualPacket.sound (n-16341) (by omega)
  have hn : 16341+(n-16341)=n := by omega
  simpa only [hn] using h

private def word16373 : Nat := 1766847065189804408628371575009954719507771868234059441184585968314351625
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16373 : WiderH2Route.verifyBlock 16373 32 word16373 = true := by decide +kernel
private theorem marked16373 : WiderH2VerifiedChunk.markerOK 16373 32 word16373 residualPacket.indices = true := by decide +kernel
private theorem interval16373 : Claim 16373 16404 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16373 marked16373
    residualPacket.sound (n-16373) (by omega)
  have hn : 16373+(n-16373)=n := by omega
  simpa only [hn] using h

private def word16405 : Nat := 2724478308689660369695025190839410936225259247285585902762026342157151110912
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16405 : WiderH2Route.verifyBlock 16405 32 word16405 = true := by decide +kernel
private theorem marked16405 : WiderH2VerifiedChunk.markerOK 16405 32 word16405 residualPacket.indices = true := by decide +kernel
private theorem interval16405 : Claim 16405 16436 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16405 marked16405
    residualPacket.sound (n-16405) (by omega)
  have hn : 16405+(n-16405)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 15925 16436 := (glue (glue (glue (glue interval15925 interval15957) (glue interval15989 interval16021)) (glue (glue interval16053 interval16085) (glue interval16117 interval16149))) (glue (glue (glue interval16181 interval16213) (glue interval16245 interval16277)) (glue (glue interval16309 interval16341) (glue interval16373 interval16405))))

#print axioms covered
end WiderH2Segment15925
