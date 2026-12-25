import WiderH2AdaptiveDevCore

namespace WiderH2Segment9781
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨9842,12565,false,[13, 29, 37, 73, 113, 149, 1553, 2221, 2591, 3457, 9349],[2, 1597]⟩,
  ⟨9890,19485,false,[5, 11, 139, 431, 461, 1151, 1291, 1381, 1721, 1979, 5981, 6709],[2, 13, 17, 313, 421, 11617]⟩,
  ⟨10051,53721,false,[37, 113, 28657],[3, 13, 29, 281, 719, 11489, 12923]⟩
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
  ⟨10085,41981,true,[2, 2789, 30259],[5]⟩,
  ⟨10087,40225,false,[13, 89, 20173],[3, 7, 103, 193, 233, 389, 521, 3299, 6983]⟩,
  ⟨10135,19297,true,[3, 7, 13, 29, 281, 1447, 8689, 14503],[5]⟩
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

private def word9781 : Nat := 1830453586070360867289253081359382799727623478812739834106571912301546308864
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9781 : WiderH2Route.verifyBlock 9781 32 word9781 = true := by decide +kernel
private theorem marked9781 : WiderH2VerifiedChunk.markerOK 9781 32 word9781 residualPacket.indices = true := by decide +kernel
private theorem interval9781 : Claim 9781 9812 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9781 marked9781
    residualPacket.sound (n-9781) (by omega)
  have hn : 9781+(n-9781)=n := by omega
  simpa only [hn] using h

private def word9813 : Nat := 1760053158629638655188046039330420076029405250700942176126742542212464640
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9813 : WiderH2Route.verifyBlock 9813 32 word9813 = true := by decide +kernel
private theorem marked9813 : WiderH2VerifiedChunk.markerOK 9813 32 word9813 residualPacket.indices = true := by decide +kernel
private theorem interval9813 : Claim 9813 9844 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9813 marked9813
    residualPacket.sound (n-9813) (by omega)
  have hn : 9813+(n-9813)=n := by omega
  simpa only [hn] using h

private def word9845 : Nat := 1794454474294352511377499998434181558543597419891789966121823289542770697
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9845 : WiderH2Route.verifyBlock 9845 32 word9845 = true := by decide +kernel
private theorem marked9845 : WiderH2VerifiedChunk.markerOK 9845 32 word9845 residualPacket.indices = true := by decide +kernel
private theorem interval9845 : Claim 9845 9876 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9845 marked9845
    residualPacket.sound (n-9845) (by omega)
  have hn : 9845+(n-9845)=n := by omega
  simpa only [hn] using h

private def word9877 : Nat := 2728012191537193445374605953074062866709920513757258893980027064247176791296
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9877 : WiderH2Route.verifyBlock 9877 32 word9877 = true := by decide +kernel
private theorem marked9877 : WiderH2VerifiedChunk.markerOK 9877 32 word9877 residualPacket.indices = true := by decide +kernel
private theorem interval9877 : Claim 9877 9908 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9877 marked9877
    residualPacket.sound (n-9877) (by omega)
  have hn : 9877+(n-9877)=n := by omega
  simpa only [hn] using h

private def word9909 : Nat := 7101896991265294225894941659301170857832912598498722142080510837626306560
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9909 : WiderH2Route.verifyBlock 9909 32 word9909 = true := by decide +kernel
private theorem marked9909 : WiderH2VerifiedChunk.markerOK 9909 32 word9909 residualPacket.indices = true := by decide +kernel
private theorem interval9909 : Claim 9909 9940 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9909 marked9909
    residualPacket.sound (n-9909) (by omega)
  have hn : 9909+(n-9909)=n := by omega
  simpa only [hn] using h

private def word9941 : Nat := 1766847066835371736966177349127699508715879147962518852017275829481832453
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9941 : WiderH2Route.verifyBlock 9941 32 word9941 = true := by decide +kernel
private theorem marked9941 : WiderH2VerifiedChunk.markerOK 9941 32 word9941 residualPacket.indices = true := by decide +kernel
private theorem interval9941 : Claim 9941 9972 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9941 marked9941
    residualPacket.sound (n-9941) (by omega)
  have hn : 9941+(n-9941)=n := by omega
  simpa only [hn] using h

private def word9973 : Nat := 6795293945939053006578200939735054177908980373091075080428952232834164064512
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9973 : WiderH2Route.verifyBlock 9973 32 word9973 = true := by decide +kernel
private theorem marked9973 : WiderH2VerifiedChunk.markerOK 9973 32 word9973 residualPacket.indices = true := by decide +kernel
private theorem interval9973 : Claim 9973 10004 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9973 marked9973
    residualPacket.sound (n-9973) (by omega)
  have hn : 9973+(n-9973)=n := by omega
  simpa only [hn] using h

private def word10005 : Nat := 6901746758166802155270825370983670255243890556346048404725195358666752
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10005 : WiderH2Route.verifyBlock 10005 32 word10005 = true := by decide +kernel
private theorem marked10005 : WiderH2VerifiedChunk.markerOK 10005 32 word10005 residualPacket.indices = true := by decide +kernel
private theorem interval10005 : Claim 10005 10036 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10005 marked10005
    residualPacket.sound (n-10005) (by omega)
  have hn : 10005+(n-10005)=n := by omega
  simpa only [hn] using h

private def word10037 : Nat := 1766847699531773593342134370821477279833370543640624947753839259681882113
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10037 : WiderH2Route.verifyBlock 10037 32 word10037 = true := by decide +kernel
private theorem marked10037 : WiderH2VerifiedChunk.markerOK 10037 32 word10037 residualPacket.indices = true := by decide +kernel
private theorem interval10037 : Claim 10037 10068 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10037 marked10037
    residualPacket.sound (n-10037) (by omega)
  have hn : 10037+(n-10037)=n := by omega
  simpa only [hn] using h

private def word10069 : Nat := 8834262283846648597280299668657302686959221703779281095250615264121718792
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10069 : WiderH2Route.verifyBlock 10069 32 word10069 = true := by decide +kernel
private theorem marked10069 : WiderH2VerifiedChunk.markerOK 10069 32 word10069 residualPacket.indices = true := by decide +kernel
private theorem interval10069 : Claim 10069 10100 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10069 marked10069
    residualPacket.sound (n-10069) (by omega)
  have hn : 10069+(n-10069)=n := by omega
  simpa only [hn] using h

private def word10101 : Nat := 55321810972369424594713880596831320633490397124822062176694810072645632
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10101 : WiderH2Route.verifyBlock 10101 32 word10101 = true := by decide +kernel
private theorem marked10101 : WiderH2VerifiedChunk.markerOK 10101 32 word10101 residualPacket.indices = true := by decide +kernel
private theorem interval10101 : Claim 10101 10132 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10101 marked10101
    residualPacket.sound (n-10101) (by omega)
  have hn : 10101+(n-10101)=n := by omega
  simpa only [hn] using h

private def word10133 : Nat := 1766847065189804408626120862488465126365666558049581510192349372785557509
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10133 : WiderH2Route.verifyBlock 10133 32 word10133 = true := by decide +kernel
private theorem marked10133 : WiderH2VerifiedChunk.markerOK 10133 32 word10133 residualPacket.indices = true := by decide +kernel
private theorem interval10133 : Claim 10133 10164 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10133 marked10133
    residualPacket.sound (n-10133) (by omega)
  have hn : 10133+(n-10133)=n := by omega
  simpa only [hn] using h

private def word10165 : Nat := 2720944614558458096478537389750009000863641321112986486329426335506477614848
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10165 : WiderH2Route.verifyBlock 10165 32 word10165 = true := by decide +kernel
private theorem marked10165 : WiderH2VerifiedChunk.markerOK 10165 32 word10165 residualPacket.indices = true := by decide +kernel
private theorem interval10165 : Claim 10165 10196 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10165 marked10165
    residualPacket.sound (n-10165) (by omega)
  have hn : 10165+(n-10165)=n := by omega
  simpa only [hn] using h

private def word10197 : Nat := 34508732145328958363263568662519243354704935841237829074538361075597312
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10197 : WiderH2Route.verifyBlock 10197 32 word10197 = true := by decide +kernel
private theorem marked10197 : WiderH2VerifiedChunk.markerOK 10197 32 word10197 residualPacket.indices = true := by decide +kernel
private theorem interval10197 : Claim 10197 10228 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10197 marked10197
    residualPacket.sound (n-10197) (by omega)
  have hn : 10197+(n-10197)=n := by omega
  simpa only [hn] using h

private def word10229 : Nat := 1766847066423920272416930689525398781944231043693530105398477418819813377
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10229 : WiderH2Route.verifyBlock 10229 32 word10229 = true := by decide +kernel
private theorem marked10229 : WiderH2VerifiedChunk.markerOK 10229 32 word10229 residualPacket.indices = true := by decide +kernel
private theorem interval10229 : Claim 10229 10260 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10229 marked10229
    residualPacket.sound (n-10229) (by omega)
  have hn : 10229+(n-10229)=n := by omega
  simpa only [hn] using h

private def word10261 : Nat := 2731545589107336875376734806738271242799640347348943917355418011854950106884
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked10261 : WiderH2Route.verifyBlock 10261 32 word10261 = true := by decide +kernel
private theorem marked10261 : WiderH2VerifiedChunk.markerOK 10261 32 word10261 residualPacket.indices = true := by decide +kernel
private theorem interval10261 : Claim 10261 10292 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked10261 marked10261
    residualPacket.sound (n-10261) (by omega)
  have hn : 10261+(n-10261)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 9781 10292 := (glue (glue (glue (glue interval9781 interval9813) (glue interval9845 interval9877)) (glue (glue interval9909 interval9941) (glue interval9973 interval10005))) (glue (glue (glue interval10037 interval10069) (glue interval10101 interval10133)) (glue (glue interval10165 interval10197) (glue interval10229 interval10261))))

#print axioms covered
end WiderH2Segment9781
