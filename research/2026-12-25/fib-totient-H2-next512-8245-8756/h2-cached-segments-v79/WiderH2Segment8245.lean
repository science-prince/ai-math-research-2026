import WiderH2AdaptiveDevCore

namespace WiderH2Segment8245
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨8329,28633,true,[5, 11, 13, 29, 71, 97, 239, 491, 911, 1471, 1597, 2381, 3571, 9521, 10711, 16661],[16657]⟩,
  ⟨8407,202337,true,[3, 7],[13, 201769]⟩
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
  ⟨8465,53941,true,[2, 499, 919, 1597, 3469, 3571],[5, 44017]⟩,
  ⟨8743,218913,true,[3, 7, 17489, 72139],[13, 182353]⟩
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
  ⟨8749,28437,true,[5, 11, 13, 29, 71, 101, 151, 251, 701, 911, 3001],[233, 17497]⟩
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

private def word8245 : Nat := 1816318809552138638575126419928212843648759285570707485501068871467863650048
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8245 : WiderH2Route.verifyBlock 8245 32 word8245 = true := by decide +kernel
private theorem marked8245 : WiderH2VerifiedChunk.markerOK 8245 32 word8245 residualPacket.indices = true := by decide +kernel
private theorem interval8245 : Claim 8245 8276 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8245 marked8245
    residualPacket.sound (n-8245) (by omega)
  have hn : 8245+(n-8245)=n := by omega
  simpa only [hn] using h

private def word8277 : Nat := 34508732145328958746381607872442134332618877887066574228611922927878144
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8277 : WiderH2Route.verifyBlock 8277 32 word8277 = true := by decide +kernel
private theorem marked8277 : WiderH2VerifiedChunk.markerOK 8277 32 word8277 residualPacket.indices = true := by decide +kernel
private theorem interval8277 : Claim 8277 8308 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8277 marked8277
    residualPacket.sound (n-8277) (by omega)
  have hn : 8277+(n-8277)=n := by omega
  simpa only [hn] using h

private def word8309 : Nat := 1766847488495814116897458002944693839501325421432810119548562140777873409
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8309 : WiderH2Route.verifyBlock 8309 32 word8309 = true := by decide +kernel
private theorem marked8309 : WiderH2VerifiedChunk.markerOK 8309 32 word8309 residualPacket.indices = true := by decide +kernel
private theorem interval8309 : Claim 8309 8340 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8309 marked8309
    residualPacket.sound (n-8309) (by omega)
  have hn : 8309+(n-8309)=n := by omega
  simpa only [hn] using h

private def word8341 : Nat := 15901650542960160807206548096405482611668049037725310262183913872722756864
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8341 : WiderH2Route.verifyBlock 8341 32 word8341 = true := by decide +kernel
private theorem marked8341 : WiderH2VerifiedChunk.markerOK 8341 32 word8341 residualPacket.indices = true := by decide +kernel
private theorem interval8341 : Claim 8341 8372 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8341 marked8341
    residualPacket.sound (n-8341) (by omega)
  have hn : 8341+(n-8341)=n := by omega
  simpa only [hn] using h

private def word8373 : Nat := 34508732145329105770181328703915391063172504075264892892055392661603328
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8373 : WiderH2Route.verifyBlock 8373 32 word8373 = true := by decide +kernel
private theorem marked8373 : WiderH2VerifiedChunk.markerOK 8373 32 word8373 residualPacket.indices = true := by decide +kernel
private theorem interval8373 : Claim 8373 8404 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8373 marked8373
    residualPacket.sound (n-8373) (by omega)
  have hn : 8373+(n-8373)=n := by omega
  simpa only [hn] using h

private def word8405 : Nat := 1794454053045185837148753206762070823861868144311408400818866419666976775
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8405 : WiderH2Route.verifyBlock 8405 32 word8405 = true := by decide +kernel
private theorem marked8405 : WiderH2VerifiedChunk.markerOK 8405 32 word8405 residualPacket.indices = true := by decide +kernel
private theorem interval8405 : Claim 8405 8436 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8405 marked8405
    residualPacket.sound (n-8405) (by omega)
  have hn : 8405+(n-8405)=n := by omega
  simpa only [hn] using h

private def word8437 : Nat := 2735086131063347100298409247162503513370626235690322906038389561254805243136
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8437 : WiderH2Route.verifyBlock 8437 32 word8437 = true := by decide +kernel
private theorem marked8437 : WiderH2VerifiedChunk.markerOK 8437 32 word8437 residualPacket.indices = true := by decide +kernel
private theorem interval8437 : Claim 8437 8468 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8437 marked8437
    residualPacket.sound (n-8437) (by omega)
  have hn : 8437+(n-8437)=n := by omega
  simpa only [hn] using h

private def word8469 : Nat := 7115754403852209556286562004422365573903502075831249774819780722511904768
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8469 : WiderH2Route.verifyBlock 8469 32 word8469 = true := by decide +kernel
private theorem marked8469 : WiderH2VerifiedChunk.markerOK 8469 32 word8469 residualPacket.indices = true := by decide +kernel
private theorem interval8469 : Claim 8469 8500 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8469 marked8469
    residualPacket.sound (n-8469) (by omega)
  have hn : 8469+(n-8469)=n := by omega
  simpa only [hn] using h

private def word8501 : Nat := 1766847067658061244609426503397545742100322323789725761279621120794361861
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8501 : WiderH2Route.verifyBlock 8501 32 word8501 = true := by decide +kernel
private theorem marked8501 : WiderH2VerifiedChunk.markerOK 8501 32 word8501 residualPacket.indices = true := by decide +kernel
private theorem interval8501 : Claim 8501 8532 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8501 marked8501
    residualPacket.sound (n-8501) (by omega)
  have hn : 8501+(n-8501)=n := by omega
  simpa only [hn] using h

private def word8533 : Nat := 4084950602488904779298700666351770721824293181984895742277740028683674976512
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8533 : WiderH2Route.verifyBlock 8533 32 word8533 = true := by decide +kernel
private theorem marked8533 : WiderH2VerifiedChunk.markerOK 8533 32 word8533 residualPacket.indices = true := by decide +kernel
private theorem interval8533 : Claim 8533 8564 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8533 marked8533
    residualPacket.sound (n-8533) (by omega)
  have hn : 8533+(n-8533)=n := by omega
  simpa only [hn] using h

private def word8565 : Nat := 6901746758166854643243100027851974165226930967745666073203633838686208
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8565 : WiderH2Route.verifyBlock 8565 32 word8565 = true := by decide +kernel
private theorem marked8565 : WiderH2VerifiedChunk.markerOK 8565 32 word8565 residualPacket.indices = true := by decide +kernel
private theorem interval8565 : Claim 8565 8596 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8565 marked8565
    residualPacket.sound (n-8565) (by omega)
  have hn : 8565+(n-8565)=n := by omega
  simpa only [hn] using h

private def word8597 : Nat := 1766847488084463085974099500630992668395553549389222035371739330669248517
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8597 : WiderH2Route.verifyBlock 8597 32 word8597 = true := by decide +kernel
private theorem marked8597 : WiderH2VerifiedChunk.markerOK 8597 32 word8597 residualPacket.indices = true := by decide +kernel
private theorem interval8597 : Claim 8597 8628 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8597 marked8597
    residualPacket.sound (n-8597) (by omega)
  have hn : 8597+(n-8597)=n := by omega
  simpa only [hn] using h

private def word8629 : Nat := 8834262283840195736696322155301410636451940211802194288708876927821155078
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8629 : WiderH2Route.verifyBlock 8629 32 word8629 = true := by decide +kernel
private theorem marked8629 : WiderH2VerifiedChunk.markerOK 8629 32 word8629 residualPacket.indices = true := by decide +kernel
private theorem interval8629 : Claim 8629 8660 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8629 marked8629
    residualPacket.sound (n-8629) (by omega)
  have hn : 8629+(n-8629)=n := by omega
  simpa only [hn] using h

private def word8661 : Nat := 41572238172122647339291011369120113207040945510167403225560550320701440
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8661 : WiderH2Route.verifyBlock 8661 32 word8661 = true := by decide +kernel
private theorem marked8661 : WiderH2VerifiedChunk.markerOK 8661 32 word8661 residualPacket.indices = true := by decide +kernel
private theorem interval8661 : Claim 8661 8692 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8661 marked8661
    residualPacket.sound (n-8661) (by omega)
  have hn : 8661+(n-8661)=n := by omega
  simpa only [hn] using h

private def word8693 : Nat := 1766847065189791854422650089126937446806260108833206783223100367320776705
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8693 : WiderH2Route.verifyBlock 8693 32 word8693 = true := by decide +kernel
private theorem marked8693 : WiderH2VerifiedChunk.markerOK 8693 32 word8693 residualPacket.indices = true := by decide +kernel
private theorem interval8693 : Claim 8693 8724 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8693 marked8693
    residualPacket.sound (n-8693) (by omega)
  have hn : 8693+(n-8693)=n := by omega
  simpa only [hn] using h

private def word8725 : Nat := 3625570311724986008471340785446903911498097964980733626577700584796985492736
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8725 : WiderH2Route.verifyBlock 8725 32 word8725 = true := by decide +kernel
private theorem marked8725 : WiderH2VerifiedChunk.markerOK 8725 32 word8725 residualPacket.indices = true := by decide +kernel
private theorem interval8725 : Claim 8725 8756 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8725 marked8725
    residualPacket.sound (n-8725) (by omega)
  have hn : 8725+(n-8725)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 8245 8756 := (glue (glue (glue (glue interval8245 interval8277) (glue interval8309 interval8341)) (glue (glue interval8373 interval8405) (glue interval8437 interval8469))) (glue (glue (glue interval8501 interval8533) (glue interval8565 interval8597)) (glue (glue interval8629 interval8661) (glue interval8693 interval8725))))

#print axioms covered
end WiderH2Segment8245
