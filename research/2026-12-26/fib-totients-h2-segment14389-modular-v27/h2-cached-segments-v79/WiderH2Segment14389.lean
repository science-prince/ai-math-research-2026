import WiderH2AdaptiveDevCore

namespace WiderH2Segment14389
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨14390,49557,true,[2, 17, 53, 109, 233, 2213, 2789, 8117, 29717],[5, 11, 2879]⟩,
  ⟨14559,7993,true,[3, 5, 7, 11, 13, 29, 41, 47, 71, 103, 131, 223, 233, 281, 449, 521, 727, 911, 1601, 2081, 2161, 2207, 3041, 3121, 3329, 7489],[2, 137, 829]⟩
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
  ⟨14564,197513,false,[3, 43, 89, 199, 307, 14563, 29129, 65537],[2, 5, 61, 52433, 104869]⟩,
  ⟨14624,10589,true,[2, 5, 17, 61, 233, 1301, 2341, 3001, 9001],[3, 7, 47, 2207, 6397]⟩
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
  ⟨14791,454213,true,[3, 7, 3697, 6709, 144481],[13]⟩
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

private def word14389 : Nat := 8834370123633292091432536795926509935671147508209672168498605653324005126
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14389 : WiderH2Route.verifyBlock 14389 32 word14389 = true := by decide +kernel
private theorem marked14389 : WiderH2VerifiedChunk.markerOK 14389 32 word14389 residualPacket.indices = true := by decide +kernel
private theorem interval14389 : Claim 14389 14420 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14389 marked14389
    residualPacket.sound (n-14389) (by omega)
  have hn : 14389+(n-14389)=n := by omega
  simpa only [hn] using h

private def word14421 : Nat := 55429650759038076385314721932707731028148993420728542195943011409526784
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14421 : WiderH2Route.verifyBlock 14421 32 word14421 = true := by decide +kernel
private theorem marked14421 : WiderH2VerifiedChunk.markerOK 14421 32 word14421 residualPacket.indices = true := by decide +kernel
private theorem interval14421 : Claim 14421 14452 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14421 marked14421
    residualPacket.sound (n-14421) (by omega)
  have hn : 14421+(n-14421)=n := by omega
  simpa only [hn] using h

private def word14453 : Nat := 1766847065189804408627623286171641297213651423138547972471388427065360389
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14453 : WiderH2Route.verifyBlock 14453 32 word14453 = true := by decide +kernel
private theorem marked14453 : WiderH2VerifiedChunk.markerOK 14453 32 word14453 residualPacket.indices = true := by decide +kernel
private theorem interval14453 : Claim 14453 14484 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14453 marked14453
    residualPacket.sound (n-14453) (by omega)
  have hn : 14453+(n-14453)=n := by omega
  simpa only [hn] using h

private def word14485 : Nat := 2724478362607914627191160610023791217380217145446902508252537234269421963008
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14485 : WiderH2Route.verifyBlock 14485 32 word14485 = true := by decide +kernel
private theorem marked14485 : WiderH2VerifiedChunk.markerOK 14485 32 word14485 residualPacket.indices = true := by decide +kernel
private theorem interval14485 : Claim 14485 14516 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14485 marked14485
    residualPacket.sound (n-14485) (by omega)
  have hn : 14485+(n-14485)=n := by omega
  simpa only [hn] using h

private def word14517 : Nat := 62115717532491214087691342939960139127920640261749139313259137504182272
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14517 : WiderH2Route.verifyBlock 14517 32 word14517 = true := by decide +kernel
private theorem marked14517 : WiderH2VerifiedChunk.markerOK 14517 32 word14517 residualPacket.indices = true := by decide +kernel
private theorem interval14517 : Claim 14517 14548 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14517 marked14517
    residualPacket.sound (n-14517) (by omega)
  have hn : 14517+(n-14517)=n := by omega
  simpa only [hn] using h

private def word14549 : Nat := 1766847489318604058170357219717629758201528246770009944428812209551376385
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14549 : WiderH2Route.verifyBlock 14549 32 word14549 = true := by decide +kernel
private theorem marked14549 : WiderH2VerifiedChunk.markerOK 14549 32 word14549 residualPacket.indices = true := by decide +kernel
private theorem interval14549 : Claim 14549 14580 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14549 marked14549
    residualPacket.sound (n-14549) (by omega)
  have hn : 14549+(n-14549)=n := by omega
  simpa only [hn] using h

private def word14581 : Nat := 2728011894977783320593656729717336489692170062197310373902075318749158704900
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14581 : WiderH2Route.verifyBlock 14581 32 word14581 = true := by decide +kernel
private theorem marked14581 : WiderH2VerifiedChunk.markerOK 14581 32 word14581 residualPacket.indices = true := by decide +kernel
private theorem interval14581 : Claim 14581 14612 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14581 marked14581
    residualPacket.sound (n-14581) (by omega)
  have hn : 14581+(n-14581)=n := by omega
  simpa only [hn] using h

private def word14613 : Nat := 48420064625578884944083893193814483556742735182496304676394959707899392
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14613 : WiderH2Route.verifyBlock 14613 32 word14613 = true := by decide +kernel
private theorem marked14613 : WiderH2VerifiedChunk.markerOK 14613 32 word14613 residualPacket.indices = true := by decide +kernel
private theorem interval14613 : Claim 14613 14644 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14613 marked14613
    residualPacket.sound (n-14613) (by omega)
  have hn : 14613+(n-14613)=n := by omega
  simpa only [hn] using h

private def word14645 : Nat := 8861842312158723155482691498572058309476308612165323551827835681008975886
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14645 : WiderH2Route.verifyBlock 14645 32 word14645 = true := by decide +kernel
private theorem marked14645 : WiderH2VerifiedChunk.markerOK 14645 32 word14645 residualPacket.indices = true := by decide +kernel
private theorem interval14645 : Claim 14645 14676 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14645 marked14645
    residualPacket.sound (n-14645) (by omega)
  have hn : 14645+(n-14645)=n := by omega
  simpa only [hn] using h

private def word14677 : Nat := 2724478416527799914248015433621686473140968043796321894198111474343215367428
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14677 : WiderH2Route.verifyBlock 14677 32 word14677 = true := by decide +kernel
private theorem marked14677 : WiderH2VerifiedChunk.markerOK 14677 32 word14677 residualPacket.indices = true := by decide +kernel
private theorem interval14677 : Claim 14677 14708 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14677 marked14677
    residualPacket.sound (n-14677) (by omega)
  have hn : 14677+(n-14677)=n := by omega
  simpa only [hn] using h

private def word14709 : Nat := 7115808323748757786525765478966166356078490125070242254581899304730951680
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14709 : WiderH2Route.verifyBlock 14709 32 word14709 = true := by decide +kernel
private theorem marked14709 : WiderH2VerifiedChunk.markerOK 14709 32 word14709 residualPacket.indices = true := by decide +kernel
private theorem interval14709 : Claim 14709 14740 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14709 marked14709
    residualPacket.sound (n-14709) (by omega)
  have hn : 14709+(n-14709)=n := by omega
  simpa only [hn] using h

private def word14741 : Nat := 1766847489730042968516136028961328749597785999785170125802519351557423105
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14741 : WiderH2Route.verifyBlock 14741 32 word14741 = true := by decide +kernel
private theorem marked14741 : WiderH2VerifiedChunk.markerOK 14741 32 word14741 residualPacket.indices = true := by decide +kernel
private theorem interval14741 : Claim 14741 14772 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14741 marked14741
    residualPacket.sound (n-14741) (by omega)
  have hn : 14741+(n-14741)=n := by omega
  simpa only [hn] using h

private def word14773 : Nat := 3180324905324027173846048292396764604687906809910314990932819855476286031108
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14773 : WiderH2Route.verifyBlock 14773 32 word14773 = true := by decide +kernel
private theorem marked14773 : WiderH2VerifiedChunk.markerOK 14773 32 word14773 residualPacket.indices = true := by decide +kernel
private theorem interval14773 : Claim 14773 14804 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14773 marked14773
    residualPacket.sound (n-14773) (by omega)
  have hn : 14773+(n-14773)=n := by omega
  simpa only [hn] using h

private def word14805 : Nat := 34508732145329106536432022140221594334195314287385054025594801362108416
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14805 : WiderH2Route.verifyBlock 14805 32 word14805 = true := by decide +kernel
private theorem marked14805 : WiderH2VerifiedChunk.markerOK 14805 32 word14805 residualPacket.indices = true := by decide +kernel
private theorem interval14805 : Claim 14805 14836 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14805 marked14805
    residualPacket.sound (n-14805) (by omega)
  have hn : 14805+(n-14805)=n := by omega
  simpa only [hn] using h

private def word14837 : Nat := 1766847910979159426314871901242462886660403808360649475262903905842954247
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14837 : WiderH2Route.verifyBlock 14837 32 word14837 = true := by decide +kernel
private theorem marked14837 : WiderH2VerifiedChunk.markerOK 14837 32 word14837 residualPacket.indices = true := by decide +kernel
private theorem interval14837 : Claim 14837 14868 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14837 marked14837
    residualPacket.sound (n-14837) (by omega)
  have hn : 14837+(n-14837)=n := by omega
  simpa only [hn] using h

private def word14869 : Nat := 12368118173083420160285662678165576349745195971734607989615257149463857158
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14869 : WiderH2Route.verifyBlock 14869 32 word14869 = true := by decide +kernel
private theorem marked14869 : WiderH2VerifiedChunk.markerOK 14869 32 word14869 residualPacket.indices = true := by decide +kernel
private theorem interval14869 : Claim 14869 14900 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14869 marked14869
    residualPacket.sound (n-14869) (by omega)
  have hn : 14869+(n-14869)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 14389 14900 := (glue (glue (glue (glue interval14389 interval14421) (glue interval14453 interval14485)) (glue (glue interval14517 interval14549) (glue interval14581 interval14613))) (glue (glue (glue interval14645 interval14677) (glue interval14709 interval14741)) (glue (glue interval14773 interval14805) (glue interval14837 interval14869))))

#print axioms covered
end WiderH2Segment14389
