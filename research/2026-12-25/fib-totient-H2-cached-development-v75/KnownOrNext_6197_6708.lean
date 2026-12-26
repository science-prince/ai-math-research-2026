import WiderH2AdaptiveDevCore

namespace WiderResidualBatch
open WiderResidualData

def rows0 : List Row := [
  ⟨6223,31237,false,[13, 97, 1777, 5333, 27941],[3, 7, 47, 2333]⟩,
  ⟨6229,12125,true,[5, 11, 13, 29, 71, 179, 911, 1069],[]⟩,
  ⟨6236,79581,true,[2, 13, 17, 53, 89, 109, 197, 421, 593, 2269, 4157, 4373, 12473, 19441, 19801, 38933],[3, 3119]⟩,
  ⟨6344,8365,true,[2, 5, 17, 53, 61, 109],[3, 7, 103, 233, 487, 521, 4513, 4759, 6343]⟩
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

def packet0 : Packet :=
  ⟨rows0.map Row.n, allCertified rows0 bounds0 primes0 copri0 wheel0 gap0⟩
def rows1 : List Row := [
  ⟨6391,56353,false,[13, 89, 11621],[3, 7, 67, 563, 1597, 3571, 5641, 18049, 23971]⟩,
  ⟨6524,55513,true,[2, 5, 17, 61, 173, 2089, 3001, 6961, 20357, 36017, 40193],[3, 13, 29, 281, 13049]⟩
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

def packet1 : Packet :=
  ⟨rows1.map Row.n, allCertified rows1 bounds1 primes1 copri1 wheel1 gap1⟩
def rows2 : List Row := [
  ⟨6644,104549,false,[3, 43, 89, 199, 307, 1511, 5737, 46507],[2, 5, 61, 2657, 8861, 104549]⟩,
  ⟨6665,65745,false,[5, 557, 2417, 21701],[2, 89, 199, 809, 7879, 9901, 19801]⟩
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

def packet2 : Packet :=
  ⟨rows2.map Row.n, allCertified rows2 bounds2 primes2 copri2 wheel2 gap2⟩

def residual : Packet := (unite packet0 (unite packet1 packet2))

end WiderResidualBatch

namespace WiderH2WindowProd

def word6197 : Nat := 1766847590928497918548728846478078926047064320542906161150183646049665029
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6197 : WiderH2Route.verifyBlock 6197 32 word6197 = true := by decide +kernel
private theorem marked6197 : WiderH2VerifiedChunk.markerOK 6197 32 word6197 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6197 : Claim 6197 6228 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6197 marked6197
    WiderResidualBatch.residual.sound (n-6197) (by omega)
  have hn : 6197+(n-6197)=n := by omega
  simpa only [hn] using h

def word6229 : Nat := 1766874024726658418363132129449171659167218360145608063196518939313046783
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6229 : WiderH2Route.verifyBlock 6229 32 word6229 = true := by decide +kernel
private theorem marked6229 : WiderH2VerifiedChunk.markerOK 6229 32 word6229 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6229 : Claim 6229 6260 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6229 marked6229
    WiderResidualBatch.residual.sound (n-6229) (by omega)
  have hn : 6229+(n-6229)=n := by omega
  simpa only [hn] using h

def word6261 : Nat := 55321810972369473443003399511909171033898872715977669249960806715555840
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6261 : WiderH2Route.verifyBlock 6261 32 word6261 = true := by decide +kernel
private theorem marked6261 : WiderH2VerifiedChunk.markerOK 6261 32 word6261 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6261 : Claim 6261 6292 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6261 marked6261
    WiderResidualBatch.residual.sound (n-6261) (by omega)
  have hn : 6261+(n-6261)=n := by omega
  simpa only [hn] using h

def word6293 : Nat := 1766847065189766746015708542403882108949902053818951325473608889140510725
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6293 : WiderH2Route.verifyBlock 6293 32 word6293 = true := by decide +kernel
private theorem marked6293 : WiderH2VerifiedChunk.markerOK 6293 32 word6293 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6293 : Claim 6293 6324 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6293 marked6293
    WiderResidualBatch.residual.sound (n-6293) (by omega)
  have hn : 6293+(n-6293)=n := by omega
  simpa only [hn] using h

def word6325 : Nat := 7067415219069871205741262585615938369051007094554738728115321864097628416
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6325 : WiderH2Route.verifyBlock 6325 32 word6325 = true := by decide +kernel
private theorem marked6325 : WiderH2VerifiedChunk.markerOK 6325 32 word6325 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6325 : Claim 6325 6356 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6325 marked6325
    WiderResidualBatch.residual.sound (n-6325) (by omega)
  have hn : 6325+(n-6325)=n := by omega
  simpa only [hn] using h

def word6357 : Nat := 34508732145328958363263568662519243354704935841237884414766184157741056
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6357 : WiderH2Route.verifyBlock 6357 32 word6357 = true := by decide +kernel
private theorem marked6357 : WiderH2VerifiedChunk.markerOK 6357 32 word6357 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6357 : Claim 6357 6388 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6357 marked6357
    WiderResidualBatch.residual.sound (n-6357) (by omega)
  have hn : 6357+(n-6357)=n := by omega
  simpa only [hn] using h

def word6389 : Nat := 1766847066423920272415431188845497219701808894193396494739158211101655041
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6389 : WiderH2Route.verifyBlock 6389 32 word6389 = true := by decide +kernel
private theorem marked6389 : WiderH2VerifiedChunk.markerOK 6389 32 word6389 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6389 : Claim 6389 6420 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6389 marked6389
    WiderResidualBatch.residual.sound (n-6389) (by omega)
  have hn : 6389+(n-6389)=n := by omega
  simpa only [hn] using h

def word6421 : Nat := 2724478200848220124182313098754748484812145648306597982509972406397552297216
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6421 : WiderH2Route.verifyBlock 6421 32 word6421 = true := by decide +kernel
private theorem marked6421 : WiderH2VerifiedChunk.markerOK 6421 32 word6421 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6421 : Claim 6421 6452 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6421 marked6421
    WiderResidualBatch.residual.sound (n-6421) (by omega)
  have hn : 6421+(n-6421)=n := by omega
  simpa only [hn] using h

def word6453 : Nat := 48312224838910183922066724500453322677410208926792289888323764744159232
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6453 : WiderH2Route.verifyBlock 6453 32 word6453 = true := by decide +kernel
private theorem marked6453 : WiderH2VerifiedChunk.markerOK 6453 32 word6453 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6453 : Claim 6453 6484 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6453 marked6453
    WiderResidualBatch.residual.sound (n-6453) (by omega)
  have hn : 6453+(n-6453)=n := by omega
  simpa only [hn] using h

def word6485 : Nat := 1794454052222433558487401896846272810268303100838900326631052143669739535
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6485 : WiderH2Route.verifyBlock 6485 32 word6485 = true := by decide +kernel
private theorem marked6485 : WiderH2VerifiedChunk.markerOK 6485 32 word6485 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6485 : Claim 6485 6516 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6485 marked6485
    WiderResidualBatch.residual.sound (n-6485) (by omega)
  have hn : 6485+(n-6485)=n := by omega
  simpa only [hn] using h

def word6517 : Nat := 1819852638481420683188863751709605743661887690828839167769161575052272207104
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6517 : WiderH2Route.verifyBlock 6517 32 word6517 = true := by decide +kernel
private theorem marked6517 : WiderH2VerifiedChunk.markerOK 6517 32 word6517 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6517 : Claim 6517 6548 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6517 marked6517
    WiderResidualBatch.residual.sound (n-6517) (by omega)
  have hn : 6517+(n-6517)=n := by omega
  simpa only [hn] using h

def word6549 : Nat := 34508732145329106153296444910649371391714113382475047653936855804608512
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6549 : WiderH2Route.verifyBlock 6549 32 word6549 = true := by decide +kernel
private theorem marked6549 : WiderH2VerifiedChunk.markerOK 6549 32 word6549 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6549 : Claim 6549 6580 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6549 marked6549
    WiderResidualBatch.residual.sound (n-6549) (by omega)
  have hn : 6549+(n-6549)=n := by omega
  simpa only [hn] using h

def word6581 : Nat := 1766847066835308965948823482320061150821647071298357791569343041650491397
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6581 : WiderH2Route.verifyBlock 6581 32 word6581 = true := by decide +kernel
private theorem marked6581 : WiderH2VerifiedChunk.markerOK 6581 32 word6581 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6581 : Claim 6581 6612 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6581 marked6581
    WiderResidualBatch.residual.sound (n-6581) (by omega)
  have hn : 6581+(n-6581)=n := by omega
  simpa only [hn] using h

def word6613 : Nat := 115350377498083199547573440206711907442271068302580526177258146189938375262464
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6613 : WiderH2Route.verifyBlock 6613 32 word6613 = true := by decide +kernel
private theorem marked6613 : WiderH2VerifiedChunk.markerOK 6613 32 word6613 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6613 : Claim 6613 6644 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6613 marked6613
    WiderResidualBatch.residual.sound (n-6613) (by omega)
  have hn : 6613+(n-6613)=n := by omega
  simpa only [hn] using h

def word6645 : Nat := 6901746758166899852224007977456454523581383374995749745118828405260288
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6645 : WiderH2Route.verifyBlock 6645 32 word6645 = true := by decide +kernel
private theorem marked6645 : WiderH2VerifiedChunk.markerOK 6645 32 word6645 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6645 : Claim 6645 6676 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6645 marked6645
    WiderResidualBatch.residual.sound (n-6645) (by omega)
  have hn : 6645+(n-6645)=n := by omega
  simpa only [hn] using h

def word6677 : Nat := 1766847910156382038862701024542274561443590715122888888401079709579935745
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked6677 : WiderH2Route.verifyBlock 6677 32 word6677 = true := by decide +kernel
private theorem marked6677 : WiderH2VerifiedChunk.markerOK 6677 32 word6677 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval6677 : Claim 6677 6708 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked6677 marked6677
    WiderResidualBatch.residual.sound (n-6677) (by omega)
  have hn : 6677+(n-6677)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 6197 6708 := (glue (glue (glue (glue interval6197 interval6229) (glue interval6261 interval6293)) (glue (glue interval6325 interval6357) (glue interval6389 interval6421))) (glue (glue (glue interval6453 interval6485) (glue interval6517 interval6549)) (glue (glue interval6581 interval6613) (glue interval6645 interval6677))))

#print axioms covered
end WiderH2WindowProd
