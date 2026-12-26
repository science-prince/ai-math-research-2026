import WiderH2AdaptiveDevCore

namespace WiderResidualBatch
open WiderResidualData

def rows0 : List Row := [
  ⟨7370,8309,false,[5, 11, 89, 199, 269, 331, 661, 4021],[2, 13, 17, 53, 109, 233, 421, 1637, 2269, 4373]⟩,
  ⟨7424,6869,true,[2, 5, 17, 53, 61, 89, 109, 197, 593, 661, 3001, 4157],[3, 7, 47, 59, 127, 347, 463, 929, 1087, 2207, 4481]⟩,
  ⟨7445,50565,true,[2, 439, 919, 1597, 3469, 3571, 9929],[5]⟩,
  ⟨7489,12077,true,[5, 11, 13, 29, 71, 911, 1499, 2141, 4493],[]⟩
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
  ⟨7625,35857,true,[2, 557, 2417, 2789, 22877],[5, 2441, 3001, 4513, 6101]⟩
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

def residual : Packet := (unite packet0 packet1)

end WiderResidualBatch

namespace WiderH2WindowProd

def word7221 : Nat := 27768745478541421493144940727588117268508047027937338198953002270785536
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7221 : WiderH2Route.verifyBlock 7221 32 word7221 = true := by decide +kernel
private theorem marked7221 : WiderH2VerifiedChunk.markerOK 7221 32 word7221 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7221 : Claim 7221 7252 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7221 marked7221
    WiderResidualBatch.residual.sound (n-7221) (by omega)
  have hn : 7221+(n-7221)=n := by omega
  simpa only [hn] using h

def word7253 : Nat := 1766847065189791854422650089126937452128363834234258057883530210673164289
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7253 : WiderH2Route.verifyBlock 7253 32 word7253 = true := by decide +kernel
private theorem marked7253 : WiderH2VerifiedChunk.markerOK 7253 32 word7253 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7253 : Claim 7253 7284 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7253 marked7253
    WiderResidualBatch.residual.sound (n-7253) (by omega)
  have hn : 7253+(n-7253)=n := by omega
  simpa only [hn] using h

def word7285 : Nat := 2713877226299341345284115681732232298931768359015025153500905431770651952384
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7285 : WiderH2Route.verifyBlock 7285 32 word7285 = true := by decide +kernel
private theorem marked7285 : WiderH2VerifiedChunk.markerOK 7285 32 word7285 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7285 : Claim 7285 7316 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7285 marked7285
    WiderResidualBatch.residual.sound (n-7285) (by omega)
  have hn : 7285+(n-7285)=n := by omega
  simpa only [hn] using h

def word7317 : Nat := 34508732145328958746387453878991457944291692628815124979225340644753408
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7317 : WiderH2Route.verifyBlock 7317 32 word7317 = true := by decide +kernel
private theorem marked7317 : WiderH2VerifiedChunk.markerOK 7317 32 word7317 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7317 : Claim 7317 7348 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7317 marked7317
    WiderResidualBatch.residual.sound (n-7317) (by omega)
  have hn : 7317+(n-7317)=n := by omega
  simpa only [hn] using h

def word7349 : Nat := 1766847067246672551169199093296277549769869996915524065812339035516370945
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7349 : WiderH2Route.verifyBlock 7349 32 word7349 = true := by decide +kernel
private theorem marked7349 : WiderH2VerifiedChunk.markerOK 7349 32 word7349 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7349 : Claim 7349 7380 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7349 marked7349
    WiderResidualBatch.residual.sound (n-7349) (by omega)
  have hn : 7349+(n-7349)=n := by omega
  simpa only [hn] using h

def word7381 : Nat := 2731545589107340089252823324718822325362695480860756693301079647856541828352
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7381 : WiderH2Route.verifyBlock 7381 32 word7381 = true := by decide +kernel
private theorem marked7381 : WiderH2VerifiedChunk.markerOK 7381 32 word7381 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7381 : Claim 7381 7412 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7381 marked7381
    WiderResidualBatch.residual.sound (n-7381) (by omega)
  have hn : 7381+(n-7381)=n := by omega
  simpa only [hn] using h

def word7413 : Nat := 34508732145329056730315251985647938178558490218142164910337957614912512
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7413 : WiderH2Route.verifyBlock 7413 32 word7413 = true := by decide +kernel
private theorem marked7413 : WiderH2VerifiedChunk.markerOK 7413 32 word7413 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7413 : Claim 7413 7444 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7413 marked7413
    WiderResidualBatch.residual.sound (n-7413) (by omega)
  have hn : 7413+(n-7413)=n := by omega
  simpa only [hn] using h

def word7445 : Nat := 1794454053045185837148753206762070823861868144311408363925378272231489791
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7445 : WiderH2Route.verifyBlock 7445 32 word7445 = true := by decide +kernel
private theorem marked7445 : WiderH2VerifiedChunk.markerOK 7445 32 word7445 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7445 : Claim 7445 7476 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7445 marked7445
    WiderResidualBatch.residual.sound (n-7445) (by omega)
  have hn : 7445+(n-7445)=n := by omega
  simpa only [hn] using h

def word7477 : Nat := 1819852665441370564215592064379918676069333648271120090359919434042582500608
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7477 : WiderH2Route.verifyBlock 7477 32 word7477 = true := by decide +kernel
private theorem marked7477 : WiderH2VerifiedChunk.markerOK 7477 32 word7477 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7477 : Claim 7477 7508 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7477 marked7477
    WiderResidualBatch.residual.sound (n-7477) (by omega)
  have hn : 7477+(n-7477)=n := by omega
  simpa only [hn] using h

def word7509 : Nat := 34508732151756809386256069608317581369507063686270986219605952244547584
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7509 : WiderH2Route.verifyBlock 7509 32 word7509 = true := by decide +kernel
private theorem marked7509 : WiderH2VerifiedChunk.markerOK 7509 32 word7509 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7509 : Claim 7509 7540 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7509 marked7509
    WiderResidualBatch.residual.sound (n-7509) (by omega)
  have hn : 7509+(n-7509)=n := by omega
  simpa only [hn] using h

def word7541 : Nat := 1766847068481102269949857311790166779692465604305218932765847698560057345
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7541 : WiderH2Route.verifyBlock 7541 32 word7541 = true := by decide +kernel
private theorem marked7541 : WiderH2VerifiedChunk.markerOK 7541 32 word7541 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7541 : Claim 7541 7572 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7541 marked7541
    WiderResidualBatch.residual.sound (n-7541) (by omega)
  have hn : 7541+(n-7541)=n := by omega
  simpa only [hn] using h

def word7573 : Nat := 3176791049434780735546369685587607077107930946999929428462701091295594545920
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7573 : WiderH2Route.verifyBlock 7573 32 word7573 = true := by decide +kernel
private theorem marked7573 : WiderH2VerifiedChunk.markerOK 7573 32 word7573 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7573 : Claim 7573 7604 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7573 marked7573
    WiderResidualBatch.residual.sound (n-7573) (by omega)
  have hn : 7573+(n-7573)=n := by omega
  simpa only [hn] using h

def word7605 : Nat := 6901746758166801772509392560395295017508125263123602379450446625439744
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7605 : WiderH2Route.verifyBlock 7605 32 word7605 = true := by decide +kernel
private theorem marked7605 : WiderH2VerifiedChunk.markerOK 7605 32 word7605 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7605 : Claim 7605 7636 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7605 marked7605
    WiderResidualBatch.residual.sound (n-7605) (by omega)
  have hn : 7605+(n-7605)=n := by omega
  simpa only [hn] using h

def word7637 : Nat := 1766848331405548713092196105052698723710390776184620025709130063051554821
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7637 : WiderH2Route.verifyBlock 7637 32 word7637 = true := by decide +kernel
private theorem marked7637 : WiderH2VerifiedChunk.markerOK 7637 32 word7637 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7637 : Claim 7637 7668 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7637 marked7637
    WiderResidualBatch.residual.sound (n-7637) (by omega)
  have hn : 7637+(n-7637)=n := by omega
  simpa only [hn] using h

def word7669 : Nat := 1766981864513327020922310797554120547522240313129442717196632059663091206
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7669 : WiderH2Route.verifyBlock 7669 32 word7669 = true := by decide +kernel
private theorem marked7669 : WiderH2VerifiedChunk.markerOK 7669 32 word7669 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7669 : Claim 7669 7700 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7669 marked7669
    WiderResidualBatch.residual.sound (n-7669) (by omega)
  have hn : 7669+(n-7669)=n := by omega
  simpa only [hn] using h

def word7701 : Nat := 55321810972369473443003399601286376399884885777831641778788576413155328
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7701 : WiderH2Route.verifyBlock 7701 32 word7701 = true := by decide +kernel
private theorem marked7701 : WiderH2VerifiedChunk.markerOK 7701 32 word7701 WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval7701 : Claim 7701 7732 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7701 marked7701
    WiderResidualBatch.residual.sound (n-7701) (by omega)
  have hn : 7701+(n-7701)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 7221 7732 := (glue (glue (glue (glue interval7221 interval7253) (glue interval7285 interval7317)) (glue (glue interval7349 interval7381) (glue interval7413 interval7445))) (glue (glue (glue interval7477 interval7509) (glue interval7541 interval7573)) (glue (glue interval7605 interval7637) (glue interval7669 interval7701))))

#print axioms covered
end WiderH2WindowProd
