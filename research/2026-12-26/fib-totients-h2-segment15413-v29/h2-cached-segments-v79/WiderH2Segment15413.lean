import WiderH2AdaptiveDevCore

namespace WiderH2Segment15413
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨15463,274465,true,[3, 7, 185569],[13, 1973, 26321]⟩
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
  ⟨15469,45521,true,[5, 11, 13, 29, 71, 131, 233, 239, 521, 911, 1597, 2081, 2381, 3571, 4421, 9521, 10711, 17291, 24571, 30941],[557, 997, 2417, 30937]⟩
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
  ⟨15485,40037,true,[2, 59, 173, 179, 349, 1069, 3739, 19489],[5, 37, 113, 761, 977, 6521, 29641]⟩,
  ⟨15631,210141,true,[3, 7, 47, 3907, 13679, 42989, 109423],[13, 89, 97, 1217, 1913, 6469]⟩,
  ⟨15775,9209,true,[3, 7, 47, 59, 67, 347, 463, 929, 1597, 2207, 3571, 3943],[5, 3001]⟩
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
  ⟨15785,70345,false,[5, 13, 89, 661, 821, 2789, 27061, 59369],[2, 17, 19, 1753]⟩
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

private def rows4 : List Row := [
  ⟨15884,29205,false,[3, 37, 43, 89, 113, 199, 307, 419, 9349],[2, 5, 17, 61, 6353]⟩,
  ⟨15889,23013,true,[5, 11, 13, 29, 71, 911, 20431],[]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds4 : rows4.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes4 : rows4.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri4 : rows4.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel4 : rows4.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap4 : rows4.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet4 : Packet :=
  ⟨rows4.map Row.n, allCertified rows4 bounds4 primes4 copri4 wheel4 gap4⟩

private def residualPacket : Packet := (unite (unite packet0 packet1) (unite packet2 (unite packet3 packet4)))

private def word15413 : Nat := 1766847065189804408626126708495014447313690925904230291879550226751160325
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15413 : WiderH2Route.verifyBlock 15413 32 word15413 = true := by decide +kernel
private theorem marked15413 : WiderH2VerifiedChunk.markerOK 15413 32 word15413 residualPacket.indices = true := by decide +kernel
private theorem interval15413 : Claim 15413 15444 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15413 marked15413
    residualPacket.sound (n-15413) (by omega)
  have hn : 15413+(n-15413)=n := by omega
  simpa only [hn] using h

private def word15445 : Nat := 4533729756940972102054523808143345286596891527643461666655269964623906866944
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15445 : WiderH2Route.verifyBlock 15445 32 word15445 = true := by decide +kernel
private theorem marked15445 : WiderH2VerifiedChunk.markerOK 15445 32 word15445 residualPacket.indices = true := by decide +kernel
private theorem interval15445 : Claim 15445 15476 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15445 marked15445
    residualPacket.sound (n-15445) (by omega)
  have hn : 15445+(n-15445)=n := by omega
  simpa only [hn] using h

private def word15477 : Nat := 48312224838910086512813062205582102805509200205998680977652732823404544
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15477 : WiderH2Route.verifyBlock 15477 32 word15477 = true := by decide +kernel
private theorem marked15477 : WiderH2VerifiedChunk.markerOK 15477 32 word15477 residualPacket.indices = true := by decide +kernel
private theorem interval15477 : Claim 15477 15508 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15477 marked15477
    residualPacket.sound (n-15477) (by omega)
  have hn : 15477+(n-15477)=n := by omega
  simpa only [hn] using h

private def word15509 : Nat := 1766847489318604058169606007875692897946988519411265733951546737838981121
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15509 : WiderH2Route.verifyBlock 15509 32 word15509 = true := by decide +kernel
private theorem marked15509 : WiderH2VerifiedChunk.markerOK 15509 32 word15509 residualPacket.indices = true := by decide +kernel
private theorem interval15509 : Claim 15509 15540 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15509 marked15509
    residualPacket.sound (n-15509) (by omega)
  have hn : 15509+(n-15509)=n := by omega
  simpa only [hn] using h

private def word15541 : Nat := 2735079283238542362469311125762463133618602122854948044858813779892122945284
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15541 : WiderH2Route.verifyBlock 15541 32 word15541 = true := by decide +kernel
private theorem marked15541 : WiderH2VerifiedChunk.markerOK 15541 32 word15541 residualPacket.indices = true := by decide +kernel
private theorem interval15541 : Claim 15541 15572 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15541 marked15541
    residualPacket.sound (n-15541) (by omega)
  have hn : 15541+(n-15541)=n := by omega
  simpa only [hn] using h

private def word15573 : Nat := 48420064625578836095791451097228532922160011982692522075919084639290880
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15573 : WiderH2Route.verifyBlock 15573 32 word15573 = true := by decide +kernel
private theorem marked15573 : WiderH2VerifiedChunk.markerOK 15573 32 word15573 residualPacket.indices = true := by decide +kernel
private theorem interval15573 : Claim 15573 15604 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15573 marked15573
    residualPacket.sound (n-15573) (by omega)
  have hn : 15573+(n-15573)=n := by omega
  simpa only [hn] using h

private def word15605 : Nat := 8875646538747336848315455811412867780949151617149115770786393977399083017
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15605 : WiderH2Route.verifyBlock 15605 32 word15605 = true := by decide +kernel
private theorem marked15605 : WiderH2VerifiedChunk.markerOK 15605 32 word15605 residualPacket.indices = true := by decide +kernel
private theorem interval15605 : Claim 15605 15636 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15605 marked15605
    residualPacket.sound (n-15605) (by omega)
  have hn : 15605+(n-15605)=n := by omega
  simpa only [hn] using h

private def word15637 : Nat := 3632637807825534964211153051623422787793837540809382169358486494555748698372
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15637 : WiderH2Route.verifyBlock 15637 32 word15637 = true := by decide +kernel
private theorem marked15637 : WiderH2VerifiedChunk.markerOK 15637 32 word15637 residualPacket.indices = true := by decide +kernel
private theorem interval15637 : Claim 15637 15668 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15637 marked15637
    residualPacket.sound (n-15637) (by omega)
  have hn : 15637+(n-15637)=n := by omega
  simpa only [hn] using h

private def word15669 : Nat := 7115808323745543906797570588769393412498611117817070627515746710431268864
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15669 : WiderH2Route.verifyBlock 15669 32 word15669 = true := by decide +kernel
private theorem marked15669 : WiderH2VerifiedChunk.markerOK 15669 32 word15669 residualPacket.indices = true := by decide +kernel
private theorem interval15669 : Claim 15669 15700 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15669 marked15669
    residualPacket.sound (n-15669) (by omega)
  have hn : 15669+(n-15669)=n := by omega
  simpa only [hn] using h

private def word15701 : Nat := 1766847700354594920122580780231878362912956937839919458804373593742966793
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15701 : WiderH2Route.verifyBlock 15701 32 word15701 = true := by decide +kernel
private theorem marked15701 : WiderH2VerifiedChunk.markerOK 15701 32 word15701 residualPacket.indices = true := by decide +kernel
private theorem interval15701 : Claim 15701 15732 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15701 marked15701
    residualPacket.sound (n-15701) (by omega)
  have hn : 15701+(n-15701)=n := by omega
  simpa only [hn] using h

private def word15733 : Nat := 4546097686396889080583482745368591453878654875756236798306328647301121180932
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15733 : WiderH2Route.verifyBlock 15733 32 word15733 = true := by decide +kernel
private theorem marked15733 : WiderH2VerifiedChunk.markerOK 15733 32 word15733 residualPacket.indices = true := by decide +kernel
private theorem interval15733 : Claim 15733 15764 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15733 marked15733
    residualPacket.sound (n-15733) (by omega)
  have hn : 15733+(n-15733)=n := by omega
  simpa only [hn] using h

private def word15765 : Nat := 34616571931997757752703642095324327852204952016430109489929685307555840
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15765 : WiderH2Route.verifyBlock 15765 32 word15765 = true := by decide +kernel
private theorem marked15765 : WiderH2VerifiedChunk.markerOK 15765 32 word15765 residualPacket.indices = true := by decide +kernel
private theorem interval15765 : Claim 15765 15796 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15765 marked15765
    residualPacket.sound (n-15765) (by omega)
  have hn : 15765+(n-15765)=n := by omega
  simpa only [hn] using h

private def word15797 : Nat := 1794454896366296573249231320576925982496084295615257147439776099308208135
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15797 : WiderH2Route.verifyBlock 15797 32 word15797 = true := by decide +kernel
private theorem marked15797 : WiderH2VerifiedChunk.markerOK 15797 32 word15797 residualPacket.indices = true := by decide +kernel
private theorem interval15797 : Claim 15797 15828 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15797 marked15797
    residualPacket.sound (n-15797) (by omega)
  have hn : 15797+(n-15797)=n := by omega
  simpa only [hn] using h

private def word15829 : Nat := 12368118173083420160285662666702994678829882795919895347199798545095854598
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15829 : WiderH2Route.verifyBlock 15829 32 word15829 = true := by decide +kernel
private theorem marked15829 : WiderH2VerifiedChunk.markerOK 15829 32 word15829 residualPacket.indices = true := by decide +kernel
private theorem interval15829 : Claim 15829 15860 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15829 marked15829
    residualPacket.sound (n-15829) (by omega)
  have hn : 15829+(n-15829)=n := by omega
  simpa only [hn] using h

private def word15861 : Nat := 48285264892249191998729835413207851365062013138644242943605868215730176
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15861 : WiderH2Route.verifyBlock 15861 32 word15861 = true := by decide +kernel
private theorem marked15861 : WiderH2VerifiedChunk.markerOK 15861 32 word15861 residualPacket.indices = true := by decide +kernel
private theorem interval15861 : Claim 15861 15892 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15861 marked15861
    residualPacket.sound (n-15861) (by omega)
  have hn : 15861+(n-15861)=n := by omega
  simpa only [hn] using h

private def word15893 : Nat := 1766847065189804408627623286171641294586349767317053347552354700030771207
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked15893 : WiderH2Route.verifyBlock 15893 32 word15893 = true := by decide +kernel
private theorem marked15893 : WiderH2VerifiedChunk.markerOK 15893 32 word15893 residualPacket.indices = true := by decide +kernel
private theorem interval15893 : Claim 15893 15924 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked15893 marked15893
    residualPacket.sound (n-15893) (by omega)
  have hn : 15893+(n-15893)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 15413 15924 := (glue (glue (glue (glue interval15413 interval15445) (glue interval15477 interval15509)) (glue (glue interval15541 interval15573) (glue interval15605 interval15637))) (glue (glue (glue interval15669 interval15701) (glue interval15733 interval15765)) (glue (glue interval15797 interval15829) (glue interval15861 interval15893))))

#print axioms covered
end WiderH2Segment15413
