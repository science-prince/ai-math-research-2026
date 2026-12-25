import WiderH2AdaptiveDevCore

namespace WiderH2Segment11829
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨11864,22705,true,[2, 5, 13, 61, 421, 677, 6781],[3, 7, 11863]⟩,
  ⟨12103,18801,true,[3, 7, 67, 179, 1069, 1597, 3571],[13, 37, 97, 113, 233, 2549, 3457]⟩,
  ⟨12109,18157,true,[5, 11, 13, 29, 71, 911, 3461, 9689],[]⟩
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
  ⟨12125,35817,true,[2, 257, 5417, 6709, 8513],[5, 193, 389, 3001, 3881, 5821, 29101]⟩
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
  ⟨12245,138517,false,[5, 157, 557, 2417, 21701, 97961],[2, 79, 233, 313, 521, 859, 11617, 36739, 61231, 135721]⟩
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

private def word11829 : Nat := 7364271192230004251993517164911573688959162531231309845135878998882058240
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11829 : WiderH2Route.verifyBlock 11829 32 word11829 = true := by decide +kernel
private theorem marked11829 : WiderH2VerifiedChunk.markerOK 11829 32 word11829 residualPacket.indices = true := by decide +kernel
private theorem interval11829 : Claim 11829 11860 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11829 marked11829
    residualPacket.sound (n-11829) (by omega)
  have hn : 11829+(n-11829)=n := by omega
  simpa only [hn] using h

private def word11861 : Nat := 1766847489729980197499530450992003816624976420173982619190569695437193221
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11861 : WiderH2Route.verifyBlock 11861 32 word11861 = true := by decide +kernel
private theorem marked11861 : WiderH2VerifiedChunk.markerOK 11861 32 word11861 residualPacket.indices = true := by decide +kernel
private theorem interval11861 : Claim 11861 11892 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11861 marked11861
    residualPacket.sound (n-11861) (by omega)
  have hn : 11861+(n-11861)=n := by omega
  simpa only [hn] using h

private def word11893 : Nat := 4092017990748844307880189918925929982829519526077692870369644509044452361472
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11893 : WiderH2Route.verifyBlock 11893 32 word11893 = true := by decide +kernel
private theorem marked11893 : WiderH2VerifiedChunk.markerOK 11893 32 word11893 residualPacket.indices = true := by decide +kernel
private theorem interval11893 : Claim 11893 11924 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11893 marked11893
    residualPacket.sound (n-11893) (by omega)
  have hn : 11893+(n-11893)=n := by omega
  simpa only [hn] using h

private def word11925 : Nat := 34616571931997709287184324821904427374947741096693062424117511343636480
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11925 : WiderH2Route.verifyBlock 11925 32 word11925 = true := by decide +kernel
private theorem marked11925 : WiderH2VerifiedChunk.markerOK 11925 32 word11925 residualPacket.indices = true := by decide +kernel
private theorem interval11925 : Claim 11925 11956 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11925 marked11925
    residualPacket.sound (n-11925) (by omega)
  have hn : 11925+(n-11925)=n := by omega
  simpa only [hn] using h

private def word11957 : Nat := 1766847699531811255952546690906060295966637644584999638694175295739592711
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11957 : WiderH2Route.verifyBlock 11957 32 word11957 = true := by decide +kernel
private theorem marked11957 : WiderH2VerifiedChunk.markerOK 11957 32 word11957 residualPacket.indices = true := by decide +kernel
private theorem interval11957 : Claim 11957 11988 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11957 marked11957
    residualPacket.sound (n-11957) (by omega)
  have hn : 11957+(n-11957)=n := by omega
  simpa only [hn] using h

private def word11989 : Nat := 12368118173076992408108626682764863066600426206700304097427082574806649350
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked11989 : WiderH2Route.verifyBlock 11989 32 word11989 = true := by decide +kernel
private theorem marked11989 : WiderH2VerifiedChunk.markerOK 11989 32 word11989 residualPacket.indices = true := by decide +kernel
private theorem interval11989 : Claim 11989 12020 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked11989 marked11989
    residualPacket.sound (n-11989) (by omega)
  have hn : 11989+(n-11989)=n := by omega
  simpa only [hn] using h

private def word12021 : Nat := 69179223559284902489030034863005291115237832550455358570863757447200768
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12021 : WiderH2Route.verifyBlock 12021 32 word12021 = true := by decide +kernel
private theorem marked12021 : WiderH2VerifiedChunk.markerOK 12021 32 word12021 residualPacket.indices = true := by decide +kernel
private theorem interval12021 : Claim 12021 12052 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12021 marked12021
    residualPacket.sound (n-12021) (by omega)
  have hn : 12021+(n-12021)=n := by omega
  simpa only [hn] using h

private def word12053 : Nat := 1766847065189791854422655935133486778403685175086461928710697710506213381
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12053 : WiderH2Route.verifyBlock 12053 32 word12053 = true := by decide +kernel
private theorem marked12053 : WiderH2VerifiedChunk.markerOK 12053 32 word12053 residualPacket.indices = true := by decide +kernel
private theorem interval12053 : Claim 12053 12084 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12053 marked12053
    residualPacket.sound (n-12053) (by omega)
  have hn : 12053+(n-12053)=n := by omega
  simpa only [hn] using h

private def word12085 : Nat := 2720944614558456445600780983047080715999196436016664688023229173826628617472
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12085 : WiderH2Route.verifyBlock 12085 32 word12085 = true := by decide +kernel
private theorem marked12085 : WiderH2VerifiedChunk.markerOK 12085 32 word12085 residualPacket.indices = true := by decide +kernel
private theorem interval12085 : Claim 12085 12116 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12085 marked12085
    residualPacket.sound (n-12085) (by omega)
  have hn : 12085+(n-12085)=n := by omega
  simpa only [hn] using h

private def word12117 : Nat := 48312224838910086321256965603895319122388636553958749796618224630038528
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12117 : WiderH2Route.verifyBlock 12117 32 word12117 = true := by decide +kernel
private theorem marked12117 : WiderH2VerifiedChunk.markerOK 12117 32 word12117 residualPacket.indices = true := by decide +kernel
private theorem interval12117 : Claim 12117 12148 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12117 marked12117
    residualPacket.sound (n-12117) (by omega)
  have hn : 12117+(n-12117)=n := by omega
  simpa only [hn] using h

private def word12149 : Nat := 1766847488495864333712473760159735980905615673822552306920294115503964161
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12149 : WiderH2Route.verifyBlock 12149 32 word12149 = true := by decide +kernel
private theorem marked12149 : WiderH2VerifiedChunk.markerOK 12149 32 word12149 residualPacket.indices = true := by decide +kernel
private theorem interval12149 : Claim 12149 12180 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12149 marked12149
    residualPacket.sound (n-12149) (by omega)
  have hn : 12149+(n-12149)=n := by omega
  simpa only [hn] using h

private def word12181 : Nat := 3639704980405075139215959446142837413041709103490112492158456854037389117188
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12181 : WiderH2Route.verifyBlock 12181 32 word12181 = true := by decide +kernel
private theorem marked12181 : WiderH2VerifiedChunk.markerOK 12181 32 word12181 residualPacket.indices = true := by decide +kernel
private theorem interval12181 : Claim 12181 12212 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12181 marked12181
    residualPacket.sound (n-12181) (by omega)
  have hn : 12181+(n-12181)=n := by omega
  simpa only [hn] using h

private def word12213 : Nat := 34616571931997660055750459492597371878933148892055020265884493390349824
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12213 : WiderH2Route.verifyBlock 12213 32 word12213 = true := by decide +kernel
private theorem marked12213 : WiderH2VerifiedChunk.markerOK 12213 32 word12213 residualPacket.indices = true := by decide +kernel
private theorem interval12213 : Claim 12213 12244 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12213 marked12213
    residualPacket.sound (n-12213) (by omega)
  have hn : 12213+(n-12213)=n := by omega
  simpa only [hn] using h

private def word12245 : Nat := 1794454054690690394469959248917040006419218649294163192811865909066662143
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12245 : WiderH2Route.verifyBlock 12245 32 word12245 = true := by decide +kernel
private theorem marked12245 : WiderH2VerifiedChunk.markerOK 12245 32 word12245 residualPacket.indices = true := by decide +kernel
private theorem interval12245 : Claim 12245 12276 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12245 marked12245
    residualPacket.sound (n-12245) (by omega)
  have hn : 12245+(n-12245)=n := by omega
  simpa only [hn] using h

private def word12277 : Nat := 2735079498916467006349426700645592899631183530852037311585289677338338134276
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12277 : WiderH2Route.verifyBlock 12277 32 word12277 = true := by decide +kernel
private theorem marked12277 : WiderH2VerifiedChunk.markerOK 12277 32 word12277 residualPacket.indices = true := by decide +kernel
private theorem interval12277 : Claim 12277 12308 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12277 marked12277
    residualPacket.sound (n-12277) (by omega)
  have hn : 12277+(n-12277)=n := by omega
  simpa only [hn] using h

private def word12309 : Nat := 34616571938425460697949131464754966417116413483172163061137531455209472
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked12309 : WiderH2Route.verifyBlock 12309 32 word12309 = true := by decide +kernel
private theorem marked12309 : WiderH2VerifiedChunk.markerOK 12309 32 word12309 residualPacket.indices = true := by decide +kernel
private theorem interval12309 : Claim 12309 12340 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked12309 marked12309
    residualPacket.sound (n-12309) (by omega)
  have hn : 12309+(n-12309)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 11829 12340 := (glue (glue (glue (glue interval11829 interval11861) (glue interval11893 interval11925)) (glue (glue interval11957 interval11989) (glue interval12021 interval12053))) (glue (glue (glue interval12085 interval12117) (glue interval12149 interval12181)) (glue (glue interval12213 interval12245) (glue interval12277 interval12309))))

#print axioms covered
end WiderH2Segment11829
