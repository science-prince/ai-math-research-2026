import WiderH2AdaptiveDevCore

namespace WiderH2Segment7733
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨7748,13585,true,[2, 13, 17, 53, 109, 421, 2213, 2789, 8117],[3, 233, 521]⟩,
  ⟨7844,16325,false,[3, 73, 149, 953, 1483, 2221, 2969, 11987],[2, 5, 61, 3137, 8369]⟩,
  ⟨7909,9609,true,[5, 11, 13, 29, 71, 677, 911, 3391, 6781],[89]⟩,
  ⟨8071,237917,true,[3, 7, 2017, 117043],[13, 6917, 20753]⟩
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
  ⟨8095,6921,true,[3, 7, 43, 47, 89, 139, 199, 263, 307, 367, 461, 881, 967, 1409, 2207, 4049, 4969],[5]⟩,
  ⟨8210,26833,true,[2, 13, 137, 421, 829, 1429, 1597, 8693, 18077],[5, 11, 16421]⟩,
  ⟨8225,18237,false,[5, 13, 701, 1973, 3001],[2, 17, 19, 6397]⟩,
  ⟨8227,8513,true,[3, 43, 67, 89, 199, 307, 373, 1597, 1871, 2243, 3571],[37, 113]⟩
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

private def word7733 : Nat := 1766847065189766746015708542403882442606898500179643718260073004999639047
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7733 : WiderH2Route.verifyBlock 7733 32 word7733 = true := by decide +kernel
private theorem marked7733 : WiderH2VerifiedChunk.markerOK 7733 32 word7733 residualPacket.indices = true := by decide +kernel
private theorem interval7733 : Claim 7733 7764 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7733 marked7733
    residualPacket.sound (n-7733) (by omega)
  have hn : 7733+(n-7733)=n := by omega
  simpa only [hn] using h

private def word7765 : Nat := 1816318809552141877559621879421188438161870260831215974155697560040956232960
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7765 : WiderH2Route.verifyBlock 7765 32 word7765 = true := by decide +kernel
private theorem marked7765 : WiderH2VerifiedChunk.markerOK 7765 32 word7765 residualPacket.indices = true := by decide +kernel
private theorem interval7765 : Claim 7765 7796 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7765 marked7765
    residualPacket.sound (n-7765) (by omega)
  have hn : 7765+(n-7765)=n := by omega
  simpa only [hn] using h

private def word7797 : Nat := 75919210226072341470995989052653610658998346461837462756942360673845248
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7797 : WiderH2Route.verifyBlock 7797 32 word7797 = true := by decide +kernel
private theorem marked7797 : WiderH2VerifiedChunk.markerOK 7797 32 word7797 residualPacket.indices = true := by decide +kernel
private theorem interval7797 : Claim 7797 7828 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7797 marked7797
    residualPacket.sound (n-7797) (by omega)
  have hn : 7797+(n-7797)=n := by omega
  simpa only [hn] using h

private def word7829 : Nat := 1766847488495814116897842377875312196638125132683029473786360494517846017
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7829 : WiderH2Route.verifyBlock 7829 32 word7829 = true := by decide +kernel
private theorem marked7829 : WiderH2VerifiedChunk.markerOK 7829 32 word7829 residualPacket.indices = true := by decide +kernel
private theorem interval7829 : Claim 7829 7860 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7829 marked7829
    residualPacket.sound (n-7829) (by omega)
  have hn : 7829+(n-7829)=n := by omega
  simpa only [hn] using h

private def word7861 : Nat := 2724478200848223338058401616735299568736330330631803026915672586057771123968
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7861 : WiderH2Route.verifyBlock 7861 32 word7861 = true := by decide +kernel
private theorem marked7861 : WiderH2VerifiedChunk.markerOK 7861 32 word7861 residualPacket.indices = true := by decide +kernel
private theorem interval7861 : Claim 7861 7892 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7861 marked7861
    residualPacket.sound (n-7861) (by omega)
  have hn : 7861+(n-7861)=n := by omega
  simpa only [hn] using h

private def word7893 : Nat := 34508732145329154810035713409169607598538120450852549722471330251604992
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7893 : WiderH2Route.verifyBlock 7893 32 word7893 = true := by decide +kernel
private theorem marked7893 : WiderH2VerifiedChunk.markerOK 7893 32 word7893 residualPacket.indices = true := by decide +kernel
private theorem interval7893 : Claim 7893 7924 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7893 marked7893
    residualPacket.sound (n-7893) (by omega)
  have hn : 7893+(n-7893)=n := by omega
  simpa only [hn] using h

private def word7925 : Nat := 1794454052222433558488150185684586232583192574907390374051237966448623630
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7925 : WiderH2Route.verifyBlock 7925 32 word7925 = true := by decide +kernel
private theorem marked7925 : WiderH2VerifiedChunk.markerOK 7925 32 word7925 residualPacket.indices = true := by decide +kernel
private theorem interval7925 : Claim 7925 7956 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7925 marked7925
    residualPacket.sound (n-7925) (by omega)
  have hn : 7925+(n-7925)=n := by omega
  simpa only [hn] using h

private def word7957 : Nat := 1816319240911280467062823416025747746150690079430430918561059921970637964544
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7957 : WiderH2Route.verifyBlock 7957 32 word7957 = true := by decide +kernel
private theorem marked7957 : WiderH2VerifiedChunk.markerOK 7957 32 word7957 residualPacket.indices = true := by decide +kernel
private theorem interval7957 : Claim 7957 7988 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7957 marked7957
    residualPacket.sound (n-7957) (by omega)
  have hn : 7957+(n-7957)=n := by omega
  simpa only [hn] using h

private def word7989 : Nat := 34508732151756809098913155695963420427316996095588088078070869286518784
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked7989 : WiderH2Route.verifyBlock 7989 32 word7989 = true := by decide +kernel
private theorem marked7989 : WiderH2VerifiedChunk.markerOK 7989 32 word7989 residualPacket.indices = true := by decide +kernel
private theorem interval7989 : Claim 7989 8020 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked7989 marked7989
    residualPacket.sound (n-7989) (by omega)
  have hn : 7989+(n-7989)=n := by omega
  simpa only [hn] using h

private def word8021 : Nat := 1766847067658061244609426503397545742110707234419445436700544340159037441
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8021 : WiderH2Route.verifyBlock 8021 32 word8021 = true := by decide +kernel
private theorem marked8021 : WiderH2VerifiedChunk.markerOK 8021 32 word8021 residualPacket.indices = true := by decide +kernel
private theorem interval8021 : Claim 8021 8052 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8021 marked8021
    residualPacket.sound (n-8021) (by omega)
  have hn : 8021+(n-8021)=n := by omega
  simpa only [hn] using h

private def word8053 : Nat := 3183858437692251994737673658330702941476978013459020478683061106612532936960
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8053 : WiderH2Route.verifyBlock 8053 32 word8053 = true := by decide +kernel
private theorem marked8053 : WiderH2VerifiedChunk.markerOK 8053 32 word8053 residualPacket.indices = true := by decide +kernel
private theorem interval8053 : Claim 8053 8084 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8053 marked8053
    residualPacket.sound (n-8053) (by omega)
  have hn : 8053+(n-8053)=n := by omega
  simpa only [hn] using h

private def word8085 : Nat := 6901746758166850812004247862954923132762001022775061562187360113852416
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8085 : WiderH2Route.verifyBlock 8085 32 word8085 = true := by decide +kernel
private theorem marked8085 : WiderH2VerifiedChunk.markerOK 8085 32 word8085 residualPacket.indices = true := by decide +kernel
private theorem interval8085 : Claim 8085 8116 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8085 marked8085
    residualPacket.sound (n-8085) (by omega)
  have hn : 8085+(n-8085)=n := by omega
  simpa only [hn] using h

private def word8117 : Nat := 1766847910156382039246573198596711754692597684463673094751709062951403521
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8117 : WiderH2Route.verifyBlock 8117 32 word8117 = true := by decide +kernel
private theorem marked8117 : WiderH2VerifiedChunk.markerOK 8117 32 word8117 residualPacket.indices = true := by decide +kernel
private theorem interval8117 : Claim 8117 8148 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8117 marked8117
    residualPacket.sound (n-8117) (by omega)
  have hn : 8117+(n-8117)=n := by omega
  simpa only [hn] using h

private def word8149 : Nat := 8834370123626864339255500823361760756668877167742522591644081234416503302
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8149 : WiderH2Route.verifyBlock 8149 32 word8149 = true := by decide +kernel
private theorem marked8149 : WiderH2VerifiedChunk.markerOK 8149 32 word8149 residualPacket.indices = true := by decide +kernel
private theorem interval8149 : Claim 8149 8180 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8149 marked8149
    residualPacket.sound (n-8149) (by omega)
  have hn : 8149+(n-8149)=n := by omega
  simpa only [hn] using h

private def word8181 : Nat := 1760053158629638704898370146256629521270493757861187274698736493171638272
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8181 : WiderH2Route.verifyBlock 8181 32 word8181 = true := by decide +kernel
private theorem marked8181 : WiderH2VerifiedChunk.markerOK 8181 32 word8181 residualPacket.indices = true := by decide +kernel
private theorem interval8181 : Claim 8181 8212 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8181 marked8181
    residualPacket.sound (n-8181) (by omega)
  have hn : 8181+(n-8181)=n := by omega
  simpa only [hn] using h

private def word8213 : Nat := 1766847065189791854422650089126937453400496213159603809162190749589438469
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8213 : WiderH2Route.verifyBlock 8213 32 word8213 = true := by decide +kernel
private theorem marked8213 : WiderH2VerifiedChunk.markerOK 8213 32 word8213 residualPacket.indices = true := by decide +kernel
private theorem interval8213 : Claim 8213 8244 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8213 marked8213
    residualPacket.sound (n-8213) (by omega)
  have hn : 8213+(n-8213)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 7733 8244 := (glue (glue (glue (glue interval7733 interval7765) (glue interval7797 interval7829)) (glue (glue interval7861 interval7893) (glue interval7925 interval7957))) (glue (glue (glue interval7989 interval8021) (glue interval8053 interval8085)) (glue (glue interval8117 interval8149) (glue interval8181 interval8213))))

#print axioms covered
end WiderH2Segment7733
