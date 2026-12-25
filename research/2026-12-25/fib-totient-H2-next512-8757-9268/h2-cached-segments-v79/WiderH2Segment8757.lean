import WiderH2AdaptiveDevCore

namespace WiderH2Segment8757
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨8815,7005,true,[3, 7, 37, 47, 59, 113, 347, 463, 929, 2203, 4409],[5, 821, 2789]⟩,
  ⟨8990,23093,true,[2, 17, 53, 73, 109, 149, 1997, 2221, 2269, 4373, 12653, 19441],[5, 11, 59, 311, 557, 2417, 10789, 17981, 19489, 21701]⟩,
  ⟨9164,18373,false,[3, 59, 157, 347, 18329],[2, 5, 61, 233]⟩,
  ⟨9169,14069,true,[5, 11, 13, 29, 71, 911, 1049, 2621],[953]⟩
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

private def word8757 : Nat := 34508732145328958746381607872442134332618877889484296740632665310429184
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8757 : WiderH2Route.verifyBlock 8757 32 word8757 = true := by decide +kernel
private theorem marked8757 : WiderH2VerifiedChunk.markerOK 8757 32 word8757 residualPacket.indices = true := by decide +kernel
private theorem interval8757 : Claim 8757 8788 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8757 marked8757
    residualPacket.sound (n-8757) (by omega)
  have hn : 8757+(n-8757)=n := by omega
  simpa only [hn] using h

private def word8789 : Nat := 1766847169679343798539549807200884262949442322312207803147244803606249473
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8789 : WiderH2Route.verifyBlock 8789 32 word8789 = true := by decide +kernel
private theorem marked8789 : WiderH2VerifiedChunk.markerOK 8789 32 word8789 residualPacket.indices = true := by decide +kernel
private theorem interval8789 : Claim 8789 8820 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8789 marked8789
    residualPacket.sound (n-8789) (by omega)
  have hn : 8789+(n-8789)=n := by omega
  simpa only [hn] using h

private def word8821 : Nat := 1823386197811247329970919891356411124303184116264759036752456017922414871808
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8821 : WiderH2Route.verifyBlock 8821 32 word8821 = true := by decide +kernel
private theorem marked8821 : WiderH2VerifiedChunk.markerOK 8821 32 word8821 residualPacket.indices = true := by decide +kernel
private theorem interval8821 : Claim 8821 8852 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8821 marked8821
    residualPacket.sound (n-8821) (by omega)
  have hn : 8821+(n-8821)=n := by omega
  simpa only [hn] using h

private def word8853 : Nat := 20705239451747929155445740261093887273656195831003892139678739401344000
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8853 : WiderH2Route.verifyBlock 8853 32 word8853 = true := by decide +kernel
private theorem marked8853 : WiderH2VerifiedChunk.markerOK 8853 32 word8853 residualPacket.indices = true := by decide +kernel
private theorem interval8853 : Claim 8853 8884 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8853 marked8853
    residualPacket.sound (n-8853) (by omega)
  have hn : 8853+(n-8853)=n := by omega
  simpa only [hn] using h

private def word8885 : Nat := 1794454055102066533800260759455782302058556433996153224496028288505282574
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8885 : WiderH2Route.verifyBlock 8885 32 word8885 = true := by decide +kernel
private theorem marked8885 : WiderH2VerifiedChunk.markerOK 8885 32 word8885 residualPacket.indices = true := by decide +kernel
private theorem interval8885 : Claim 8885 8916 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8885 marked8885
    residualPacket.sound (n-8885) (by omega)
  have hn : 8885+(n-8885)=n := by omega
  simpa only [hn] using h

private def word8917 : Nat := 2728012002817566775320127390427793220655796106232645527469877070111741052676
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8917 : WiderH2Route.verifyBlock 8917 32 word8917 = true := by decide +kernel
private theorem marked8917 : WiderH2VerifiedChunk.markerOK 8917 32 word8917 residualPacket.indices = true := by decide +kernel
private theorem interval8917 : Claim 8917 8948 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8917 marked8917
    residualPacket.sound (n-8917) (by omega)
  have hn : 8917+(n-8917)=n := by omega
  simpa only [hn] using h

private def word8949 : Nat := 34508732145329106153296444910475146819850592889181799854931790480343040
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8949 : WiderH2Route.verifyBlock 8949 32 word8949 = true := by decide +kernel
private theorem marked8949 : WiderH2VerifiedChunk.markerOK 8949 32 word8949 residualPacket.indices = true := by decide +kernel
private theorem interval8949 : Claim 8949 8980 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8949 marked8949
    residualPacket.sound (n-8949) (by omega)
  have hn : 8949+(n-8949)=n := by omega
  simpa only [hn] using h

private def word8981 : Nat := 1766847699531836364360242372473629933186402486113470102345793879774134277
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked8981 : WiderH2Route.verifyBlock 8981 32 word8981 = true := by decide +kernel
private theorem marked8981 : WiderH2VerifiedChunk.markerOK 8981 32 word8981 residualPacket.indices = true := by decide +kernel
private theorem interval8981 : Claim 8981 9012 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked8981 marked8981
    residualPacket.sound (n-8981) (by omega)
  have hn : 8981+(n-8981)=n := by omega
  simpa only [hn] using h

private def word9013 : Nat := 21723384796251622207227481523511972718135391817793179657598401901638421840128
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9013 : WiderH2Route.verifyBlock 9013 32 word9013 = true := by decide +kernel
private theorem marked9013 : WiderH2VerifiedChunk.markerOK 9013 32 word9013 residualPacket.indices = true := by decide +kernel
private theorem interval9013 : Claim 9013 9044 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9013 marked9013
    residualPacket.sound (n-9013) (by omega)
  have hn : 9013+(n-9013)=n := by omega
  simpa only [hn] using h

private def word9045 : Nat := 6901746758166801963707421261110232057532306620814588347811130620575744
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9045 : WiderH2Route.verifyBlock 9045 32 word9045 = true := by decide +kernel
private theorem marked9045 : WiderH2VerifiedChunk.markerOK 9045 32 word9045 residualPacket.indices = true := by decide +kernel
private theorem interval9045 : Claim 9045 9076 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9045 marked9045
    residualPacket.sound (n-9045) (by omega)
  have hn : 9045+(n-9045)=n := by omega
  simpa only [hn] using h

private def word9077 : Nat := 1766847699531798702132199802761004838956608798605624308839780641480441861
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9077 : WiderH2Route.verifyBlock 9077 32 word9077 = true := by decide +kernel
private theorem marked9077 : WiderH2VerifiedChunk.markerOK 9077 32 word9077 residualPacket.indices = true := by decide +kernel
private theorem interval9077 : Claim 9077 9108 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9077 marked9077
    residualPacket.sound (n-9077) (by omega)
  have hn : 9077+(n-9077)=n := by omega
  simpa only [hn] using h

private def word9109 : Nat := 8834370123626864339255500800481193800999848496225774040031090176254019078
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9109 : WiderH2Route.verifyBlock 9109 32 word9109 = true := by decide +kernel
private theorem marked9109 : WiderH2VerifiedChunk.markerOK 9109 32 word9109 residualPacket.indices = true := by decide +kernel
private theorem interval9109 : Claim 9109 9140 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9109 marked9109
    residualPacket.sound (n-9109) (by omega)
  have hn : 9109+(n-9109)=n := by omega
  simpa only [hn] using h

private def word9141 : Nat := 34481772198668060784174645077740924915006886887862357088781254678085632
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9141 : WiderH2Route.verifyBlock 9141 32 word9141 = true := by decide +kernel
private theorem marked9141 : WiderH2VerifiedChunk.markerOK 9141 32 word9141 residualPacket.indices = true := by decide +kernel
private theorem interval9141 : Claim 9141 9172 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9141 marked9141
    residualPacket.sound (n-9141) (by omega)
  have hn : 9141+(n-9141)=n := by omega
  simpa only [hn] using h

private def word9173 : Nat := 1766847065189766746015708542403882111618742639105852726538284002427011077
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9173 : WiderH2Route.verifyBlock 9173 32 word9173 = true := by decide +kernel
private theorem marked9173 : WiderH2VerifiedChunk.markerOK 9173 32 word9173 residualPacket.indices = true := by decide +kernel
private theorem interval9173 : Claim 9173 9204 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9173 marked9173
    residualPacket.sound (n-9173) (by omega)
  have hn : 9173+(n-9173)=n := by omega
  simpa only [hn] using h

private def word9205 : Nat := 1816318917391922105855800551606069887617487805872875216797503483280351036672
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9205 : WiderH2Route.verifyBlock 9205 32 word9205 = true := by decide +kernel
private theorem marked9205 : WiderH2VerifiedChunk.markerOK 9205 32 word9205 residualPacket.indices = true := by decide +kernel
private theorem interval9205 : Claim 9205 9236 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9205 marked9205
    residualPacket.sound (n-9205) (by omega)
  have hn : 9205+(n-9205)=n := by omega
  simpa only [hn] using h

private def word9237 : Nat := 34508732145328958746387453879340587652752575497165099155134043144650752
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked9237 : WiderH2Route.verifyBlock 9237 32 word9237 = true := by decide +kernel
private theorem marked9237 : WiderH2VerifiedChunk.markerOK 9237 32 word9237 residualPacket.indices = true := by decide +kernel
private theorem interval9237 : Claim 9237 9268 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked9237 marked9237
    residualPacket.sound (n-9237) (by omega)
  have hn : 9237+(n-9237)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 8757 9268 := (glue (glue (glue (glue interval8757 interval8789) (glue interval8821 interval8853)) (glue (glue interval8885 interval8917) (glue interval8949 interval8981))) (glue (glue (glue interval9013 interval9045) (glue interval9077 interval9109)) (glue (glue interval9141 interval9173) (glue interval9205 interval9237))))

#print axioms covered
end WiderH2Segment8757
