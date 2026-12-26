import WiderH2AdaptiveDevCore

namespace WiderH2Segment19701V37Part4
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows6 : List Row := [
  ⟨19843,34505,true,[3, 43, 89, 163, 199, 307, 2789, 19843, 21649],[]⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bounds6 : rows6.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem primes6 : rows6.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem copri6 : rows6.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel6 : rows6.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap6 : rows6.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def packet6 : Packet :=
  ⟨rows6.map Row.n, allCertified rows6 bounds6 primes6 copri6 wheel6 gap6⟩

private def residualPacket : Packet := packet6

private def word19701 : Nat := 55429650759038125425172029641151198526448208201038687107630191809201152
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19701 : WiderH2Route.verifyBlock 19701 32 word19701 = true := by decide +kernel
private theorem marked19701 : WiderH2VerifiedChunk.markerOK 19701 32 word19701 residualPacket.indices = true := by decide +kernel
private theorem interval19701 : Claim 19701 19732 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19701 marked19701
    residualPacket.sound (n-19701) (by omega)
  have hn : 19701+(n-19701)=n := by omega
  simpa only [hn] using h

private def word19733 : Nat := 1766847065189804408628374498013229381313608037919237330957612499581009927
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19733 : WiderH2Route.verifyBlock 19733 32 word19733 = true := by decide +kernel
private theorem marked19733 : WiderH2VerifiedChunk.markerOK 19733 32 word19733 residualPacket.indices = true := by decide +kernel
private theorem interval19733 : Claim 19733 19764 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19733 marked19733
    residualPacket.sound (n-19733) (by omega)
  have hn : 19733+(n-19733)=n := by omega
  simpa only [hn] using h

private def word19765 : Nat := 2728012056737474609726415723017335322177944288898919555765766930256971958016
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19765 : WiderH2Route.verifyBlock 19765 32 word19765 = true := by decide +kernel
private theorem marked19765 : WiderH2VerifiedChunk.markerOK 19765 32 word19765 residualPacket.indices = true := by decide +kernel
private theorem interval19765 : Claim 19765 19796 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19765 marked19765
    residualPacket.sound (n-19765) (by omega)
  have hn : 19765+(n-19765)=n := by omega
  simpa only [hn] using h

private def word19797 : Nat := 48312224838910086512821831215406088223018422936378441185856447634800640
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19797 : WiderH2Route.verifyBlock 19797 32 word19797 = true := by decide +kernel
private theorem marked19797 : WiderH2VerifiedChunk.markerOK 19797 32 word19797 residualPacket.indices = true := by decide +kernel
private theorem interval19797 : Claim 19797 19828 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19797 marked19797
    residualPacket.sound (n-19797) (by omega)
  have hn : 19797+(n-19797)=n := by omega
  simpa only [hn] using h

private def word19829 : Nat := 1808258178846683057052317768182641886959155551746056014286134891296653313
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19829 : WiderH2Route.verifyBlock 19829 32 word19829 = true := by decide +kernel
private theorem marked19829 : WiderH2VerifiedChunk.markerOK 19829 32 word19829 residualPacket.indices = true := by decide +kernel
private theorem interval19829 : Claim 19829 19860 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19829 marked19829
    residualPacket.sound (n-19829) (by omega)
  have hn : 19829+(n-19829)=n := by omega
  simpa only [hn] using h

private def word19861 : Nat := 3636171286275518370556792851141351577371183643944934315399197597394408834820
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19861 : WiderH2Route.verifyBlock 19861 32 word19861 = true := by decide +kernel
private theorem marked19861 : WiderH2VerifiedChunk.markerOK 19861 32 word19861 residualPacket.indices = true := by decide +kernel
private theorem interval19861 : Claim 19861 19892 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19861 marked19861
    residualPacket.sound (n-19861) (by omega)
  have hn : 19861+(n-19861)=n := by omega
  simpa only [hn] using h

private def word19893 : Nat := 62277477212494313990107604649603751914370707468842125757642854581208576
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19893 : WiderH2Route.verifyBlock 19893 32 word19893 = true := by decide +kernel
private theorem marked19893 : WiderH2VerifiedChunk.markerOK 19893 32 word19893 residualPacket.indices = true := by decide +kernel
private theorem interval19893 : Claim 19893 19924 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19893 marked19893
    residualPacket.sound (n-19893) (by omega)
  have hn : 19893+(n-19893)=n := by omega
  simpa only [hn] using h

private def word19925 : Nat := 12409340567105575232227879220368622759053038509659047349218520972676235273
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19925 : WiderH2Route.verifyBlock 19925 32 word19925 = true := by decide +kernel
private theorem marked19925 : WiderH2VerifiedChunk.markerOK 19925 32 word19925 residualPacket.indices = true := by decide +kernel
private theorem interval19925 : Claim 19925 19956 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19925 marked19925
    residualPacket.sound (n-19925) (by omega)
  have hn : 19925+(n-19925)=n := by omega
  simpa only [hn] using h

private def word19957 : Nat := 3643238917174155151215379652709187824529677218187317007655433814762141910788
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19957 : WiderH2Route.verifyBlock 19957 32 word19957 = true := by decide +kernel
private theorem marked19957 : WiderH2VerifiedChunk.markerOK 19957 32 word19957 residualPacket.indices = true := by decide +kernel
private theorem interval19957 : Claim 19957 19988 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19957 marked19957
    residualPacket.sound (n-19957) (by omega)
  have hn : 19957+(n-19957)=n := by omega
  simpa only [hn] using h

private def word19989 : Nat := 74255996785327362356282812847868061874019047455260425411185947894909829120
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked19989 : WiderH2Route.verifyBlock 19989 32 word19989 = true := by decide +kernel
private theorem marked19989 : WiderH2VerifiedChunk.markerOK 19989 32 word19989 residualPacket.indices = true := by decide +kernel
private theorem interval19989 : Claim 19989 20020 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked19989 marked19989
    residualPacket.sound (n-19989) (by omega)
  have hn : 19989+(n-19989)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 19701 20020 := (glue (glue (glue interval19701 interval19733) (glue interval19765 (glue interval19797 interval19829))) (glue (glue interval19861 interval19893) (glue interval19925 (glue interval19957 interval19989))))

#print axioms covered
end WiderH2Segment19701V37Part4
