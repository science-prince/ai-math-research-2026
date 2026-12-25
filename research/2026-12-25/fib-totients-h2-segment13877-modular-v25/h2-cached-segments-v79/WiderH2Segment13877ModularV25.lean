import WiderHard14209V24

namespace WiderH2Segment13877ModularV25
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨14084,53909,true,[2, 5, 17, 61, 1877, 5009],[3, 13, 29, 281, 10061, 14083]⟩,
  ⟨14090,56989,true,[2, 13, 89, 421, 853, 1097, 4513, 13421, 19801, 25621],[5, 11, 2819, 28181]⟩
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

private def packet1 : Packet :=
  ⟨[14209], by
    intro i hi
    have h : i=14209 := List.mem_singleton.mp hi
    subst i
    exact WiderHardWheel14209V24.actualComparison⟩

private def rows2 : List Row := [
  ⟨14335,51781,false,[5, 2441, 4513, 6101],[3, 7, 13, 29, 47, 127, 223, 281, 449, 1087, 2207, 2687, 2689, 3583, 4481, 14503, 21503, 34303]⟩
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

private def word13877 : Nat := 1766847910156382039247327333442097176795899245701746084101799700053688325
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13877 : WiderH2Route.verifyBlock 13877 32 word13877 = true := by decide +kernel
private theorem marked13877 : WiderH2VerifiedChunk.markerOK 13877 32 word13877 residualPacket.indices = true := by decide +kernel
private theorem interval13877 : Claim 13877 13908 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13877 marked13877
    residualPacket.sound (n-13877) (by omega)
  have hn : 13877+(n-13877)=n := by omega
  simpa only [hn] using h

private def word13909 : Nat := 8834477963419985802398656999336549639654488725496830470190468660931332102
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13909 : WiderH2Route.verifyBlock 13909 32 word13909 = true := by decide +kernel
private theorem marked13909 : WiderH2VerifiedChunk.markerOK 13909 32 word13909 residualPacket.indices = true := by decide +kernel
private theorem interval13909 : Claim 13909 13940 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13909 marked13909
    residualPacket.sound (n-13909) (by omega)
  have hn : 13909+(n-13909)=n := by omega
  simpa only [hn] using h

private def word13941 : Nat := 55429650759038027153895471571426665889999253432514789956692117039415296
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13941 : WiderH2Route.verifyBlock 13941 32 word13941 = true := by decide +kernel
private theorem marked13941 : WiderH2VerifiedChunk.markerOK 13941 32 word13941 residualPacket.indices = true := by decide +kernel
private theorem interval13941 : Claim 13941 13972 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13941 marked13941
    residualPacket.sound (n-13941) (by omega)
  have hn : 13941+(n-13941)=n := by omega
  simpa only [hn] using h

private def word13973 : Nat := 1766847065189804408627617440165091970953906814405642445467068707713187847
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked13973 : WiderH2Route.verifyBlock 13973 32 word13973 = true := by decide +kernel
private theorem marked13973 : WiderH2VerifiedChunk.markerOK 13973 32 word13973 residualPacket.indices = true := by decide +kernel
private theorem interval13973 : Claim 13973 14004 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked13973 marked13973
    residualPacket.sound (n-13973) (by omega)
  have hn : 13973+(n-13973)=n := by omega
  simpa only [hn] using h

private def word14005 : Nat := 2724478362607911425869275562850944808052783735650030996987393513711781021440
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14005 : WiderH2Route.verifyBlock 14005 32 word14005 = true := by decide +kernel
private theorem marked14005 : WiderH2VerifiedChunk.markerOK 14005 32 word14005 residualPacket.indices = true := by decide +kernel
private theorem interval14005 : Claim 14005 14036 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14005 marked14005
    residualPacket.sound (n-14005) (by omega)
  have hn : 14005+(n-14005)=n := by omega
  simpa only [hn] using h

private def word14037 : Nat := 34508732145328958746387453879341268217486419228583550663668146699829248
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14037 : WiderH2Route.verifyBlock 14037 32 word14037 = true := by decide +kernel
private theorem marked14037 : WiderH2VerifiedChunk.markerOK 14037 32 word14037 residualPacket.indices = true := by decide +kernel
private theorem interval14037 : Claim 14037 14068 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14037 marked14037
    residualPacket.sound (n-14037) (by omega)
  have hn : 14037+(n-14037)=n := by omega
  simpa only [hn] using h

private def word14069 : Nat := 1766847489318591504058548906045873206697661357090494383853152276207697921
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14069 : WiderH2Route.verifyBlock 14069 32 word14069 = true := by decide +kernel
private theorem marked14069 : WiderH2VerifiedChunk.markerOK 14069 32 word14069 residualPacket.indices = true := by decide +kernel
private theorem interval14069 : Claim 14069 14100 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14069 marked14069
    residualPacket.sound (n-14069) (by omega)
  have hn : 14069+(n-14069)=n := by omega
  simpa only [hn] using h

private def word14101 : Nat := 3632637592144319311216393568078351057381385356057275394666164223259806009092
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14101 : WiderH2Route.verifyBlock 14101 32 word14101 = true := by decide +kernel
private theorem marked14101 : WiderH2VerifiedChunk.markerOK 14101 32 word14101 residualPacket.indices = true := by decide +kernel
private theorem interval14101 : Claim 14101 14132 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14101 marked14101
    residualPacket.sound (n-14101) (by omega)
  have hn : 14101+(n-14101)=n := by omega
  simpa only [hn] using h

private def word14133 : Nat := 48312224838910282384905225133813833330674388328369118709967888891053568
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14133 : WiderH2Route.verifyBlock 14133 32 word14133 = true := by decide +kernel
private theorem marked14133 : WiderH2VerifiedChunk.markerOK 14133 32 word14133 residualPacket.indices = true := by decide +kernel
private theorem interval14133 : Claim 14133 14164 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14133 marked14133
    residualPacket.sound (n-14133) (by omega)
  have hn : 14133+(n-14133)=n := by omega
  simpa only [hn] using h

private def word14165 : Nat := 1808258178435269254728094215910588990372544566925434967625937090265939977
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14165 : WiderH2Route.verifyBlock 14165 32 word14165 = true := by decide +kernel
private theorem marked14165 : WiderH2VerifiedChunk.markerOK 14165 32 word14165 residualPacket.indices = true := by decide +kernel
private theorem interval14165 : Claim 14165 14196 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14165 marked14165
    residualPacket.sound (n-14165) (by omega)
  have hn : 14165+(n-14165)=n := by omega
  simpa only [hn] using h

private def word14197 : Nat := 3632637942625268299964350528392150374608256082287815037282996553020852274948
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14197 : WiderH2Route.verifyBlock 14197 32 word14197 = true := by decide +kernel
private theorem marked14197 : WiderH2VerifiedChunk.markerOK 14197 32 word14197 residualPacket.indices = true := by decide +kernel
private theorem interval14197 : Claim 14197 14228 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14197 marked14197
    residualPacket.sound (n-14197) (by omega)
  have hn : 14197+(n-14197)=n := by omega
  simpa only [hn] using h

private def word14229 : Nat := 7102004831055176606558704663799833979253476423858563282734872628350222336
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14229 : WiderH2Route.verifyBlock 14229 32 word14229 = true := by decide +kernel
private theorem marked14229 : WiderH2VerifiedChunk.markerOK 14229 32 word14229 residualPacket.indices = true := by decide +kernel
private theorem interval14229 : Claim 14229 14260 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14229 marked14229
    residualPacket.sound (n-14229) (by omega)
  have hn : 14229+(n-14229)=n := by omega
  simpa only [hn] using h

private def word14261 : Nat := 1766847490552776415872281178834835258439998720047323479019566124610682887
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14261 : WiderH2Route.verifyBlock 14261 32 word14261 = true := by decide +kernel
private theorem marked14261 : WiderH2VerifiedChunk.markerOK 14261 32 word14261 residualPacket.indices = true := by decide +kernel
private theorem interval14261 : Claim 14261 14292 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14261 marked14261
    residualPacket.sound (n-14261) (by omega)
  have hn : 14261+(n-14261)=n := by omega
  simpa only [hn] using h

private def word14293 : Nat := 4989576245735544246852861707719405258796628629020031880485435991672469062916
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14293 : WiderH2Route.verifyBlock 14293 32 word14293 = true := by decide +kernel
private theorem marked14293 : WiderH2VerifiedChunk.markerOK 14293 32 word14293 residualPacket.indices = true := by decide +kernel
private theorem interval14293 : Claim 14293 14324 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14293 marked14293
    residualPacket.sound (n-14293) (by omega)
  have hn : 14293+(n-14293)=n := by omega
  simpa only [hn] using h

private def word14325 : Nat := 34616571931997709095613613203844334662645139656990717252784017335451648
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14325 : WiderH2Route.verifyBlock 14325 32 word14325 = true := by decide +kernel
private theorem marked14325 : WiderH2VerifiedChunk.markerOK 14325 32 word14325 residualPacket.indices = true := by decide +kernel
private theorem interval14325 : Claim 14325 14356 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14325 marked14325
    residualPacket.sound (n-14325) (by omega)
  have hn : 14325+(n-14325)=n := by omega
  simpa only [hn] using h

private def word14357 : Nat := 1766848121603717655023800328032263982630981919665793368586912441160499209
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked14357 : WiderH2Route.verifyBlock 14357 32 word14357 = true := by decide +kernel
private theorem marked14357 : WiderH2VerifiedChunk.markerOK 14357 32 word14357 residualPacket.indices = true := by decide +kernel
private theorem interval14357 : Claim 14357 14388 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked14357 marked14357
    residualPacket.sound (n-14357) (by omega)
  have hn : 14357+(n-14357)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 13877 14388 := (glue (glue (glue (glue interval13877 interval13909) (glue interval13941 interval13973)) (glue (glue interval14005 interval14037) (glue interval14069 interval14101))) (glue (glue (glue interval14133 interval14165) (glue interval14197 interval14229)) (glue (glue interval14261 interval14293) (glue interval14325 interval14357))))

#print axioms covered
end WiderH2Segment13877ModularV25
