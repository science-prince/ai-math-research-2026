import WiderH2AdaptiveDevCore

namespace WiderH2Segment16437
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rows0 : List Row := [
  ⟨16719,5441,true,[3, 5, 7, 11, 37, 41, 43, 47, 89, 113, 191, 199, 263, 307, 331, 419, 661, 761, 881, 967, 1601, 2161, 2281, 3041, 3343, 4561],[2]⟩,
  ⟨16724,31709,false,[3, 73, 149, 677, 2221, 6329, 11987],[2, 5, 61, 3001, 4013, 13381]⟩,
  ⟨16729,25889,true,[5, 11, 13, 29, 71, 479, 911, 7649, 10037, 14341],[]⟩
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
  ⟨16855,49149,true,[3, 7, 13, 29, 97, 281, 5881, 6709, 8429, 14503],[5]⟩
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
  ⟨16904,358849,true,[2, 5, 13, 61, 97, 137, 293, 421, 829, 1381, 3221, 3529, 8693, 18077, 22541, 28657, 141961, 186301],[3, 7, 16903, 33809]⟩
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

private def word16437 : Nat := 48312224838910086512824754218680750028854829687073780322227128188862464
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16437 : WiderH2Route.verifyBlock 16437 32 word16437 = true := by decide +kernel
private theorem marked16437 : WiderH2VerifiedChunk.markerOK 16437 32 word16437 residualPacket.indices = true := by decide +kernel
private theorem interval16437 : Claim 16437 16468 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16437 marked16437
    residualPacket.sound (n-16437) (by omega)
  have hn : 16437+(n-16437)=n := by omega
  simpa only [hn] using h

private def word16469 : Nat := 1794454685330349650433721350164131028913878594176882650721099434597482497
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16469 : WiderH2Route.verifyBlock 16469 32 word16469 = true := by decide +kernel
private theorem marked16469 : WiderH2VerifiedChunk.markerOK 16469 32 word16469 residualPacket.indices = true := by decide +kernel
private theorem interval16469 : Claim 16469 16500 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16469 marked16469
    residualPacket.sound (n-16469) (by omega)
  have hn : 16469+(n-16469)=n := by omega
  simpa only [hn] using h

private def word16501 : Nat := 3632637592144316097340305050097710770476406551239504207387086064223816517380
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16501 : WiderH2Route.verifyBlock 16501 32 word16501 = true := by decide +kernel
private theorem marked16501 : WiderH2VerifiedChunk.markerOK 16501 32 word16501 residualPacket.indices = true := by decide +kernel
private theorem interval16501 : Claim 16501 16532 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16501 marked16501
    residualPacket.sound (n-16501) (by omega)
  have hn : 16501+(n-16501)=n := by omega
  simpa only [hn] using h

private def word16533 : Nat := 310740345696954561106339565286041881225583089187840157213522962709283840
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16533 : WiderH2Route.verifyBlock 16533 32 word16533 = true := by decide +kernel
private theorem marked16533 : WiderH2VerifiedChunk.markerOK 16533 32 word16533 residualPacket.indices = true := by decide +kernel
private theorem interval16533 : Claim 16533 16564 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16533 marked16533
    residualPacket.sound (n-16533) (by omega)
  have hn : 16533+(n-16533)=n := by omega
  simpa only [hn] using h

private def word16565 : Nat := 1808257967810685917613720820074882072175406970121849551591656190974165011
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16565 : WiderH2Route.verifyBlock 16565 32 word16565 = true := by decide +kernel
private theorem marked16565 : WiderH2VerifiedChunk.markerOK 16565 32 word16565 residualPacket.indices = true := by decide +kernel
private theorem interval16565 : Claim 16565 16596 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16565 marked16565
    residualPacket.sound (n-16565) (by omega)
  have hn : 16565+(n-16565)=n := by omega
  simpa only [hn] using h

private def word16597 : Nat := 2728012083697410015756542233967619806185037281071774105283060892917934982916
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16597 : WiderH2Route.verifyBlock 16597 32 word16597 = true := by decide +kernel
private theorem marked16597 : WiderH2VerifiedChunk.markerOK 16597 32 word16597 residualPacket.indices = true := by decide +kernel
private theorem interval16597 : Claim 16597 16628 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16597 marked16597
    residualPacket.sound (n-16597) (by omega)
  have hn : 16597+(n-16597)=n := by omega
  simpa only [hn] using h

private def word16629 : Nat := 10649502453305526491475664763731928309811874628102686706317258041596116992
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16629 : WiderH2Route.verifyBlock 16629 32 word16629 = true := by decide +kernel
private theorem marked16629 : WiderH2VerifiedChunk.markerOK 16629 32 word16629 residualPacket.indices = true := by decide +kernel
private theorem interval16629 : Claim 16629 16660 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16629 marked16629
    residualPacket.sound (n-16629) (by omega)
  have hn : 16629+(n-16629)=n := by omega
  simpa only [hn] using h

private def word16661 : Nat := 1766847067658073798813651411603936164912258892726792948498395959151755271
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16661 : WiderH2Route.verifyBlock 16661 32 word16661 = true := by decide +kernel
private theorem marked16661 : WiderH2VerifiedChunk.markerOK 16661 32 word16661 residualPacket.indices = true := by decide +kernel
private theorem interval16661 : Claim 16661 16692 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16661 marked16661
    residualPacket.sound (n-16661) (by omega)
  have hn : 16661+(n-16661)=n := by omega
  simpa only [hn] using h

private def word16693 : Nat := 115353911354075694969092847456711119116430957690783816827545322549416168523012
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16693 : WiderH2Route.verifyBlock 16693 32 word16693 = true := by decide +kernel
private theorem marked16693 : WiderH2VerifiedChunk.markerOK 16693 32 word16693 residualPacket.indices = true := by decide +kernel
private theorem interval16693 : Claim 16693 16724 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16693 marked16693
    residualPacket.sound (n-16693) (by omega)
  have hn : 16693+(n-16693)=n := by omega
  simpa only [hn] using h

private def word16725 : Nat := 34616571931997758135475305551004266029688359928902433020643139687350272
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16725 : WiderH2Route.verifyBlock 16725 32 word16725 = true := by decide +kernel
private theorem marked16725 : WiderH2VerifiedChunk.markerOK 16725 32 word16725 residualPacket.indices = true := by decide +kernel
private theorem interval16725 : Claim 16725 16756 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16725 marked16725
    residualPacket.sound (n-16725) (by omega)
  have hn : 16725+(n-16725)=n := by omega
  simpa only [hn] using h

private def word16757 : Nat := 1766848121603730209225774523717164806999477848169836147077773048049631233
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16757 : WiderH2Route.verifyBlock 16757 32 word16757 = true := by decide +kernel
private theorem marked16757 : WiderH2VerifiedChunk.markerOK 16757 32 word16757 residualPacket.indices = true := by decide +kernel
private theorem interval16757 : Claim 16757 16788 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16757 marked16757
    residualPacket.sound (n-16757) (by omega)
  have hn : 16757+(n-16757)=n := by omega
  simpa only [hn] using h

private def word16789 : Nat := 1821619512506148973653582303427585359697646943856341386236735609228085954568
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16789 : WiderH2Route.verifyBlock 16789 32 word16789 = true := by decide +kernel
private theorem marked16789 : WiderH2VerifiedChunk.markerOK 16789 32 word16789 residualPacket.indices = true := by decide +kernel
private theorem interval16789 : Claim 16789 16820 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16789 marked16789
    residualPacket.sound (n-16789) (by omega)
  have hn : 16789+(n-16789)=n := by omega
  simpa only [hn] using h

private def word16821 : Nat := 55375730865703824145582695610977159265141499971758800228123213316554752
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16821 : WiderH2Route.verifyBlock 16821 32 word16821 = true := by decide +kernel
private theorem marked16821 : WiderH2VerifiedChunk.markerOK 16821 32 word16821 residualPacket.indices = true := by decide +kernel
private theorem interval16821 : Claim 16821 16852 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16821 marked16821
    residualPacket.sound (n-16821) (by omega)
  have hn : 16821+(n-16821)=n := by omega
  simpa only [hn] using h

private def word16853 : Nat := 1766847065189804408627623286171641294565579787601298339127822518547578887
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16853 : WiderH2Route.verifyBlock 16853 32 word16853 = true := by decide +kernel
private theorem marked16853 : WiderH2VerifiedChunk.markerOK 16853 32 word16853 residualPacket.indices = true := by decide +kernel
private theorem interval16853 : Claim 16853 16884 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16853 marked16853
    residualPacket.sound (n-16853) (by omega)
  have hn : 16853+(n-16853)=n := by omega
  simpa only [hn] using h

private def word16885 : Nat := 2724478362609553716550508252299788849130962853418810624243409555011695281920
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16885 : WiderH2Route.verifyBlock 16885 32 word16885 = true := by decide +kernel
private theorem marked16885 : WiderH2VerifiedChunk.markerOK 16885 32 word16885 residualPacket.indices = true := by decide +kernel
private theorem interval16885 : Claim 16885 16916 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16885 marked16885
    residualPacket.sound (n-16885) (by omega)
  have hn : 16885+(n-16885)=n := by omega
  simpa only [hn] using h

private def word16917 : Nat := 48312224838910085938136003390697766338638287755012368201620760849089536
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked16917 : WiderH2Route.verifyBlock 16917 32 word16917 = true := by decide +kernel
private theorem marked16917 : WiderH2VerifiedChunk.markerOK 16917 32 word16917 residualPacket.indices = true := by decide +kernel
private theorem interval16917 : Claim 16917 16948 := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked16917 marked16917
    residualPacket.sound (n-16917) (by omega)
  have hn : 16917+(n-16917)=n := by omega
  simpa only [hn] using h

theorem covered : Claim 16437 16948 := (glue (glue (glue (glue interval16437 interval16469) (glue interval16501 interval16533)) (glue (glue interval16565 interval16597) (glue interval16629 interval16661))) (glue (glue (glue interval16693 interval16725) (glue interval16757 interval16789)) (glue (glue interval16821 interval16853) (glue interval16885 interval16917))))

#print axioms covered
end WiderH2Segment16437
