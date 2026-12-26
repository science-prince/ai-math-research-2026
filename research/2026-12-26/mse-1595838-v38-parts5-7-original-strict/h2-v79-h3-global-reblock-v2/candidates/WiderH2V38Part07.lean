import WiderH2AdaptiveDevCore

namespace WiderH2V38Part07
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList21845 : List Row := [⟨21845,194333,false,[5, 1597, 5653, 8737, 9521, 46261, 82241],[2, 89, 199, 9901, 9931, 15889, 19801, 29129, 65537]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21845 : rowList21845.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21845 : rowList21845.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21845 : rowList21845.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21845 : rowList21845.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21845 : rowList21845.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21845 : Packet :=
  ⟨rowList21845.map Row.n, allCertified rowList21845 bound21845 prime21845 small21845 wheel21845 gap21845⟩

private def rowList21847 : List Row := [⟨21847,491813,true,[3, 7],[13, 243437]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21847 : rowList21847.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21847 : rowList21847.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21847 : rowList21847.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21847 : rowList21847.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21847 : rowList21847.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21847 : Packet :=
  ⟨rowList21847.map Row.n, allCertified rowList21847 bound21847 prime21847 small21847 wheel21847 gap21847⟩

private def rowList21895 : List Row := [⟨21895,140881,false,[5, 5737],[3, 7, 13, 29, 67, 139, 239, 281, 461, 643, 1289, 1597, 3571, 4969, 8693, 10711, 10949, 14503, 28657, 63443, 75683]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21895 : rowList21895.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21895 : rowList21895.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21895 : rowList21895.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21895 : rowList21895.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21895 : rowList21895.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21895 : Packet :=
  ⟨rowList21895.map Row.n, allCertified rowList21895 bound21895 prime21895 small21895 wheel21895 gap21895⟩

private def rowList21944 : List Row := [⟨21944,89029,false,[3, 7, 103, 233, 521, 9283, 21943, 43889],[2, 5, 13, 37, 61, 89, 113, 421, 661, 761, 797, 3457, 19801, 29641, 39901, 42293, 54833, 86461]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21944 : rowList21944.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21944 : rowList21944.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21944 : rowList21944.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21944 : rowList21944.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21944 : rowList21944.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21944 : Packet :=
  ⟨rowList21944.map Row.n, allCertified rowList21944 bound21944 prime21944 small21944 wheel21944 gap21944⟩

private def rowList21999 : List Row := [⟨21999,6013,true,[3, 5, 7, 11, 41, 43, 47, 89, 101, 151, 199, 251, 263, 307, 331, 401, 661, 881, 967, 1601, 2161, 3001, 3041, 4001, 5501],[2]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21999 : rowList21999.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21999 : rowList21999.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21999 : rowList21999.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21999 : rowList21999.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21999 : rowList21999.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21999 : Packet :=
  ⟨rowList21999.map Row.n, allCertified rowList21999 bound21999 prime21999 small21999 wheel21999 gap21999⟩

private def rowList22184 : List Row := [⟨22184,21345,true,[2, 5, 17, 61, 173, 1597, 2089, 2957, 3061, 6961, 9521, 20357],[3, 7, 353, 563, 709, 5641, 8969, 12743, 13687, 18049]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22184 : rowList22184.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22184 : rowList22184.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22184 : rowList22184.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22184 : rowList22184.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22184 : rowList22184.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22184 : Packet :=
  ⟨rowList22184.map Row.n, allCertified rowList22184 bound22184 prime22184 small22184 wheel22184 gap22184⟩

private def rowList22189 : List Row := [⟨22189,31217,true,[5, 11, 13, 29, 71, 911, 13313],[]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound22189 : rowList22189.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime22189 : rowList22189.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small22189 : rowList22189.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel22189 : rowList22189.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap22189 : rowList22189.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket22189 : Packet :=
  ⟨rowList22189.map Row.n, allCertified rowList22189 bound22189 prime22189 small22189 wheel22189 gap22189⟩

private def residualPacket : Packet := (unite (unite rowPacket21845 (unite rowPacket21847 rowPacket21895)) (unite (unite rowPacket21944 rowPacket21999) (unite rowPacket22184 rowPacket22189)))

private def word21749 : Nat := 1808258178023930778008646398951252108579926982566136232737371378456133633
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21749 : WiderH2Route.verifyBlock 21749 32 word21749 = true := by decide +kernel
private theorem marked21749 : WiderH2VerifiedChunk.markerOK 21749 32 word21749 residualPacket.indices = true := by decide +kernel
private theorem interval21749 : Claim 21749 21780 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21749 marked21749
    residualPacket.sound (x-21749) (by omega)
  have hn : 21749+(x-21749)=x := by omega
  simpa only [hn] using h

private def word21781 : Nat := 2733312436173763978139727828261854019573965822538465315182088182007473637126
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21781 : WiderH2Route.verifyBlock 21781 32 word21781 = true := by decide +kernel
private theorem marked21781 : WiderH2VerifiedChunk.markerOK 21781 32 word21781 residualPacket.indices = true := by decide +kernel
private theorem interval21781 : Claim 21781 21812 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21781 marked21781
    residualPacket.sound (x-21781) (by omega)
  have hn : 21781+(x-21781)=x := by omega
  simpa only [hn] using h

private def word21813 : Nat := 48473984525340938592274054027392454515430502923780358813359052375000576
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21813 : WiderH2Route.verifyBlock 21813 32 word21813 = true := by decide +kernel
private theorem marked21813 : WiderH2VerifiedChunk.markerOK 21813 32 word21813 residualPacket.indices = true := by decide +kernel
private theorem interval21813 : Claim 21813 21844 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21813 marked21813
    residualPacket.sound (x-21813) (by omega)
  have hn : 21813+(x-21813)=x := by omega
  simpa only [hn] using h

private def word21845 : Nat := 12423144060621908638847229773231996369707363971421844700666434630031704319
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21845 : WiderH2Route.verifyBlock 21845 32 word21845 = true := by decide +kernel
private theorem marked21845 : WiderH2VerifiedChunk.markerOK 21845 32 word21845 residualPacket.indices = true := by decide +kernel
private theorem interval21845 : Claim 21845 21876 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21845 marked21845
    residualPacket.sound (x-21845) (by omega)
  have hn : 21845+(x-21845)=x := by omega
  simpa only [hn] using h

private def word21877 : Nat := 3632637861745428311066636860036534467042259414809323142538108366057585903366
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21877 : WiderH2Route.verifyBlock 21877 32 word21877 = true := by decide +kernel
private theorem marked21877 : WiderH2VerifiedChunk.markerOK 21877 32 word21877 residualPacket.indices = true := by decide +kernel
private theorem interval21877 : Claim 21877 21908 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21877 marked21877
    residualPacket.sound (x-21877) (by omega)
  have hn : 21877+(x-21877)=x := by omega
  simpa only [hn] using h

private def word21909 : Nat := 10677163358586023047521869236083418543372093207038938966027024913083203584
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21909 : WiderH2Route.verifyBlock 21909 32 word21909 = true := by decide +kernel
private theorem marked21909 : WiderH2VerifiedChunk.markerOK 21909 32 word21909 residualPacket.indices = true := by decide +kernel
private theorem interval21909 : Claim 21909 21940 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21909 marked21909
    residualPacket.sound (x-21909) (by omega)
  have hn : 21909+(x-21909)=x := by omega
  simpa only [hn] using h

private def word21941 : Nat := 1766847701177340921682199626470709876228141148785768840459328515035824135
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21941 : WiderH2Route.verifyBlock 21941 32 word21941 = true := by decide +kernel
private theorem marked21941 : WiderH2VerifiedChunk.markerOK 21941 32 word21941 residualPacket.indices = true := by decide +kernel
private theorem interval21941 : Claim 21941 21972 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21941 marked21941
    residualPacket.sound (x-21941) (by omega)
  have hn : 21941+(x-21941)=x := by omega
  simpa only [hn] using h

private def word21973 : Nat := 4088484350641616758645842223014511286346011644953415308821335943153562158852
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21973 : WiderH2Route.verifyBlock 21973 32 word21973 = true := by decide +kernel
private theorem marked21973 : WiderH2VerifiedChunk.markerOK 21973 32 word21973 residualPacket.indices = true := by decide +kernel
private theorem interval21973 : Claim 21973 22004 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21973 marked21973
    residualPacket.sound (x-21973) (by omega)
  have hn : 21973+(x-21973)=x := by omega
  simpa only [hn] using h

private def word22005 : Nat := 48473984518913186798375131656692774590365732669322215513107674142148096
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22005 : WiderH2Route.verifyBlock 22005 32 word22005 = true := by decide +kernel
private theorem marked22005 : WiderH2VerifiedChunk.markerOK 22005 32 word22005 residualPacket.indices = true := by decide +kernel
private theorem interval22005 : Claim 22005 22036 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22005 marked22005
    residualPacket.sound (x-22005) (by omega)
  have hn : 22005+(x-22005)=x := by omega
  simpa only [hn] using h

private def word22037 : Nat := 1766847699531823810539895484329097155447721523339662947762183932872163337
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22037 : WiderH2Route.verifyBlock 22037 32 word22037 = true := by decide +kernel
private theorem marked22037 : WiderH2VerifiedChunk.markerOK 22037 32 word22037 residualPacket.indices = true := by decide +kernel
private theorem interval22037 : Claim 22037 22068 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22037 marked22037
    residualPacket.sound (x-22037) (by omega)
  have hn : 22037+(x-22037)=x := by omega
  simpa only [hn] using h

private def word22069 : Nat := 15901866222533535674935317787043116453369825297317702073597873363376934408
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22069 : WiderH2Route.verifyBlock 22069 32 word22069 = true := by decide +kernel
private theorem marked22069 : WiderH2VerifiedChunk.markerOK 22069 32 word22069 residualPacket.indices = true := by decide +kernel
private theorem interval22069 : Claim 22069 22100 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22069 marked22069
    residualPacket.sound (x-22069) (by omega)
  have hn : 22069+(x-22069)=x := by omega
  simpa only [hn] using h

private def word22101 : Nat := 83036636155842057880322303299557763038165532744040577848707904379618816
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22101 : WiderH2Route.verifyBlock 22101 32 word22101 = true := by decide +kernel
private theorem marked22101 : WiderH2VerifiedChunk.markerOK 22101 32 word22101 residualPacket.indices = true := by decide +kernel
private theorem interval22101 : Claim 22101 22132 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22101 marked22101
    residualPacket.sound (x-22101) (by omega)
  have hn : 22101+(x-22101)=x := by omega
  simpa only [hn] using h

private def word22133 : Nat := 1766847067658061244610183561245683152506755090539926437807654227820412935
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22133 : WiderH2Route.verifyBlock 22133 32 word22133 = true := by decide +kernel
private theorem marked22133 : WiderH2VerifiedChunk.markerOK 22133 32 word22133 residualPacket.indices = true := by decide +kernel
private theorem interval22133 : Claim 22133 22164 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22133 marked22133
    residualPacket.sound (x-22133) (by omega)
  have hn : 22133+(x-22133)=x := by omega
  simpa only [hn] using h

private def word22165 : Nat := 4533729756943440358890507863477950426525384942685769386808821410013240362752
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22165 : WiderH2Route.verifyBlock 22165 32 word22165 = true := by decide +kernel
private theorem marked22165 : WiderH2VerifiedChunk.markerOK 22165 32 word22165 residualPacket.indices = true := by decide +kernel
private theorem interval22165 : Claim 22165 22196 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22165 marked22165
    residualPacket.sound (x-22165) (by omega)
  have hn : 22165+(x-22165)=x := by omega
  simpa only [hn] using h

private def word22197 : Nat := 62115717542132842353245284593386816818564978868490458447453348801086976
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22197 : WiderH2Route.verifyBlock 22197 32 word22197 = true := by decide +kernel
private theorem marked22197 : WiderH2VerifiedChunk.markerOK 22197 32 word22197 residualPacket.indices = true := by decide +kernel
private theorem interval22197 : Claim 22197 22228 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22197 marked22197
    residualPacket.sound (x-22197) (by omega)
  have hn : 22197+(x-22197)=x := by omega
  simpa only [hn] using h

private def word22229 : Nat := 1808258179669460443736738450766709658713328572883318788670234669647200257
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked22229 : WiderH2Route.verifyBlock 22229 32 word22229 = true := by decide +kernel
private theorem marked22229 : WiderH2VerifiedChunk.markerOK 22229 32 word22229 residualPacket.indices = true := by decide +kernel
private theorem interval22229 : Claim 22229 22260 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked22229 marked22229
    residualPacket.sound (x-22229) (by omega)
  have hn : 22229+(x-22229)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 21749 22260 := (glue (glue (glue (glue interval21749 interval21781) (glue interval21813 interval21845)) (glue (glue interval21877 interval21909) (glue interval21941 interval21973))) (glue (glue (glue interval22005 interval22037) (glue interval22069 interval22101)) (glue (glue interval22133 interval22165) (glue interval22197 interval22229))))

#print axioms covered
end WiderH2V38Part07
