import WiderH2AdaptiveDevCore

namespace WiderH2V38Part04
open WiderResidualData WiderResidualBatch WiderH2WindowProd

private def rowList21163 : List Row := [⟨21163,199417,true,[3, 43, 73, 89, 149, 199, 233, 307, 521, 1627, 2221, 5147, 6733, 8581, 11987, 21163, 90481],[]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21163 : rowList21163.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21163 : rowList21163.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21163 : rowList21163.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21163 : rowList21163.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21163 : rowList21163.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21163 : Packet :=
  ⟨rowList21163.map Row.n, allCertified rowList21163 bound21163 prime21163 small21163 wheel21163 gap21163⟩

private def rowList21164 : List Row := [⟨21164,37621,true,[2, 5, 61, 1597, 9521],[3, 43, 73, 89, 149, 199, 233, 307, 521, 1627, 2221, 5147, 6733, 8581, 11987, 21163]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21164 : rowList21164.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21164 : rowList21164.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21164 : rowList21164.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21164 : rowList21164.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21164 : rowList21164.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21164 : Packet :=
  ⟨rowList21164.map Row.n, allCertified rowList21164 bound21164 prime21164 small21164 wheel21164 gap21164⟩

private def rowList21230 : List Row := [⟨21230,55553,false,[5, 11, 89, 199, 331, 661, 1931, 39161, 42461],[2, 13, 17, 421, 673, 14153, 28309]⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem bound21230 : rowList21230.all staticBounds = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem prime21230 : rowList21230.all primeLists = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem small21230 : rowList21230.all (fun r => decide (smallCoprime r)) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem wheel21230 : rowList21230.all wheeled = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem gap21230 : rowList21230.all (fun r => decide r.cheapGap) = true := by decide +kernel

private def rowPacket21230 : Packet :=
  ⟨rowList21230.map Row.n, allCertified rowList21230 bound21230 prime21230 small21230 wheel21230 gap21230⟩

private def residualPacket : Packet := (unite rowPacket21163 (unite rowPacket21164 rowPacket21230))

private def word20949 : Nat := 7115808323748757783364993425930444810286344031711690972766638494604918784
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20949 : WiderH2Route.verifyBlock 20949 32 word20949 = true := by decide +kernel
private theorem marked20949 : WiderH2VerifiedChunk.markerOK 20949 32 word20949 residualPacket.indices = true := by decide +kernel
private theorem interval20949 : Claim 20949 20980 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20949 marked20949
    residualPacket.sound (x-20949) (by omega)
  have hn : 20949+(x-20949)=x := by omega
  simpa only [hn] using h

private def word20981 : Nat := 1766847702000080646138580662345078714486469283507673959062607412440268807
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked20981 : WiderH2Route.verifyBlock 20981 32 word20981 = true := by decide +kernel
private theorem marked20981 : WiderH2VerifiedChunk.markerOK 20981 32 word20981 residualPacket.indices = true := by decide +kernel
private theorem interval20981 : Claim 20981 21012 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked20981 marked20981
    residualPacket.sound (x-20981) (by omega)
  have hn : 20981+(x-20981)=x := by omega
  simpa only [hn] using h

private def word21013 : Nat := 4993109993785823542398541312053326981050029192307234818883728374131654133510
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21013 : WiderH2Route.verifyBlock 21013 32 word21013 = true := by decide +kernel
private theorem marked21013 : WiderH2VerifiedChunk.markerOK 21013 32 word21013 residualPacket.indices = true := by decide +kernel
private theorem interval21013 : Claim 21013 21044 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21013 marked21013
    residualPacket.sound (x-21013) (by omega)
  have hn : 21013+(x-21013)=x := by omega
  simpa only [hn] using h

private def word21045 : Nat := 48473984518913187181496093780163992299628619501465357361770043747140608
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21045 : WiderH2Route.verifyBlock 21045 32 word21045 = true := by decide +kernel
private theorem marked21045 : WiderH2VerifiedChunk.markerOK 21045 32 word21045 residualPacket.indices = true := by decide +kernel
private theorem interval21045 : Claim 21045 21076 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21045 marked21045
    residualPacket.sound (x-21045) (by omega)
  have hn : 21045+(x-21045)=x := by omega
  simpa only [hn] using h

private def word21077 : Nat := 1794455634375103086015859789960346957055604283969026527762308599659298823
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21077 : WiderH2Route.verifyBlock 21077 32 word21077 = true := by decide +kernel
private theorem marked21077 : WiderH2VerifiedChunk.markerOK 21077 32 word21077 residualPacket.indices = true := by decide +kernel
private theorem interval21077 : Claim 21077 21108 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21077 marked21077
    residualPacket.sound (x-21077) (by omega)
  have hn : 21077+(x-21077)=x := by omega
  simpa only [hn] using h

private def word21109 : Nat := 12368118173086634036374180658761262444891632978736796817996391405941295622
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21109 : WiderH2Route.verifyBlock 21109 32 word21109 = true := by decide +kernel
private theorem marked21109 : WiderH2VerifiedChunk.markerOK 21109 32 word21109 residualPacket.indices = true := by decide +kernel
private theorem interval21109 : Claim 21109 21140 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21109 marked21109
    residualPacket.sound (x-21109) (by omega)
  have hn : 21109+(x-21109)=x := by omega
  simpa only [hn] using h

private def word21141 : Nat := 55483570652378433033693796613626754757348581644384111493849117674766336
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21141 : WiderH2Route.verifyBlock 21141 32 word21141 = true := by decide +kernel
private theorem marked21141 : WiderH2VerifiedChunk.markerOK 21141 32 word21141 residualPacket.indices = true := by decide +kernel
private theorem interval21141 : Claim 21141 21172 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21141 marked21141
    residualPacket.sound (x-21141) (by omega)
  have hn : 21141+(x-21141)=x := by omega
  simpa only [hn] using h

private def word21173 : Nat := 1808257545738817181537511657939284895353614764272277510327193974683860999
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21173 : WiderH2Route.verifyBlock 21173 32 word21173 = true := by decide +kernel
private theorem marked21173 : WiderH2VerifiedChunk.markerOK 21173 32 word21173 residualPacket.indices = true := by decide +kernel
private theorem interval21173 : Claim 21173 21204 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21173 marked21173
    residualPacket.sound (x-21173) (by omega)
  have hn : 21173+(x-21173)=x := by omega
  simpa only [hn] using h

private def word21205 : Nat := 3629104059774837902436768832392204950278902376869965842269157078715592870144
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked21205 : WiderH2Route.verifyBlock 21205 32 word21205 = true := by decide +kernel
private theorem marked21205 : WiderH2VerifiedChunk.markerOK 21205 32 word21205 residualPacket.indices = true := by decide +kernel
private theorem interval21205 : Claim 21205 21236 := by
  intro x lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked21205 marked21205
    residualPacket.sound (x-21205) (by omega)
  have hn : 21205+(x-21205)=x := by omega
  simpa only [hn] using h

theorem covered : Claim 20949 21236 := (glue (glue (glue interval20949 interval20981) (glue interval21013 interval21045)) (glue (glue interval21077 interval21109) (glue interval21141 (glue interval21173 interval21205))))

#print axioms covered
end WiderH2V38Part04
