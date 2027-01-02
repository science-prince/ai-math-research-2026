import GridRefineSparse
namespace CubicGridPost1920
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
def pack11 : CompactPack := ⟨11,.bits 0x198,[⟨1,10,1,[0,4]⟩,
⟨2,10,1,[4,6]⟩,
⟨3,10,1,[0,4]⟩,
⟨5,10,1,[4,6]⟩,
⟨6,10,1,[0]⟩,
⟨7,10,1,[2,4]⟩,
⟨8,10,1,[0,4,8]⟩]⟩
theorem verified11 : verifyGrouped pack11=true := by decide +kernel
def item11 : CheckedPeriod := checked pack11 verified11
#print axioms verified11
def pack17 : CompactPack := ⟨17,.bits 0xd02c,[⟨0,8,1,[2]⟩,
⟨1,8,1,[0,6]⟩,
⟨4,8,1,[2,4]⟩,
⟨5,8,1,[6]⟩,
⟨6,8,1,[0,2,4,6]⟩,
⟨7,8,2,[6]⟩,
⟨8,8,1,[0,2,4,6]⟩,
⟨14,8,1,[0,2,4,6]⟩,
⟨15,8,2,[6]⟩]⟩
theorem verified17 : verifyGrouped pack17=true := by decide +kernel
def item17 : CheckedPeriod := checked pack17 verified17
#print axioms verified17
def pack97 : CompactPack := ⟨97,.bits 0x100000400682008018401820,[⟨1,24,2,[10]⟩,
⟨4,24,1,[4]⟩,
⟨9,24,1,[10]⟩,
⟨14,24,2,[20]⟩,
⟨35,24,2,[14]⟩,
⟨38,24,1,[10,22]⟩,
⟨39,24,1,[8]⟩,
⟨47,24,2,[20]⟩,
⟨69,24,2,[2]⟩]⟩
theorem verified97 : verifyGrouped pack97=true := by decide +kernel
def item97 : CheckedPeriod := checked pack97 verified97
#print axioms verified97
def pack109 : CompactPack := ⟨109,.bits 0x108008800004000600120400,[⟨35,36,3,[4]⟩,
⟨43,12,1,[4]⟩,
⟨69,12,1,[10]⟩,
⟨73,12,1,[2,10]⟩,
⟨83,12,3,[4]⟩,
⟨94,12,1,[4]⟩]⟩
theorem verified109 : verifyGrouped pack109=true := by decide +kernel
def item109 : CheckedPeriod := checked pack109 verified109
#print axioms verified109
def pack157 : CompactPack := ⟨157,.listed [38,122],[⟨95,12,1,[2]⟩,
⟨98,12,1,[8]⟩]⟩
theorem verified157 : verifyGrouped pack157=true := by decide +kernel
def item157 : CheckedPeriod := checked pack157 verified157
#print axioms verified157
def pack229 : CompactPack := ⟨229,.listed [76,108],[⟨109,12,1,[4]⟩,
⟨181,12,1,[4]⟩]⟩
theorem verified229 : verifyGrouped pack229=true := by decide +kernel
def item229 : CheckedPeriod := checked pack229 verified229
#print axioms verified229
def pack241 : CompactPack := ⟨241,.bits 0x2250189810800310a2403431c0040e22a229342304242164802b10400,[⟨0,120,1,[32,92]⟩,
⟨3,120,1,[22,82]⟩,
⟨5,120,1,[106]⟩,
⟨6,120,1,[106,110]⟩,
⟨8,120,1,[2,32,52,92,112]⟩,
⟨11,120,1,[26,58,98,100,106]⟩,
⟨20,120,2,[106]⟩,
⟨24,120,1,[22,52,82,112]⟩,
⟨33,120,1,[88,112]⟩,
⟨36,120,1,[2,64]⟩,
⟨53,120,2,[26]⟩,
⟨66,120,2,[56]⟩,
⟨67,120,1,[50,110]⟩,
⟨71,120,2,[22]⟩,
⟨75,120,2,[28]⟩,
⟨78,120,2,[88,118]⟩,
⟨79,120,2,[58]⟩,
⟨82,120,2,[22,118]⟩,
⟨99,120,1,[118]⟩,
⟨105,120,1,[46,106]⟩,
⟨113,120,2,[26]⟩,
⟨115,120,1,[52,112]⟩,
⟨121,120,2,[118]⟩,
⟨125,120,1,[16,116]⟩,
⟨127,120,1,[4,28,64,88]⟩,
⟨133,120,2,[112]⟩,
⟨139,120,2,[106]⟩,
⟨142,120,1,[88]⟩,
⟨146,120,2,[8]⟩,
⟨150,120,1,[34,58,82,106]⟩,
⟨173,120,1,[40]⟩,
⟨178,120,1,[88]⟩,
⟨180,120,2,[58]⟩,
⟨183,120,1,[40,100]⟩,
⟨189,120,1,[2,82]⟩,
⟨190,120,1,[28,52]⟩,
⟨193,120,2,[8,16,56,106]⟩,
⟨203,120,1,[2,8,32]⟩,
⟨212,120,2,[76]⟩,
⟨213,120,2,[82]⟩,
⟨217,120,2,[82,118]⟩,
⟨218,120,1,[34,50,52,64,82,110]⟩,
⟨224,120,2,[8,16,98]⟩,
⟨226,120,1,[10,22,50,70,82,110]⟩,
⟨231,120,2,[2]⟩,
⟨237,120,2,[76]⟩]⟩
theorem verified241 : verifyGrouped pack241=true := by decide +kernel
def item241 : CheckedPeriod := checked pack241 verified241
#print axioms verified241
def pack251 : CompactPack := ⟨251,.listed [117,169],[⟨181,10,1,[4,8]⟩]⟩
theorem verified251 : verifyGrouped pack251=true := by decide +kernel
def item251 : CheckedPeriod := checked pack251 verified251
#print axioms verified251
def pack331 : CompactPack := ⟨331,.listed [142,330],[⟨152,30,1,[8]⟩,
⟨172,30,1,[2,22]⟩]⟩
theorem verified331 : verifyGrouped pack331=true := by decide +kernel
def item331 : CheckedPeriod := checked pack331 verified331
#print axioms verified331
def pack409 : CompactPack := ⟨409,.bits 0x1000000000000000000000000000200000000000020000000000000000040000000000000000000000000000000000000000000,[⟨8,24,1,[4]⟩,
⟨99,24,1,[20]⟩,
⟨134,24,1,[2,14,22]⟩]⟩
theorem verified409 : verifyGrouped pack409=true := by decide +kernel
def item409 : CheckedPeriod := checked pack409 verified409
#print axioms verified409
def pack641 : CompactPack := ⟨641,.bits 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000200000000,[⟨146,40,1,[12,16,32]⟩]⟩
theorem verified641 : verifyGrouped pack641=true := by decide +kernel
def item641 : CheckedPeriod := checked pack641 verified641
#print axioms verified641
def pack809 : CompactPack := ⟨809,.listed [2,447],[⟨336,8,1,[0,4]⟩,
⟨439,8,1,[6]⟩]⟩
theorem verified809 : verifyGrouped pack809=true := by decide +kernel
def item809 : CheckedPeriod := checked pack809 verified809
#print axioms verified809
def pack1033 : CompactPack := ⟨1033,.listed [230],[⟨678,24,1,[4]⟩]⟩
theorem verified1033 : verifyGrouped pack1033=true := by decide +kernel
def item1033 : CheckedPeriod := checked pack1033 verified1033
#print axioms verified1033
def pack1481 : CompactPack := ⟨1481,.listed [743],[⟨836,40,1,[18]⟩]⟩
theorem verified1481 : verifyGrouped pack1481=true := by decide +kernel
def item1481 : CheckedPeriod := checked pack1481 verified1481
#print axioms verified1481
def pack1933 : CompactPack := ⟨1933,.listed [599],[⟨860,12,1,[4]⟩]⟩
theorem verified1933 : verifyGrouped pack1933=true := by decide +kernel
def item1933 : CheckedPeriod := checked pack1933 verified1933
#print axioms verified1933
def pack2341 : CompactPack := ⟨2341,.listed [415],[⟨2179,60,1,[52]⟩]⟩
theorem verified2341 : verifyGrouped pack2341=true := by decide +kernel
def item2341 : CheckedPeriod := checked pack2341 verified2341
#print axioms verified2341
def pack4951 : CompactPack := ⟨4951,.listed [4651],[⟨2687,30,1,[16]⟩]⟩
theorem verified4951 : verifyGrouped pack4951=true := by decide +kernel
def item4951 : CheckedPeriod := checked pack4951 verified4951
#print axioms verified4951
end CubicGridPost1920
