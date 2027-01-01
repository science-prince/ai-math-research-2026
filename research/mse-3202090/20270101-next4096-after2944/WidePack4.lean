import GridRefineSparse
namespace CubicGridPost2944
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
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
def pack19 : CompactPack := ⟨19,.bits 0x8990,[⟨1,6,1,[2]⟩,
⟨2,18,1,[4]⟩,
⟨3,18,1,[10]⟩,
⟨4,6,1,[2]⟩,
⟨6,18,1,[16]⟩,
⟨12,6,3,[2]⟩,
⟨13,18,1,[2]⟩,
⟨15,18,1,[14]⟩,
⟨16,18,1,[4]⟩]⟩
theorem verified19 : verifyGrouped pack19=true := by decide +kernel
def item19 : CheckedPeriod := checked pack19 verified19
#print axioms verified19
def pack71 : CompactPack := ⟨71,.bits 0x6042a4433cc2254006,[⟨4,70,1,[16,26,28,46,48,68]⟩,
⟨5,70,1,[22,52,62]⟩,
⟨8,70,1,[26,46,56,66]⟩,
⟨9,70,1,[6,16,46,54]⟩,
⟨12,70,1,[26,46,66]⟩,
⟨16,10,1,[0]⟩,
⟨26,70,1,[0,60]⟩,
⟨27,70,1,[2,6,12,16,26,62]⟩,
⟨32,70,1,[16]⟩,
⟨33,70,1,[26,56]⟩,
⟨34,70,1,[46,56,66]⟩,
⟨38,10,1,[4]⟩,
⟨47,10,1,[0,6,8]⟩,
⟨51,70,1,[48,68]⟩,
⟨52,10,1,[2,4]⟩,
⟨53,70,1,[6,16,26]⟩,
⟨56,70,1,[16]⟩,
⟨58,70,1,[18,38,48]⟩,
⟨60,70,1,[46]⟩,
⟨63,10,1,[8]⟩,
⟨64,10,1,[2,4,6]⟩,
⟨69,70,1,[16,18,46,58]⟩]⟩
theorem verified71 : verifyGrouped pack71=true := by decide +kernel
def item71 : CheckedPeriod := checked pack71 verified71
#print axioms verified71
def pack179 : CompactPack := ⟨179,.listed [2],[⟨163,2,1,[0]⟩]⟩
theorem verified179 : verifyGrouped pack179=true := by decide +kernel
def item179 : CheckedPeriod := checked pack179 verified179
#print axioms verified179
def pack181 : CompactPack := ⟨181,.bits 0x58b02e415340c0349281e4024100c0b0a19d0346800,[⟨0,60,1,[8,20,26,38,50,58]⟩,
⟨3,180,1,[112,172]⟩,
⟨17,60,1,[26]⟩,
⟨18,60,1,[16,22]⟩,
⟨22,180,1,[88]⟩,
⟨27,60,1,[40]⟩,
⟨28,60,1,[2,32]⟩,
⟨33,180,1,[16,52,76,112,176]⟩,
⟨34,60,1,[22,28,40,52]⟩,
⟨37,60,1,[28]⟩,
⟨38,180,1,[32,52,92,112]⟩,
⟨43,60,1,[46]⟩,
⟨44,60,1,[44,56]⟩,
⟨45,60,1,[16,28,32,46,52,56]⟩,
⟨50,60,1,[8,20]⟩,
⟨57,60,3,[52]⟩,
⟨58,60,1,[10,14,38,40,50,58]⟩,
⟨59,60,1,[58]⟩,
⟨64,60,1,[10,52,58]⟩,
⟨65,60,3,[52]⟩,
⟨67,180,1,[22,88,148]⟩,
⟨69,60,3,[26]⟩,
⟨72,60,3,[58]⟩,
⟨73,180,1,[2]⟩,
⟨81,60,1,[58]⟩,
⟨82,60,3,[28]⟩,
⟨85,60,1,[16,58]⟩,
⟨86,180,1,[52,172]⟩,
⟨87,60,1,[52]⟩,
⟨91,180,1,[176]⟩,
⟨92,180,1,[16]⟩,
⟨93,60,3,[4]⟩,
⟨98,180,1,[58,178]⟩,
⟨106,60,1,[2,14,22,34,58]⟩,
⟨109,60,1,[28,46]⟩,
⟨111,60,1,[32]⟩,
⟨112,180,1,[4,82,124]⟩,
⟨114,60,1,[4]⟩,
⟨115,180,1,[58]⟩,
⟨119,60,3,[32]⟩,
⟨124,180,1,[134]⟩,
⟨128,180,1,[68]⟩,
⟨130,60,1,[4,16,28]⟩,
⟨135,60,1,[4,16,28,52]⟩,
⟨136,60,1,[16,28,40]⟩,
⟨137,180,1,[52,112]⟩,
⟨141,60,1,[8,56]⟩,
⟨142,60,1,[28,40]⟩,
⟨147,60,1,[56]⟩,
⟨148,180,1,[28,46]⟩,
⟨149,60,1,[8,20,28,32,40,52]⟩,
⟨157,60,1,[58]⟩,
⟨160,60,1,[8,26,56]⟩,
⟨161,180,1,[62]⟩,
⟨164,60,3,[46,56]⟩,
⟨166,60,1,[22,52]⟩,
⟨173,60,3,[26]⟩,
⟨173,180,1,[98]⟩,
⟨175,180,1,[106,142]⟩,
⟨177,60,1,[16,46,56,58]⟩,
⟨178,60,3,[14,16]⟩,
⟨178,180,1,[82]⟩,
⟨179,60,3,[28]⟩]⟩
theorem verified181 : verifyGrouped pack181=true := by decide +kernel
def item181 : CheckedPeriod := checked pack181 verified181
#print axioms verified181
def pack239 : CompactPack := ⟨239,.listed [2],[⟨218,2,1,[0]⟩]⟩
theorem verified239 : verifyGrouped pack239=true := by decide +kernel
def item239 : CheckedPeriod := checked pack239 verified239
#print axioms verified239
def pack257 : CompactPack := ⟨257,.bits 0x5000200000000000800000000000000000000000000100004000000000020004,[⟨7,8,1,[6]⟩,
⟨9,8,1,[0]⟩,
⟨74,8,2,[6]⟩,
⟨106,8,1,[0]⟩,
⟨224,8,1,[0,4,6]⟩]⟩
theorem verified257 : verifyGrouped pack257=true := by decide +kernel
def item257 : CheckedPeriod := checked pack257 verified257
#print axioms verified257
def pack271 : CompactPack := ⟨271,.bits 0x200004480000000a10120001044800000900000100800810004110100000000404,[⟨14,30,1,[22]⟩,
⟨39,30,3,[2]⟩,
⟨50,90,1,[82]⟩,
⟨83,90,3,[76]⟩,
⟨97,90,1,[82]⟩,
⟨102,90,1,[52]⟩,
⟨117,90,1,[10]⟩,
⟨125,90,1,[58,76]⟩,
⟨138,90,3,[16]⟩,
⟨157,30,1,[28]⟩,
⟨158,30,3,[2]⟩,
⟨213,90,3,[52]⟩,
⟨244,30,1,[10,16,28]⟩,
⟨256,90,1,[52,82]⟩]⟩
theorem verified271 : verifyGrouped pack271=true := by decide +kernel
def item271 : CheckedPeriod := checked pack271 verified271
#print axioms verified271
def pack409 : CompactPack := ⟨409,.bits 0x101000000000000000000000000200000000a000000004000000000000000000000000000000000000000000000000000000000,[⟨39,24,1,[10,16,22]⟩,
⟨253,24,1,[14]⟩,
⟨264,24,1,[22]⟩,
⟨325,24,1,[10,20,22]⟩]⟩
theorem verified409 : verifyGrouped pack409=true := by decide +kernel
def item409 : CheckedPeriod := checked pack409 verified409
#print axioms verified409
def pack521 : CompactPack := ⟨521,.bits 0x10000000000000000000000000000000000000000000000000000000000000002000000000040000000000000000000000000100000000004,[⟨84,40,1,[24]⟩,
⟨105,40,1,[18,38]⟩,
⟨124,40,1,[14,34]⟩,
⟨216,40,1,[8,32]⟩]⟩
theorem verified521 : verifyGrouped pack521=true := by decide +kernel
def item521 : CheckedPeriod := checked pack521 verified521
#print axioms verified521
def pack631 : CompactPack := ⟨631,.bits 0x20000000004000000000000000000008000000000000000008010000000000000000008000000000002000000020000004001000000000404000000001000000000008008000000000000000000008,[⟨132,630,1,[82,352,532]⟩,
⟨144,630,1,[74]⟩,
⟨188,630,1,[398]⟩,
⟨202,90,1,[88]⟩,
⟨322,630,1,[46,316]⟩,
⟨362,90,1,[46]⟩,
⟨384,630,1,[226]⟩,
⟨525,630,1,[112]⟩,
⟨562,630,1,[136,496]⟩,
⟨574,630,1,[340]⟩,
⟨578,630,1,[406]⟩,
⟨618,30,1,[22]⟩]⟩
theorem verified631 : verifyGrouped pack631=true := by decide +kernel
def item631 : CheckedPeriod := checked pack631 verified631
#print axioms verified631
def pack757 : CompactPack := ⟨757,.bits 0x4000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000020000,[⟨745,252,3,[190]⟩]⟩
theorem verified757 : verifyGrouped pack757=true := by decide +kernel
def item757 : CheckedPeriod := checked pack757 verified757
#print axioms verified757
def pack853 : CompactPack := ⟨853,.listed [519],[⟨155,12,1,[10]⟩]⟩
theorem verified853 : verifyGrouped pack853=true := by decide +kernel
def item853 : CheckedPeriod := checked pack853 verified853
#print axioms verified853
def pack1021 : CompactPack := ⟨1021,.listed [2,796],[⟨84,60,1,[16,52]⟩,
⟨136,60,1,[40]⟩]⟩
theorem verified1021 : verifyGrouped pack1021=true := by decide +kernel
def item1021 : CheckedPeriod := checked pack1021 verified1021
#print axioms verified1021
def pack1201 : CompactPack := ⟨1201,.bits 0x40000100000000100000000000000000000000000000000000000008018000000000000000010000000000000000000000400000000000000100000000000000000004000000010000000000000000000800000000000000,[⟨231,120,2,[32,116]⟩,
⟨430,120,2,[16]⟩,
⟨853,120,1,[88,92]⟩,
⟨1080,120,2,[46,112]⟩]⟩
theorem verified1201 : verifyGrouped pack1201=true := by decide +kernel
def item1201 : CheckedPeriod := checked pack1201 verified1201
#print axioms verified1201
def pack1471 : CompactPack := ⟨1471,.listed [426],[⟨1131,30,1,[22]⟩]⟩
theorem verified1471 : verifyGrouped pack1471=true := by decide +kernel
def item1471 : CheckedPeriod := checked pack1471 verified1471
#print axioms verified1471
def pack1531 : CompactPack := ⟨1531,.bits 0x1100000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000,[⟨430,30,3,[26]⟩,
⟨504,90,1,[64]⟩]⟩
theorem verified1531 : verifyGrouped pack1531=true := by decide +kernel
def item1531 : CheckedPeriod := checked pack1531 verified1531
#print axioms verified1531
def pack1861 : CompactPack := ⟨1861,.listed [409],[⟨971,60,1,[40]⟩]⟩
theorem verified1861 : verifyGrouped pack1861=true := by decide +kernel
def item1861 : CheckedPeriod := checked pack1861 verified1861
#print axioms verified1861
def pack2087 : CompactPack := ⟨2087,.listed [2],[⟨1912,2,1,[0]⟩]⟩
theorem verified2087 : verifyGrouped pack2087=true := by decide +kernel
def item2087 : CheckedPeriod := checked pack2087 verified2087
#print axioms verified2087
def pack2281 : CompactPack := ⟨2281,.listed [596,2196],[⟨1876,120,1,[26]⟩,
⟨2037,120,1,[116]⟩]⟩
theorem verified2281 : verifyGrouped pack2281=true := by decide +kernel
def item2281 : CheckedPeriod := checked pack2281 verified2281
#print axioms verified2281
def pack3001 : CompactPack := ⟨3001,.listed [1788,1869],[⟨806,120,1,[62]⟩,
⟨2961,120,1,[86]⟩]⟩
theorem verified3001 : verifyGrouped pack3001=true := by decide +kernel
def item3001 : CheckedPeriod := checked pack3001 verified3001
#print axioms verified3001
def pack3511 : CompactPack := ⟨3511,.listed [1145],[⟨3033,90,1,[76]⟩]⟩
theorem verified3511 : verifyGrouped pack3511=true := by decide +kernel
def item3511 : CheckedPeriod := checked pack3511 verified3511
#print axioms verified3511
def pack4001 : CompactPack := ⟨4001,.listed [303],[⟨1286,40,1,[38]⟩]⟩
theorem verified4001 : verifyGrouped pack4001=true := by decide +kernel
def item4001 : CheckedPeriod := checked pack4001 verified4001
#print axioms verified4001
end CubicGridPost2944
