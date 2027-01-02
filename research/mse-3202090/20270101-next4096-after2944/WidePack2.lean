import GridRefineSparse
namespace CubicGridPost2944
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
def pack5 : CompactPack := ⟨5,.listed [2,3],[⟨1,4,1,[0,2]⟩,
⟨2,4,1,[0]⟩,
⟨3,4,1,[2]⟩]⟩
theorem verified5 : verifyGrouped pack5=true := by decide +kernel
def item5 : CheckedPeriod := checked pack5 verified5
#print axioms verified5
def pack31 : CompactPack := ⟨31,.bits 0x5061860a,[⟨1,30,1,[14,22,26]⟩,
⟨2,30,1,[14,16,28]⟩,
⟨3,30,1,[10,20]⟩,
⟨4,30,1,[4,10,26,28]⟩,
⟨5,30,1,[4,10,22]⟩,
⟨6,30,1,[20]⟩,
⟨7,30,1,[8,22]⟩,
⟨9,30,1,[4,10,14]⟩,
⟨10,30,1,[4,8,14,16]⟩,
⟨11,30,1,[2,20,22,26,28]⟩,
⟨12,30,1,[4,10,26]⟩,
⟨14,30,1,[8,10,28]⟩,
⟨15,30,1,[2,4,26]⟩,
⟨16,30,1,[2,8,14,20,26]⟩,
⟨18,30,1,[2,10,16,20,22,26]⟩,
⟨19,30,1,[10,20]⟩,
⟨20,30,1,[2,20,22,28]⟩,
⟨21,30,1,[10,20]⟩,
⟨22,30,1,[2,4,8,10,14,16,20,22,26,28]⟩,
⟨23,30,1,[2,4,8,14,26]⟩,
⟨24,30,1,[4,8]⟩,
⟨26,30,1,[8,10,20,28]⟩,
⟨27,30,1,[2,14,20]⟩,
⟨28,30,1,[16,26]⟩]⟩
theorem verified31 : verifyGrouped pack31=true := by decide +kernel
def item31 : CheckedPeriod := checked pack31 verified31
#print axioms verified31
def pack97 : CompactPack := ⟨97,.bits 0x1240004706c30d8398001920,[⟨1,24,2,[4,10]⟩,
⟨2,24,1,[10,20,22]⟩,
⟨4,24,1,[4]⟩,
⟨5,24,2,[20]⟩,
⟨9,24,1,[2,4,10]⟩,
⟨15,24,2,[16]⟩,
⟨19,24,1,[4,16]⟩,
⟨25,24,1,[8]⟩,
⟨27,24,1,[2,14]⟩,
⟨35,24,2,[14,22]⟩,
⟨38,24,1,[4,20,22]⟩,
⟨39,24,1,[8]⟩,
⟨46,24,1,[4,10,16,22]⟩,
⟨47,24,2,[14,20]⟩,
⟨56,24,2,[14,20]⟩,
⟨65,24,1,[8,16]⟩,
⟨76,24,1,[8,20]⟩,
⟨84,24,1,[4,16]⟩,
⟨88,24,2,[16]⟩,
⟨89,24,2,[4,20]⟩,
⟨94,24,1,[8,16]⟩]⟩
theorem verified97 : verifyGrouped pack97=true := by decide +kernel
def item97 : CheckedPeriod := checked pack97 verified97
#print axioms verified97
def pack139 : CompactPack := ⟨139,.listed [53],[⟨105,6,1,[4]⟩]⟩
theorem verified139 : verifyGrouped pack139=true := by decide +kernel
def item139 : CheckedPeriod := checked pack139 verified139
#print axioms verified139
def pack151 : CompactPack := ⟨151,.bits 0x51200000c0020202100000041000000190024,[⟨8,30,1,[16]⟩,
⟨14,30,1,[10]⟩,
⟨18,30,1,[4]⟩,
⟨32,30,1,[22]⟩,
⟨54,30,1,[8,10,28]⟩,
⟨68,30,1,[22]⟩,
⟨78,30,1,[28]⟩,
⟨87,30,1,[10,16,22]⟩,
⟨88,30,1,[22]⟩,
⟨93,30,1,[16]⟩,
⟨94,30,1,[4,20]⟩,
⟨96,30,1,[14]⟩,
⟨101,30,1,[28]⟩,
⟨113,30,1,[4]⟩,
⟨143,30,1,[20,22,28]⟩,
⟨144,30,1,[10]⟩]⟩
theorem verified151 : verifyGrouped pack151=true := by decide +kernel
def item151 : CheckedPeriod := checked pack151 verified151
#print axioms verified151
def pack283 : CompactPack := ⟨283,.listed [193],[⟨48,6,1,[4]⟩]⟩
theorem verified283 : verifyGrouped pack283=true := by decide +kernel
def item283 : CheckedPeriod := checked pack283 verified283
#print axioms verified283
def pack311 : CompactPack := ⟨311,.bits 0x40000000000000000000000000000000010000000000000000001000,[⟨219,10,1,[6,8]⟩,
⟨243,10,1,[8]⟩]⟩
theorem verified311 : verifyGrouped pack311=true := by decide +kernel
def item311 : CheckedPeriod := checked pack311 verified311
#print axioms verified311
def pack449 : CompactPack := ⟨449,.listed [348,350],[⟨396,8,2,[0]⟩]⟩
theorem verified449 : verifyGrouped pack449=true := by decide +kernel
def item449 : CheckedPeriod := checked pack449 verified449
#print axioms verified449
def pack457 : CompactPack := ⟨457,.bits 0x20000000000000000000200000000000000000000000000000000000000000000000010000000000000000,[⟨59,24,1,[4]⟩,
⟨146,24,1,[2]⟩,
⟨360,24,1,[4,16]⟩]⟩
theorem verified457 : verifyGrouped pack457=true := by decide +kernel
def item457 : CheckedPeriod := checked pack457 verified457
#print axioms verified457
def pack557 : CompactPack := ⟨557,.listed [438],[⟨352,4,1,[2]⟩]⟩
theorem verified557 : verifyGrouped pack557=true := by decide +kernel
def item557 : CheckedPeriod := checked pack557 verified557
#print axioms verified557
def pack641 : CompactPack := ⟨641,.bits 0x800000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000040000000000000000000000000,[⟨15,40,1,[4,12,14]⟩,
⟨250,40,1,[2,10]⟩]⟩
theorem verified641 : verifyGrouped pack641=true := by decide +kernel
def item641 : CheckedPeriod := checked pack641 verified641
#print axioms verified641
def pack811 : CompactPack := ⟨811,.bits 0x1000002000000000000000000000000000100000000000000000000000000000400000000000000000000000000000000000,[⟨144,30,3,[26]⟩,
⟨568,30,1,[28]⟩]⟩
theorem verified811 : verifyGrouped pack811=true := by decide +kernel
def item811 : CheckedPeriod := checked pack811 verified811
#print axioms verified811
def pack829 : CompactPack := ⟨829,.listed [381],[⟨496,12,1,[2]⟩]⟩
theorem verified829 : verifyGrouped pack829=true := by decide +kernel
def item829 : CheckedPeriod := checked pack829 verified829
#print axioms verified829
def pack1033 : CompactPack := ⟨1033,.bits 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨379,24,1,[4,16]⟩,
⟨738,24,1,[16]⟩]⟩
theorem verified1033 : verifyGrouped pack1033=true := by decide +kernel
def item1033 : CheckedPeriod := checked pack1033 verified1033
#print axioms verified1033
def pack1171 : CompactPack := ⟨1171,.listed [696],[⟨399,90,1,[56]⟩]⟩
theorem verified1171 : verifyGrouped pack1171=true := by decide +kernel
def item1171 : CheckedPeriod := checked pack1171 verified1171
#print axioms verified1171
def pack1381 : CompactPack := ⟨1381,.listed [609],[⟨648,60,1,[46]⟩]⟩
theorem verified1381 : verifyGrouped pack1381=true := by decide +kernel
def item1381 : CheckedPeriod := checked pack1381 verified1381
#print axioms verified1381
def pack1699 : CompactPack := ⟨1699,.listed [2],[⟨990,6,1,[4]⟩]⟩
theorem verified1699 : verifyGrouped pack1699=true := by decide +kernel
def item1699 : CheckedPeriod := checked pack1699 verified1699
#print axioms verified1699
def pack1877 : CompactPack := ⟨1877,.listed [2],[⟨781,4,1,[2]⟩]⟩
theorem verified1877 : verifyGrouped pack1877=true := by decide +kernel
def item1877 : CheckedPeriod := checked pack1877 verified1877
#print axioms verified1877
def pack1933 : CompactPack := ⟨1933,.listed [1064],[⟨977,12,1,[4]⟩]⟩
theorem verified1933 : verifyGrouped pack1933=true := by decide +kernel
def item1933 : CheckedPeriod := checked pack1933 verified1933
#print axioms verified1933
def pack2609 : CompactPack := ⟨2609,.listed [1648,2426],[⟨1436,8,2,[4]⟩]⟩
theorem verified2609 : verifyGrouped pack2609=true := by decide +kernel
def item2609 : CheckedPeriod := checked pack2609 verified2609
#print axioms verified2609
def pack2677 : CompactPack := ⟨2677,.listed [1018],[⟨1252,12,1,[10]⟩]⟩
theorem verified2677 : verifyGrouped pack2677=true := by decide +kernel
def item2677 : CheckedPeriod := checked pack2677 verified2677
#print axioms verified2677
def pack3391 : CompactPack := ⟨3391,.listed [2],[⟨1977,30,1,[16]⟩]⟩
theorem verified3391 : verifyGrouped pack3391=true := by decide +kernel
def item3391 : CheckedPeriod := checked pack3391 verified3391
#print axioms verified3391
def pack4241 : CompactPack := ⟨4241,.listed [3838],[⟨2313,40,1,[0]⟩]⟩
theorem verified4241 : verifyGrouped pack4241=true := by decide +kernel
def item4241 : CheckedPeriod := checked pack4241 verified4241
#print axioms verified4241
end CubicGridPost2944
