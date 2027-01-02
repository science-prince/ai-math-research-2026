import GridRefineSparse
namespace CubicGridPost1920
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
def pack5 : CompactPack := ⟨5,.listed [2,3],[⟨1,4,1,[0,2]⟩,
⟨2,4,1,[0]⟩,
⟨3,4,1,[2]⟩]⟩
theorem verified5 : verifyGrouped pack5=true := by decide +kernel
def item5 : CheckedPeriod := checked pack5 verified5
#print axioms verified5
def pack71 : CompactPack := ⟨71,.bits 0x600024413c42000006,[⟨6,70,1,[22,42,62]⟩,
⟨8,70,1,[26,46,56,66]⟩,
⟨39,70,1,[0,18,20,40,48,68]⟩,
⟨43,70,1,[2]⟩,
⟨47,10,1,[8]⟩,
⟨52,10,1,[2]⟩,
⟨56,70,1,[16]⟩,
⟨60,70,1,[32]⟩,
⟨63,10,1,[6]⟩,
⟨64,10,1,[2,6]⟩]⟩
theorem verified71 : verifyGrouped pack71=true := by decide +kernel
def item71 : CheckedPeriod := checked pack71 verified71
#print axioms verified71
def pack89 : CompactPack := ⟨89,.bits 0x85000000000,[⟨18,8,1,[2]⟩,
⟨79,8,1,[0,4]⟩]⟩
theorem verified89 : verifyGrouped pack89=true := by decide +kernel
def item89 : CheckedPeriod := checked pack89 verified89
#print axioms verified89
def pack139 : CompactPack := ⟨139,.listed [2],[⟨80,6,1,[4]⟩]⟩
theorem verified139 : verifyGrouped pack139=true := by decide +kernel
def item139 : CheckedPeriod := checked pack139 verified139
#print axioms verified139
def pack173 : CompactPack := ⟨173,.listed [81],[⟨147,4,1,[0]⟩]⟩
theorem verified173 : verifyGrouped pack173=true := by decide +kernel
def item173 : CheckedPeriod := checked pack173 verified173
#print axioms verified173
def pack197 : CompactPack := ⟨197,.listed [15,182],[⟨23,4,1,[0]⟩,
⟨57,4,1,[2]⟩]⟩
theorem verified197 : verifyGrouped pack197=true := by decide +kernel
def item197 : CheckedPeriod := checked pack197 verified197
#print axioms verified197
def pack281 : CompactPack := ⟨281,.bits 0x4000002000000000000000040000010000000000000000000000000,[⟨9,40,1,[36]⟩,
⟨27,280,1,[242]⟩,
⟨80,280,1,[36]⟩,
⟨190,40,1,[0]⟩,
⟨202,280,1,[220]⟩]⟩
theorem verified281 : verifyGrouped pack281=true := by decide +kernel
def item281 : CheckedPeriod := checked pack281 verified281
#print axioms verified281
def pack337 : CompactPack := ⟨337,.bits 0x40000000000000000000000000040000000000000000000000000000000000004,[⟨27,24,1,[2,10,14,22]⟩,
⟨173,24,2,[10]⟩]⟩
theorem verified337 : verifyGrouped pack337=true := by decide +kernel
def item337 : CheckedPeriod := checked pack337 verified337
#print axioms verified337
def pack449 : CompactPack := ⟨449,.listed [123],[⟨50,8,1,[0]⟩]⟩
theorem verified449 : verifyGrouped pack449=true := by decide +kernel
def item449 : CheckedPeriod := checked pack449 verified449
#print axioms verified449
def pack521 : CompactPack := ⟨521,.listed [13,107],[⟨105,40,1,[2,22]⟩]⟩
theorem verified521 : verifyGrouped pack521=true := by decide +kernel
def item521 : CheckedPeriod := checked pack521 verified521
#print axioms verified521
def pack691 : CompactPack := ⟨691,.listed [490],[⟨561,30,1,[22]⟩]⟩
theorem verified691 : verifyGrouped pack691=true := by decide +kernel
def item691 : CheckedPeriod := checked pack691 verified691
#print axioms verified691
def pack911 : CompactPack := ⟨911,.listed [501],[⟨150,10,1,[8]⟩]⟩
theorem verified911 : verifyGrouped pack911=true := by decide +kernel
def item911 : CheckedPeriod := checked pack911 verified911
#print axioms verified911
def pack1291 : CompactPack := ⟨1291,.listed [2],[⟨752,30,1,[2]⟩]⟩
theorem verified1291 : verifyGrouped pack1291=true := by decide +kernel
def item1291 : CheckedPeriod := checked pack1291 verified1291
#print axioms verified1291
def pack1657 : CompactPack := ⟨1657,.listed [770,1552],[⟨1177,24,1,[4,10,20]⟩]⟩
theorem verified1657 : verifyGrouped pack1657=true := by decide +kernel
def item1657 : CheckedPeriod := checked pack1657 verified1657
#print axioms verified1657
def pack2161 : CompactPack := ⟨2161,.listed [2120],[⟨156,120,1,[10]⟩]⟩
theorem verified2161 : verifyGrouped pack2161=true := by decide +kernel
def item2161 : CheckedPeriod := checked pack2161 verified2161
#print axioms verified2161
def pack3001 : CompactPack := ⟨3001,.listed [2504],[⟨2317,120,1,[106]⟩]⟩
theorem verified3001 : verifyGrouped pack3001=true := by decide +kernel
def item3001 : CheckedPeriod := checked pack3001 verified3001
#print axioms verified3001
def pack3361 : CompactPack := ⟨3361,.listed [919],[⟨2244,840,1,[502]⟩]⟩
theorem verified3361 : verifyGrouped pack3361=true := by decide +kernel
def item3361 : CheckedPeriod := checked pack3361 verified3361
#print axioms verified3361
end CubicGridPost1920
