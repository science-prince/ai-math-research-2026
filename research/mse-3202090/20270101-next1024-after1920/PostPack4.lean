import GridRefineSparse
namespace CubicGridPost1920
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
def pack19 : CompactPack := ⟨19,.bits 0x8190,[⟨1,6,1,[2]⟩,
⟨4,6,1,[2]⟩,
⟨12,6,3,[2]⟩]⟩
theorem verified19 : verifyGrouped pack19=true := by decide +kernel
def item19 : CheckedPeriod := checked pack19 verified19
#print axioms verified19
def pack37 : CompactPack := ⟨37,.bits 0xa046d8814,[⟨2,12,1,[2,4]⟩,
⟨3,12,1,[10]⟩,
⟨7,12,1,[4,8]⟩,
⟨9,12,3,[10]⟩,
⟨17,12,1,[2]⟩,
⟨21,12,1,[4,10]⟩,
⟨23,36,1,[2,14,32]⟩,
⟨29,12,3,[4]⟩,
⟨29,36,1,[32]⟩,
⟨31,12,1,[2,8,10]⟩,
⟨32,36,1,[34]⟩,
⟨35,12,1,[4]⟩]⟩
theorem verified37 : verifyGrouped pack37=true := by decide +kernel
def item37 : CheckedPeriod := checked pack37 verified37
#print axioms verified37
def pack103 : CompactPack := ⟨103,.listed [9],[⟨61,6,1,[4]⟩]⟩
theorem verified103 : verifyGrouped pack103=true := by decide +kernel
def item103 : CheckedPeriod := checked pack103 verified103
#print axioms verified103
def pack127 : CompactPack := ⟨127,.bits 0x400100100004002088000000000002,[⟨10,126,1,[56,74,92]⟩,
⟨20,126,1,[16]⟩,
⟨42,126,1,[28,82,118]⟩,
⟨59,126,1,[80]⟩,
⟨85,126,1,[28,64,70,106]⟩]⟩
theorem verified127 : verifyGrouped pack127=true := by decide +kernel
def item127 : CheckedPeriod := checked pack127 verified127
#print axioms verified127
def pack179 : CompactPack := ⟨179,.listed [2],[⟨163,2,1,[0]⟩]⟩
theorem verified179 : verifyGrouped pack179=true := by decide +kernel
def item179 : CheckedPeriod := checked pack179 verified179
#print axioms verified179
def pack181 : CompactPack := ⟨181,.bits 0x50b00200104080109001e00241000000209d0044800,[⟨3,180,1,[22]⟩,
⟨17,60,1,[46,56]⟩,
⟨27,60,1,[16]⟩,
⟨28,60,1,[32]⟩,
⟨34,60,1,[52]⟩,
⟨35,60,1,[34]⟩,
⟨53,60,1,[40]⟩,
⟨57,180,1,[106,166]⟩,
⟨58,60,1,[38,46,58]⟩,
⟨65,180,1,[92]⟩,
⟨72,60,3,[58]⟩,
⟨72,180,1,[22]⟩,
⟨76,180,1,[166]⟩,
⟨77,180,1,[20]⟩,
⟨81,60,1,[58]⟩,
⟨85,60,1,[16]⟩,
⟨107,60,1,[10]⟩,
⟨119,180,1,[76,136]⟩,
⟨135,60,1,[16]⟩,
⟨147,60,1,[2,10,26,32,56]⟩,
⟨149,60,1,[2,26,46]⟩,
⟨153,180,1,[22]⟩,
⟨154,180,1,[136,172]⟩,
⟨177,60,1,[26,46]⟩,
⟨178,60,3,[16]⟩,
⟨178,180,1,[140]⟩]⟩
theorem verified181 : verifyGrouped pack181=true := by decide +kernel
def item181 : CheckedPeriod := checked pack181 verified181
#print axioms verified181
def pack193 : CompactPack := ⟨193,.bits 0x8000000000080000000000000000100000000000000002,[⟨61,24,1,[16]⟩,
⟨90,24,2,[4]⟩,
⟨128,24,1,[4]⟩]⟩
theorem verified193 : verifyGrouped pack193=true := by decide +kernel
def item193 : CheckedPeriod := checked pack193 verified193
#print axioms verified193
def pack271 : CompactPack := ⟨271,.bits 0x200000000040000000000000004000000000000000000000000000000000000000,[⟨97,90,1,[82]⟩,
⟨147,30,1,[4]⟩,
⟨247,30,1,[26]⟩]⟩
theorem verified271 : verifyGrouped pack271=true := by decide +kernel
def item271 : CheckedPeriod := checked pack271 verified271
#print axioms verified271
def pack401 : CompactPack := ⟨401,.bits 0x100000000000800000000000000000000000000080000000000000000000000000000000000000000000000,[⟨323,40,2,[28]⟩,
⟨368,40,1,[22]⟩]⟩
theorem verified401 : verifyGrouped pack401=true := by decide +kernel
def item401 : CheckedPeriod := checked pack401 verified401
#print axioms verified401
def pack601 : CompactPack := ⟨601,.bits 0x800100000000000000000000000000000000002000000000000000000000000000000000000000400001000040001000000000000040000000000000000000000000000000000000000,[⟨191,120,1,[58]⟩,
⟨258,120,1,[22]⟩,
⟨300,120,1,[50,74]⟩,
⟨340,120,1,[10]⟩,
⟨465,120,1,[4,46,94]⟩]⟩
theorem verified601 : verifyGrouped pack601=true := by decide +kernel
def item601 : CheckedPeriod := checked pack601 verified601
#print axioms verified601
def pack631 : CompactPack := ⟨631,.bits 0x80000000000000000000000000000000000000000000000002000100000000000000000000000004000000000000000000000000000000,[⟨75,630,1,[62]⟩,
⟨174,630,1,[496]⟩,
⟨351,630,1,[592]⟩,
⟨435,630,1,[46]⟩]⟩
theorem verified631 : verifyGrouped pack631=true := by decide +kernel
def item631 : CheckedPeriod := checked pack631 verified631
#print axioms verified631
def pack977 : CompactPack := ⟨977,.bits 0xa00000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨260,8,2,[0]⟩,
⟨750,8,1,[4]⟩]⟩
theorem verified977 : verifyGrouped pack977=true := by decide +kernel
def item977 : CheckedPeriod := checked pack977 verified977
#print axioms verified977
def pack1361 : CompactPack := ⟨1361,.listed [861],[⟨618,40,1,[34]⟩]⟩
theorem verified1361 : verifyGrouped pack1361=true := by decide +kernel
def item1361 : CheckedPeriod := checked pack1361 verified1361
#print axioms verified1361
def pack1543 : CompactPack := ⟨1543,.listed [1542],[⟨1385,6,1,[2]⟩]⟩
theorem verified1543 : verifyGrouped pack1543=true := by decide +kernel
def item1543 : CheckedPeriod := checked pack1543 verified1543
#print axioms verified1543
def pack2281 : CompactPack := ⟨2281,.listed [1509],[⟨1958,120,1,[28,88]⟩]⟩
theorem verified2281 : verifyGrouped pack2281=true := by decide +kernel
def item2281 : CheckedPeriod := checked pack2281 verified2281
#print axioms verified2281
def pack3061 : CompactPack := ⟨3061,.listed [1698],[⟨2869,180,1,[52]⟩]⟩
theorem verified3061 : verifyGrouped pack3061=true := by decide +kernel
def item3061 : CheckedPeriod := checked pack3061 verified3061
#print axioms verified3061
def pack3181 : CompactPack := ⟨3181,.listed [1183],[⟨2744,60,1,[58]⟩]⟩
theorem verified3181 : verifyGrouped pack3181=true := by decide +kernel
def item3181 : CheckedPeriod := checked pack3181 verified3181
#print axioms verified3181
end CubicGridPost1920
