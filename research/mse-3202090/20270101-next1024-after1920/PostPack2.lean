import GridRefineSparse
namespace CubicGridPost1920
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
def pack29 : CompactPack := ⟨29,.bits 0x212102,[⟨8,28,1,[22]⟩,
⟨18,28,1,[0,4]⟩,
⟨19,4,1,[0]⟩,
⟨20,4,1,[2]⟩]⟩
theorem verified29 : verifyGrouped pack29=true := by decide +kernel
def item29 : CheckedPeriod := checked pack29 verified29
#print axioms verified29
def pack41 : CompactPack := ⟨41,.bits 0x1219a016612,[⟨0,40,1,[6,16,26,36]⟩,
⟨1,40,1,[10,12,32,34]⟩,
⟨2,40,1,[0,4,8,12,16,20,24,28,32,36]⟩,
⟨3,40,1,[0,4,6,12,18,20,32]⟩,
⟨4,40,1,[6,10,14,26,30,34]⟩,
⟨5,40,1,[4,6,10,12,18,22,24,30]⟩,
⟨6,40,1,[0,6,8,16,20,26,28,36]⟩,
⟨7,40,1,[0,12,14,18,22,32,36,38]⟩,
⟨8,40,1,[2,12,18,20,34,38]⟩,
⟨9,40,1,[6,10,16,18,26,30,36,38]⟩,
⟨10,40,1,[2,4,10,24,26,30,32,38]⟩,
⟨11,40,1,[0,4,16,20,24,36]⟩,
⟨12,40,1,[0,12,20,24,26,32,38]⟩,
⟨13,40,1,[2,6,10,14,18,22,26,30,34,38]⟩,
⟨14,40,1,[0,4,20,24]⟩,
⟨17,40,1,[2,8,12,18,22,28,32,38]⟩,
⟨18,40,1,[8,18,22,24,26,28,32,34]⟩,
⟨19,40,1,[2,8,18,20,22,34,36,38]⟩,
⟨20,40,1,[10,12,20,36]⟩,
⟨21,40,1,[4,14,24,34]⟩,
⟨22,40,1,[12,16,18,32,36,38]⟩,
⟨23,40,1,[4,12,20,28,36]⟩,
⟨24,40,1,[4,12,20,28,36]⟩,
⟨25,40,1,[0,4,10,14,20,24,30,34]⟩,
⟨26,40,1,[6,10,22,24,26,36]⟩,
⟨27,40,1,[0,4,6,8,26,32,36]⟩,
⟨29,40,1,[6,12,16,20,24,26,28]⟩,
⟨30,40,1,[2,4,6,16,26,30,34]⟩,
⟨31,40,1,[2,12,22,32]⟩,
⟨32,40,1,[0,8,16,24,32]⟩,
⟨33,40,1,[0,8,16,24,32]⟩,
⟨34,40,1,[2,8,22,28]⟩,
⟨35,40,1,[8,18,28,38]⟩,
⟨36,40,1,[16,30,32]⟩,
⟨37,40,1,[0,2,14,16,18,22,28,38]⟩,
⟨38,40,1,[2,4,6,8,12,14,28,38]⟩]⟩
theorem verified41 : verifyGrouped pack41=true := by decide +kernel
def item41 : CheckedPeriod := checked pack41 verified41
#print axioms verified41
def pack43 : CompactPack := ⟨43,.bits 0x228800004,[⟨8,42,1,[10]⟩,
⟨10,6,1,[4]⟩,
⟨19,42,1,[8,26]⟩,
⟨21,42,1,[28]⟩,
⟨24,6,1,[4]⟩]⟩
theorem verified43 : verifyGrouped pack43=true := by decide +kernel
def item43 : CheckedPeriod := checked pack43 verified43
#print axioms verified43
def pack61 : CompactPack := ⟨61,.bits 0x619124a14922618,[⟨0,60,1,[2,4,14,22,26,32,34,44,52,56]⟩,
⟨1,60,1,[8,38]⟩,
⟨2,60,1,[2,8,10,14,26,28,32,38,40,44,56,58]⟩,
⟨3,60,1,[8,20,26,38,50,56]⟩,
⟨5,60,1,[8,14,28,32,34,38,52,58]⟩,
⟨7,60,1,[10,20,22,38,50,58]⟩,
⟨8,60,1,[10,50]⟩,
⟨9,60,1,[4,10,14,20,34,40,44,50]⟩,
⟨10,60,1,[8,20,32,44,56]⟩,
⟨11,60,1,[2,4,14,26,32,34,44,56]⟩,
⟨12,60,1,[10,14,16,34,38,50,56,58]⟩,
⟨14,60,1,[4,14,20,34,44,50]⟩,
⟨15,60,1,[8,10,14,16,22,26,38,40,44,46,52,56]⟩,
⟨16,60,1,[4,16,20,22,34,46]⟩,
⟨17,60,1,[4,20,38,52,56,58]⟩,
⟨18,60,1,[8,14,20,40,58]⟩,
⟨19,60,1,[8,14,16,40,46]⟩,
⟨20,60,1,[2,10,20,46]⟩,
⟨21,60,1,[4,14,34,44]⟩,
⟨22,60,1,[20,26,28,50,56,58]⟩,
⟨23,60,1,[14,34]⟩,
⟨24,60,1,[20,40]⟩,
⟨25,60,1,[4,8,56]⟩,
⟨26,60,1,[4,10,16,22,26,34,40,46,52,56]⟩,
⟨27,60,1,[8,16,22,26,28,44,58]⟩,
⟨28,60,1,[20,26,34,38,44,56,58]⟩,
⟨29,60,1,[2,10,14,22,26,34,38,46,50,58]⟩,
⟨31,60,1,[2,8,10,16,22,26,28,32,46,50,52,56]⟩,
⟨33,60,1,[2,16,20,22,26,32,38,40,46,52,56,58]⟩,
⟨34,60,1,[4,10,16,22,28,34,40,46,52,58]⟩,
⟨35,60,1,[4,8,16,20,28,32,40,44,52,56]⟩,
⟨36,60,1,[4,8,14,26,28,50,56]⟩,
⟨37,60,1,[14,28,38,46,52,56,58]⟩,
⟨38,60,1,[2,8,10,14,26,32,38,40,44,56]⟩,
⟨39,60,1,[2,4,10,32,34,40]⟩,
⟨41,60,1,[4,44]⟩,
⟨42,60,1,[2,8,10,20,32,38,40,50]⟩,
⟨43,60,1,[4,14,34,44]⟩,
⟨44,60,1,[16,32,40,50]⟩,
⟨45,60,1,[10,16,38,44,46]⟩,
⟨46,60,1,[10,28,38,44,50]⟩,
⟨47,60,1,[8,22,26,28,34,50]⟩,
⟨48,60,1,[4,16,34,46,50,52]⟩,
⟨49,60,1,[4,14,26,34,44,56]⟩,
⟨50,60,1,[2,4,16,26,28,32,34,46,56,58]⟩,
⟨52,60,1,[4,8,20,26,28,40,44,46]⟩,
⟨53,60,1,[2,8,10,14,26,32,38,40,44,56]⟩,
⟨54,60,1,[2,14,26,38,50]⟩,
⟨55,60,1,[4,14,34,44]⟩,
⟨56,60,1,[10,20,40,50]⟩,
⟨57,60,1,[8,20,28,40,50,52]⟩,
⟨58,60,1,[4,10,16,22,28,34,40,46,52,58]⟩,
⟨59,60,1,[2,4,8,22,28,38,44,58]⟩]⟩
theorem verified61 : verifyGrouped pack61=true := by decide +kernel
def item61 : CheckedPeriod := checked pack61 verified61
#print axioms verified61
def pack101 : CompactPack := ⟨101,.bits 0x1040000000500200000000000,[⟨5,20,1,[0]⟩,
⟨9,20,1,[8,12]⟩,
⟨12,20,1,[6,10,18]⟩,
⟨45,20,1,[4]⟩,
⟨96,20,1,[0,10]⟩]⟩
theorem verified101 : verifyGrouped pack101=true := by decide +kernel
def item101 : CheckedPeriod := checked pack101 verified101
#print axioms verified101
def pack137 : CompactPack := ⟨137,.listed [38],[⟨123,8,1,[0]⟩]⟩
theorem verified137 : verifyGrouped pack137=true := by decide +kernel
def item137 : CheckedPeriod := checked pack137 verified137
#print axioms verified137
def pack151 : CompactPack := ⟨151,.bits 0x40000000100000004001000080800,[⟨8,30,1,[16]⟩,
⟨65,30,1,[2,28]⟩,
⟨104,30,1,[4]⟩,
⟨106,30,1,[28]⟩,
⟨144,30,1,[4]⟩]⟩
theorem verified151 : verifyGrouped pack151=true := by decide +kernel
def item151 : CheckedPeriod := checked pack151 verified151
#print axioms verified151
def pack277 : CompactPack := ⟨277,.listed [43],[⟨50,12,1,[4]⟩]⟩
theorem verified277 : verifyGrouped pack277=true := by decide +kernel
def item277 : CheckedPeriod := checked pack277 verified277
#print axioms verified277
def pack421 : CompactPack := ⟨421,.bits 0x4000000001010000000000000000000000000000008000000000000000000000000004000000000,[⟨53,60,1,[28]⟩,
⟨139,420,1,[202]⟩,
⟨161,420,1,[262]⟩,
⟨308,60,1,[28]⟩,
⟨383,420,1,[226]⟩]⟩
theorem verified421 : verifyGrouped pack421=true := by decide +kernel
def item421 : CheckedPeriod := checked pack421 verified421
#print axioms verified421
def pack541 : CompactPack := ⟨541,.bits 0x2000000080000000000000000000100000000000000000000020000000000000000000000000000000000000000000000000000000000000000000,[⟨164,180,1,[16]⟩,
⟨404,60,1,[32]⟩,
⟨419,60,1,[52]⟩,
⟨470,60,1,[58]⟩]⟩
theorem verified541 : verifyGrouped pack541=true := by decide +kernel
def item541 : CheckedPeriod := checked pack541 verified541
#print axioms verified541
def pack673 : CompactPack := ⟨673,.bits 0x40000000000000000000000000000400000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000,[⟨230,24,2,[20]⟩,
⟨648,168,2,[58]⟩]⟩
theorem verified673 : verifyGrouped pack673=true := by decide +kernel
def item673 : CheckedPeriod := checked pack673 verified673
#print axioms verified673
def pack941 : CompactPack := ⟨941,.listed [814],[⟨882,20,1,[16]⟩]⟩
theorem verified941 : verifyGrouped pack941=true := by decide +kernel
def item941 : CheckedPeriod := checked pack941 verified941
#print axioms verified941
def pack1249 : CompactPack := ⟨1249,.bits 0x40000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨384,24,2,[10,14]⟩]⟩
theorem verified1249 : verifyGrouped pack1249=true := by decide +kernel
def item1249 : CheckedPeriod := checked pack1249 verified1249
#print axioms verified1249
def pack1801 : CompactPack := ⟨1801,.bits 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000,[⟨782,120,1,[88]⟩,
⟨1033,120,3,[8]⟩]⟩
theorem verified1801 : verifyGrouped pack1801=true := by decide +kernel
def item1801 : CheckedPeriod := checked pack1801 verified1801
#print axioms verified1801
def pack1993 : CompactPack := ⟨1993,.listed [2],[⟨165,24,1,[8,20]⟩]⟩
theorem verified1993 : verifyGrouped pack1993=true := by decide +kernel
def item1993 : CheckedPeriod := checked pack1993 verified1993
#print axioms verified1993
def pack2521 : CompactPack := ⟨2521,.bits 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200002000000000000000000000000000000000000000000,[⟨166,2520,1,[2122]⟩,
⟨2244,2520,1,[2062]⟩,
⟨2328,360,1,[76]⟩]⟩
theorem verified2521 : verifyGrouped pack2521=true := by decide +kernel
def item2521 : CheckedPeriod := checked pack2521 verified2521
#print axioms verified2521
def pack3881 : CompactPack := ⟨3881,.listed [976,1174],[⟨2869,40,1,[22,36]⟩]⟩
theorem verified3881 : verifyGrouped pack3881=true := by decide +kernel
def item3881 : CheckedPeriod := checked pack3881 verified3881
#print axioms verified3881
end CubicGridPost1920
