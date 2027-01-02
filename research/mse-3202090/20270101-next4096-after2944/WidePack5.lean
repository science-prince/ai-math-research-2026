import GridRefineSparse
namespace CubicGridPost2944
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
def pack41 : CompactPack := ⟨41,.bits 0x1219a016612,[⟨0,40,1,[6,16,26,36]⟩,
⟨1,40,1,[10,12,14,30,32,34]⟩,
⟨2,40,1,[0,4,8,12,16,20,24,28,32,36]⟩,
⟨3,40,1,[0,4,6,12,18,20,32]⟩,
⟨4,40,1,[6,10,14,26,30,34]⟩,
⟨5,40,1,[4,6,10,12,18,22,24,30]⟩,
⟨6,40,1,[0,6,8,16,20,26,28,36]⟩,
⟨7,40,1,[0,12,14,18,22,32,36,38]⟩,
⟨8,40,1,[2,12,16,18,20,32,34,38]⟩,
⟨9,40,1,[6,10,16,18,26,30,36,38]⟩,
⟨10,40,1,[2,4,10,24,26,30,32,38]⟩,
⟨11,40,1,[0,4,16,20,24,36]⟩,
⟨12,40,1,[0,12,20,24,26,32,38]⟩,
⟨13,40,1,[2,6,10,14,18,22,26,30,34,38]⟩,
⟨14,40,1,[0,2,4,20,22,24]⟩,
⟨17,40,1,[2,8,12,18,22,28,32,38]⟩,
⟨18,40,1,[8,18,22,24,26,28,32,34]⟩,
⟨19,40,1,[2,8,18,20,22,34,36,38]⟩,
⟨20,40,1,[10,12,20,36]⟩,
⟨21,40,1,[4,14,24,34]⟩,
⟨22,40,1,[12,16,18,32,36,38]⟩,
⟨23,40,1,[4,12,20,28,36]⟩,
⟨24,40,1,[4,12,20,28,36]⟩,
⟨25,40,1,[0,4,10,14,20,24,30,34]⟩,
⟨26,40,1,[6,10,14,22,24,26,36]⟩,
⟨27,40,1,[0,4,6,8,26,32,36,38]⟩,
⟨29,40,1,[6,12,16,18,20,24,26,28]⟩,
⟨30,40,1,[2,4,6,16,26,30,34]⟩,
⟨31,40,1,[2,12,22,32]⟩,
⟨32,40,1,[0,8,16,24,32]⟩,
⟨33,40,1,[0,8,16,24,32]⟩,
⟨34,40,1,[2,6,8,22,26,28]⟩,
⟨35,40,1,[8,18,28,38]⟩,
⟨36,40,1,[0,16,30,32]⟩,
⟨37,40,1,[0,2,14,16,18,22,28,38]⟩,
⟨38,40,1,[2,4,6,8,12,14,28,38]⟩]⟩
theorem verified41 : verifyGrouped pack41=true := by decide +kernel
def item41 : CheckedPeriod := checked pack41 verified41
#print axioms verified41
def pack47 : CompactPack := ⟨47,.listed [2],[⟨42,2,1,[0]⟩]⟩
theorem verified47 : verifyGrouped pack47=true := by decide +kernel
def item47 : CheckedPeriod := checked pack47 verified47
#print axioms verified47
def pack113 : CompactPack := ⟨113,.bits 0x10002800080000800000000a0800,[⟨19,56,2,[34]⟩,
⟨43,8,2,[2]⟩,
⟨50,8,1,[0,4]⟩,
⟨93,56,2,[36]⟩]⟩
theorem verified113 : verifyGrouped pack113=true := by decide +kernel
def item113 : CheckedPeriod := checked pack113 verified113
#print axioms verified113
def pack149 : CompactPack := ⟨149,.listed [43],[⟨53,4,1,[2]⟩]⟩
theorem verified149 : verifyGrouped pack149=true := by decide +kernel
def item149 : CheckedPeriod := checked pack149 verified149
#print axioms verified149
def pack197 : CompactPack := ⟨197,.listed [2],[⟨81,4,1,[0]⟩]⟩
theorem verified197 : verifyGrouped pack197=true := by decide +kernel
def item197 : CheckedPeriod := checked pack197 verified197
#print axioms verified197
def pack211 : CompactPack := ⟨211,.bits 0x10080040810024301000080005020201008082004028000001004,[⟨3,210,1,[20]⟩,
⟨11,210,1,[98]⟩,
⟨12,210,1,[16,76,136]⟩,
⟨14,30,1,[10,22]⟩,
⟨64,210,1,[166]⟩,
⟨66,210,1,[76,106,166]⟩,
⟨67,30,1,[16]⟩,
⟨75,30,1,[14,26]⟩,
⟨85,210,1,[22]⟩,
⟨87,210,1,[16,166]⟩,
⟨107,30,1,[22]⟩,
⟨115,210,1,[106]⟩,
⟨120,210,1,[46,196]⟩,
⟨122,30,1,[16]⟩,
⟨128,210,1,[44,134]⟩,
⟨135,30,1,[28]⟩,
⟨144,210,1,[40,190]⟩,
⟨148,30,1,[2,22]⟩,
⟨176,210,1,[106,136,196]⟩]⟩
theorem verified211 : verifyGrouped pack211=true := by decide +kernel
def item211 : CheckedPeriod := checked pack211 verified211
#print axioms verified211
def pack281 : CompactPack := ⟨281,.bits 0x10000008000880010008000002400021a0050002000020400000000080,[⟨1,40,1,[16,36]⟩,
⟨9,40,1,[26]⟩,
⟨16,40,1,[38]⟩,
⟨43,40,1,[26]⟩,
⟨60,40,1,[26]⟩,
⟨75,40,1,[8]⟩,
⟨87,40,1,[6,14]⟩,
⟨98,40,1,[22]⟩,
⟨106,40,1,[12,26,32]⟩,
⟨132,40,1,[4]⟩,
⟨159,40,1,[6]⟩,
⟨165,280,1,[176]⟩,
⟨206,40,1,[28,32]⟩,
⟨233,280,1,[128]⟩,
⟨237,40,1,[2]⟩,
⟨264,40,1,[0,2,20,30]⟩]⟩
theorem verified281 : verifyGrouped pack281=true := by decide +kernel
def item281 : CheckedPeriod := checked pack281 verified281
#print axioms verified281
def pack331 : CompactPack := ⟨331,.bits 0x40000000000000018000040000000000010100002000000400000000000040000000000004000040000,[⟨30,30,1,[22]⟩,
⟨61,30,1,[8]⟩,
⟨68,30,1,[26]⟩,
⟨83,30,1,[20]⟩,
⟨123,30,1,[4]⟩,
⟨130,30,1,[16,20,22]⟩,
⟨148,30,1,[2]⟩,
⟨151,30,1,[28]⟩,
⟨316,30,1,[22]⟩]⟩
theorem verified331 : verifyGrouped pack331=true := by decide +kernel
def item331 : CheckedPeriod := checked pack331 verified331
#print axioms verified331
def pack401 : CompactPack := ⟨401,.bits 0x404000010002000004000000000000400012000400000a400000080014000001800200000000000002000300100002001000,[⟨17,40,1,[4,12,20]⟩,
⟨78,40,2,[2]⟩,
⟨148,40,1,[30]⟩,
⟨198,40,1,[2,6,26]⟩,
⟨224,40,1,[28]⟩,
⟨225,40,2,[12]⟩,
⟨231,40,1,[12,14]⟩,
⟨243,40,2,[2,32]⟩,
⟨280,40,1,[8,16,28,36]⟩,
⟨326,40,2,[0]⟩,
⟨390,40,1,[10,14,24]⟩]⟩
theorem verified401 : verifyGrouped pack401=true := by decide +kernel
def item401 : CheckedPeriod := checked pack401 verified401
#print axioms verified401
def pack601 : CompactPack := ⟨601,.bits 0x100000000000000000000000000000000000000000000000000000000000000000000010000000000000000000020000000000000000000000000000000000000020000000,[⟨130,120,1,[118]⟩,
⟨149,120,1,[16,76]⟩,
⟨303,120,1,[16]⟩,
⟨402,120,1,[106]⟩]⟩
theorem verified601 : verifyGrouped pack601=true := by decide +kernel
def item601 : CheckedPeriod := checked pack601 verified601
#print axioms verified601
def pack691 : CompactPack := ⟨691,.bits 0x800000000000000000080000000000000000040000000,[⟨210,30,1,[8,26]⟩,
⟨384,30,1,[10]⟩]⟩
theorem verified691 : verifyGrouped pack691=true := by decide +kernel
def item691 : CheckedPeriod := checked pack691 verified691
#print axioms verified691
def pack701 : CompactPack := ⟨701,.bits 0x200001000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨329,20,1,[0]⟩,
⟨469,140,1,[26,138]⟩,
⟨652,20,1,[18]⟩]⟩
theorem verified701 : verifyGrouped pack701=true := by decide +kernel
def item701 : CheckedPeriod := checked pack701 verified701
#print axioms verified701
def pack911 : CompactPack := ⟨911,.bits 0x20000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,[⟨683,10,1,[0]⟩,
⟨819,10,1,[4,8]⟩]⟩
theorem verified911 : verifyGrouped pack911=true := by decide +kernel
def item911 : CheckedPeriod := checked pack911 verified911
#print axioms verified911
def pack929 : CompactPack := ⟨929,.listed [257],[⟨414,8,1,[4]⟩]⟩
theorem verified929 : verifyGrouped pack929=true := by decide +kernel
def item929 : CheckedPeriod := checked pack929 verified929
#print axioms verified929
def pack1291 : CompactPack := ⟨1291,.listed [692],[⟨899,30,1,[10,16,22,28]⟩]⟩
theorem verified1291 : verifyGrouped pack1291=true := by decide +kernel
def item1291 : CheckedPeriod := checked pack1291 verified1291
#print axioms verified1291
def pack1297 : CompactPack := ⟨1297,.bits 0x80000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000,[⟨104,72,2,[26]⟩,
⟨1026,24,1,[10,22]⟩]⟩
theorem verified1297 : verifyGrouped pack1297=true := by decide +kernel
def item1297 : CheckedPeriod := checked pack1297 verified1297
#print axioms verified1297
def pack1721 : CompactPack := ⟨1721,.listed [474,757],[⟨486,40,1,[4]⟩,
⟨1270,40,1,[36]⟩]⟩
theorem verified1721 : verifyGrouped pack1721=true := by decide +kernel
def item1721 : CheckedPeriod := checked pack1721 verified1721
#print axioms verified1721
def pack1777 : CompactPack := ⟨1777,.listed [1661],[⟨792,24,1,[16]⟩]⟩
theorem verified1777 : verifyGrouped pack1777=true := by decide +kernel
def item1777 : CheckedPeriod := checked pack1777 verified1777
#print axioms verified1777
def pack2131 : CompactPack := ⟨2131,.listed [1961],[⟨1068,30,1,[16]⟩]⟩
theorem verified2131 : verifyGrouped pack2131=true := by decide +kernel
def item2131 : CheckedPeriod := checked pack2131 verified2131
#print axioms verified2131
def pack2441 : CompactPack := ⟨2441,.listed [1337],[⟨748,40,1,[26]⟩]⟩
theorem verified2441 : verifyGrouped pack2441=true := by decide +kernel
def item2441 : CheckedPeriod := checked pack2441 verified2441
#print axioms verified2441
def pack3049 : CompactPack := ⟨3049,.listed [1528],[⟨1440,24,1,[10]⟩]⟩
theorem verified3049 : verifyGrouped pack3049=true := by decide +kernel
def item3049 : CheckedPeriod := checked pack3049 verified3049
#print axioms verified3049
def pack3541 : CompactPack := ⟨3541,.listed [2003],[⟨1331,60,1,[58]⟩]⟩
theorem verified3541 : verifyGrouped pack3541=true := by decide +kernel
def item3541 : CheckedPeriod := checked pack3541 verified3541
#print axioms verified3541
def pack3769 : CompactPack := ⟨3769,.listed [1979,2903],[⟨1115,24,1,[4,16]⟩,
⟨3038,24,1,[16]⟩]⟩
theorem verified3769 : verifyGrouped pack3769=true := by decide +kernel
def item3769 : CheckedPeriod := checked pack3769 verified3769
#print axioms verified3769
end CubicGridPost2944
