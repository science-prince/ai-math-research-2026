import GridRefineSparse
namespace CubicGridPost1920
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
def pack7 : CompactPack := ⟨7,.listed [2,5],[⟨0,6,1,[2]⟩,
⟨3,6,1,[2,4]⟩,
⟨4,6,1,[2]⟩]⟩
theorem verified7 : verifyGrouped pack7=true := by decide +kernel
def item7 : CheckedPeriod := checked pack7 verified7
#print axioms verified7
def pack13 : CompactPack := ⟨13,.bits 0x1212,[⟨1,12,1,[2,8]⟩,
⟨2,12,1,[2,10]⟩,
⟨3,12,1,[2]⟩,
⟨4,12,1,[2,8]⟩,
⟨5,12,1,[4]⟩,
⟨7,12,1,[10]⟩,
⟨9,12,1,[8]⟩,
⟨10,12,1,[4,8]⟩]⟩
theorem verified13 : verifyGrouped pack13=true := by decide +kernel
def item13 : CheckedPeriod := checked pack13 verified13
#print axioms verified13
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
⟨14,30,1,[10]⟩,
⟨15,30,1,[2,4,26]⟩,
⟨16,30,1,[2,8,20,26]⟩,
⟨18,30,1,[10,16,22]⟩,
⟨19,30,1,[10,20]⟩,
⟨20,30,1,[2,20,22,28]⟩,
⟨21,30,1,[10]⟩,
⟨22,30,1,[2,4,8,10,14,16,20,22,28]⟩,
⟨23,30,1,[2,4,8,14,26]⟩,
⟨24,30,1,[4]⟩,
⟨26,30,1,[8,10,20,28]⟩,
⟨27,30,1,[14,20]⟩,
⟨28,30,1,[16,26]⟩]⟩
theorem verified31 : verifyGrouped pack31=true := by decide +kernel
def item31 : CheckedPeriod := checked pack31 verified31
#print axioms verified31
def pack47 : CompactPack := ⟨47,.listed [2],[⟨42,2,1,[0]⟩]⟩
theorem verified47 : verifyGrouped pack47=true := by decide +kernel
def item47 : CheckedPeriod := checked pack47 verified47
#print axioms verified47
def pack73 : CompactPack := ⟨73,.bits 0x1000fb1200810374002,[⟨1,24,1,[14]⟩,
⟨3,24,1,[10,20]⟩,
⟨9,24,1,[8,16]⟩,
⟨10,24,1,[4,8,16,20]⟩,
⟨26,24,1,[4,8,16,20]⟩,
⟨29,24,1,[8]⟩,
⟨44,72,1,[32]⟩,
⟨46,24,3,[22]⟩,
⟨48,24,1,[4,8,16,20,22]⟩,
⟨50,24,3,[2,14]⟩,
⟨52,72,1,[8,26,44]⟩,
⟨54,24,1,[8,16]⟩,
⟨59,24,3,[4,16]⟩,
⟨59,72,1,[8,10]⟩,
⟨60,72,1,[16]⟩,
⟨62,24,3,[10]⟩,
⟨71,72,1,[10]⟩]⟩
theorem verified73 : verifyGrouped pack73=true := by decide +kernel
def item73 : CheckedPeriod := checked pack73 verified73
#print axioms verified73
def pack131 : CompactPack := ⟨131,.listed [2],[⟨119,10,1,[6]⟩]⟩
theorem verified131 : verifyGrouped pack131=true := by decide +kernel
def item131 : CheckedPeriod := checked pack131 verified131
#print axioms verified131
def pack211 : CompactPack := ⟨211,.bits 0x24000000802000000000000004040000020080120008000000004,[⟨7,210,1,[136]⟩,
⟨59,210,1,[128,170]⟩,
⟨67,30,1,[16]⟩,
⟨95,210,1,[82]⟩,
⟨101,30,1,[22]⟩,
⟨107,30,1,[22]⟩,
⟨122,30,1,[2]⟩,
⟨148,30,1,[10]⟩,
⟨154,30,1,[28]⟩,
⟨155,210,1,[82,202]⟩,
⟨197,30,1,[28]⟩]⟩
theorem verified211 : verifyGrouped pack211=true := by decide +kernel
def item211 : CheckedPeriod := checked pack211 verified211
#print axioms verified211
def pack233 : CompactPack := ⟨233,.listed [13],[⟨47,8,1,[0]⟩]⟩
theorem verified233 : verifyGrouped pack233=true := by decide +kernel
def item233 : CheckedPeriod := checked pack233 verified233
#print axioms verified233
def pack313 : CompactPack := ⟨313,.listed [172,269],[⟨79,24,1,[4]⟩,
⟨88,24,1,[10]⟩]⟩
theorem verified313 : verifyGrouped pack313=true := by decide +kernel
def item313 : CheckedPeriod := checked pack313 verified313
#print axioms verified313
def pack433 : CompactPack := ⟨433,.bits 0x4000000000000000000000000000000800000000000010000000000002000000000000,[⟨311,24,3,[20]⟩,
⟨327,24,1,[10]⟩]⟩
theorem verified433 : verifyGrouped pack433=true := by decide +kernel
def item433 : CheckedPeriod := checked pack433 verified433
#print axioms verified433
def pack577 : CompactPack := ⟨577,.listed [185,463],[⟨448,24,1,[4]⟩,
⟨536,24,1,[10]⟩]⟩
theorem verified577 : verifyGrouped pack577=true := by decide +kernel
def item577 : CheckedPeriod := checked pack577 verified577
#print axioms verified577
def pack661 : CompactPack := ⟨661,.listed [318,326],[⟨657,60,1,[32,46,52]⟩]⟩
theorem verified661 : verifyGrouped pack661=true := by decide +kernel
def item661 : CheckedPeriod := checked pack661 verified661
#print axioms verified661
def pack881 : CompactPack := ⟨881,.listed [843],[⟨196,40,1,[16,36]⟩]⟩
theorem verified881 : verifyGrouped pack881=true := by decide +kernel
def item881 : CheckedPeriod := checked pack881 verified881
#print axioms verified881
def pack1087 : CompactPack := ⟨1087,.listed [514],[⟨260,6,1,[4]⟩]⟩
theorem verified1087 : verifyGrouped pack1087=true := by decide +kernel
def item1087 : CheckedPeriod := checked pack1087 verified1087
#print axioms verified1087
def pack1489 : CompactPack := ⟨1489,.listed [867],[⟨760,24,1,[2]⟩]⟩
theorem verified1489 : verifyGrouped pack1489=true := by decide +kernel
def item1489 : CheckedPeriod := checked pack1489 verified1489
#print axioms verified1489
def pack1951 : CompactPack := ⟨1951,.listed [1939],[⟨931,30,1,[4]⟩]⟩
theorem verified1951 : verifyGrouped pack1951=true := by decide +kernel
def item1951 : CheckedPeriod := checked pack1951 verified1951
#print axioms verified1951
def pack2437 : CompactPack := ⟨2437,.listed [58],[⟨1994,84,1,[10]⟩]⟩
theorem verified2437 : verifyGrouped pack2437=true := by decide +kernel
def item2437 : CheckedPeriod := checked pack2437 verified2437
#print axioms verified2437
def pack4561 : CompactPack := ⟨4561,.listed [2185],[⟨2599,120,1,[92]⟩]⟩
theorem verified4561 : verifyGrouped pack4561=true := by decide +kernel
def item4561 : CheckedPeriod := checked pack4561 verified4561
#print axioms verified4561
end CubicGridPost1920
