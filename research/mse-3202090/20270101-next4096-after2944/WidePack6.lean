import GridRefineSparse
namespace CubicGridPost2944
open CubicForbiddenGroupBit CubicForbiddenBatch
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
def pack29 : CompactPack := ⟨29,.bits 0x212008,[⟨1,28,1,[18]⟩,
⟨16,28,1,[24]⟩,
⟨19,4,1,[0]⟩,
⟨20,4,1,[2]⟩,
⟨21,28,1,[2]⟩,
⟨22,28,1,[22]⟩]⟩
theorem verified29 : verifyGrouped pack29=true := by decide +kernel
def item29 : CheckedPeriod := checked pack29 verified29
#print axioms verified29
def pack73 : CompactPack := ⟨73,.bits 0x1000fb120cc1237c002,[⟨1,24,1,[2,4,16]⟩,
⟨3,24,1,[8,10,20,22]⟩,
⟨6,72,1,[28]⟩,
⟨9,24,1,[8,16]⟩,
⟨10,24,1,[4,16]⟩,
⟨12,24,1,[2,22]⟩,
⟨15,24,3,[22]⟩,
⟨17,72,1,[22,46]⟩,
⟨18,24,3,[10,22]⟩,
⟨19,24,1,[8,16,20]⟩,
⟨20,72,1,[8]⟩,
⟨21,72,1,[8,20,44,56]⟩,
⟨23,24,1,[2,4,16,20]⟩,
⟨24,24,1,[2,14,20]⟩,
⟨25,24,3,[2,8,14,20]⟩,
⟨26,24,1,[2,4,8,10,16,20,22]⟩,
⟨29,24,1,[2,8,20]⟩,
⟨31,24,3,[10]⟩,
⟨31,72,1,[22]⟩,
⟨32,24,1,[14,22]⟩,
⟨33,72,1,[10]⟩,
⟨35,72,1,[4,10]⟩,
⟨37,24,3,[2,8,20]⟩,
⟨38,72,1,[8,56]⟩,
⟨39,72,1,[16,28,52,64]⟩,
⟨40,72,1,[28]⟩,
⟨43,72,1,[10,26,58,62]⟩,
⟨44,72,1,[16]⟩,
⟨45,24,1,[2,10]⟩,
⟨46,24,3,[22]⟩,
⟨48,24,1,[2,4,8,10,14,16,20]⟩,
⟨49,72,1,[2,50]⟩,
⟨50,24,3,[2,14]⟩,
⟨50,72,1,[34]⟩,
⟨51,24,1,[2,8,14,20]⟩,
⟨52,72,1,[4,58]⟩,
⟨53,24,1,[2,8,14]⟩,
⟨54,24,1,[4,8,16]⟩,
⟨58,24,1,[4,8,20]⟩,
⟨59,24,3,[16]⟩,
⟨60,72,1,[16]⟩,
⟨62,24,3,[10]⟩,
⟨65,24,1,[10,14]⟩,
⟨67,24,1,[2,10,14,22]⟩,
⟨68,24,1,[4]⟩]⟩
theorem verified73 : verifyGrouped pack73=true := by decide +kernel
def item73 : CheckedPeriod := checked pack73 verified73
#print axioms verified73
def pack103 : CompactPack := ⟨103,.listed [9],[⟨61,6,1,[4]⟩]⟩
theorem verified103 : verifyGrouped pack103=true := by decide +kernel
def item103 : CheckedPeriod := checked pack103 verified103
#print axioms verified103
def pack157 : CompactPack := ⟨157,.listed [10],[⟨70,12,1,[10]⟩]⟩
theorem verified157 : verifyGrouped pack157=true := by decide +kernel
def item157 : CheckedPeriod := checked pack157 verified157
#print axioms verified157
def pack191 : CompactPack := ⟨191,.listed [32],[⟨61,10,1,[2]⟩]⟩
theorem verified191 : verifyGrouped pack191=true := by decide +kernel
def item191 : CheckedPeriod := checked pack191 verified191
#print axioms verified191
def pack223 : CompactPack := ⟨223,.listed [2,143],[⟨129,6,1,[4]⟩,
⟨140,6,1,[4]⟩]⟩
theorem verified223 : verifyGrouped pack223=true := by decide +kernel
def item223 : CheckedPeriod := checked pack223 verified223
#print axioms verified223
def pack313 : CompactPack := ⟨313,.bits 0x8000000000020000050000000080040100000000000000000100100000004,[⟨5,24,1,[10]⟩,
⟨19,24,1,[10,22]⟩,
⟨25,24,1,[4]⟩,
⟨47,24,1,[8,20]⟩,
⟨72,24,1,[8]⟩,
⟨76,24,1,[4,16]⟩,
⟨79,24,1,[4]⟩,
⟨150,24,1,[16]⟩,
⟨249,24,1,[4,16]⟩]⟩
theorem verified313 : verifyGrouped pack313=true := by decide +kernel
def item313 : CheckedPeriod := checked pack313 verified313
#print axioms verified313
def pack379 : CompactPack := ⟨379,.bits 0x80000800000000000000000000000000000000000000000000000000000001000000000040000000000,[⟨66,126,1,[34]⟩,
⟨140,126,3,[122]⟩]⟩
theorem verified379 : verifyGrouped pack379=true := by decide +kernel
def item379 : CheckedPeriod := checked pack379 verified379
#print axioms verified379
def pack433 : CompactPack := ⟨433,.bits 0x801000100000000020004000200000000001000000002000000002000000000000000000000000000010000010000000000000000000,[⟨53,24,3,[14]⟩,
⟨72,24,2,[2]⟩,
⟨123,24,1,[8,20]⟩,
⟨237,72,2,[32]⟩,
⟨327,24,1,[10]⟩,
⟨357,72,2,[56]⟩]⟩
theorem verified433 : verifyGrouped pack433=true := by decide +kernel
def item433 : CheckedPeriod := checked pack433 verified433
#print axioms verified433
def pack577 : CompactPack := ⟨577,.bits 0x10000000000000000000000010000200000000000000000020000000040000000000000000000002000000000000000000000000000000000000000000000000,[⟨77,72,1,[52]⟩,
⟨114,72,1,[28,64]⟩,
⟨387,24,1,[8]⟩,
⟨451,72,2,[26]⟩]⟩
theorem verified577 : verifyGrouped pack577=true := by decide +kernel
def item577 : CheckedPeriod := checked pack577 verified577
#print axioms verified577
def pack643 : CompactPack := ⟨643,.listed [354],[⟨581,6,1,[4]⟩]⟩
theorem verified643 : verifyGrouped pack643=true := by decide +kernel
def item643 : CheckedPeriod := checked pack643 verified643
#print axioms verified643
def pack809 : CompactPack := ⟨809,.listed [238],[⟨798,8,1,[4]⟩]⟩
theorem verified809 : verifyGrouped pack809=true := by decide +kernel
def item809 : CheckedPeriod := checked pack809 verified809
#print axioms verified809
def pack881 : CompactPack := ⟨881,.bits 0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000100000000,[⟨422,40,1,[10,30]⟩,
⟨586,40,2,[26]⟩]⟩
theorem verified881 : verifyGrouped pack881=true := by decide +kernel
def item881 : CheckedPeriod := checked pack881 verified881
#print axioms verified881
def pack937 : CompactPack := ⟨937,.listed [732],[⟨692,72,1,[40]⟩]⟩
theorem verified937 : verifyGrouped pack937=true := by decide +kernel
def item937 : CheckedPeriod := checked pack937 verified937
#print axioms verified937
def pack1301 : CompactPack := ⟨1301,.listed [957],[⟨779,20,1,[16]⟩]⟩
theorem verified1301 : verifyGrouped pack1301=true := by decide +kernel
def item1301 : CheckedPeriod := checked pack1301 verified1301
#print axioms verified1301
def pack1481 : CompactPack := ⟨1481,.listed [412,994],[⟨296,40,1,[24,32]⟩]⟩
theorem verified1481 : verifyGrouped pack1481=true := by decide +kernel
def item1481 : CheckedPeriod := checked pack1481 verified1481
#print axioms verified1481
def pack1489 : CompactPack := ⟨1489,.listed [802],[⟨876,24,1,[4,16]⟩]⟩
theorem verified1489 : verifyGrouped pack1489=true := by decide +kernel
def item1489 : CheckedPeriod := checked pack1489 verified1489
#print axioms verified1489
def pack1873 : CompactPack := ⟨1873,.listed [731],[⟨1378,24,1,[16]⟩]⟩
theorem verified1873 : verifyGrouped pack1873=true := by decide +kernel
def item1873 : CheckedPeriod := checked pack1873 verified1873
#print axioms verified1873
def pack1973 : CompactPack := ⟨1973,.listed [260],[⟨317,4,1,[0]⟩]⟩
theorem verified1973 : verifyGrouped pack1973=true := by decide +kernel
def item1973 : CheckedPeriod := checked pack1973 verified1973
#print axioms verified1973
def pack2521 : CompactPack := ⟨2521,.bits 0x10000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000010000400000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000004000000000000000010000000000000008000000000000000000000000000000000001000000000000008000000000000000000000000000000000040000000000000000000000000,[⟨25,2520,1,[50]⟩,
⟨1162,2520,1,[1156]⟩,
⟨1453,2520,1,[938]⟩,
⟨1502,2520,1,[1486]⟩,
⟨1547,120,3,[62]⟩,
⟨1586,2520,1,[1816]⟩,
⟨1627,360,1,[208,328]⟩,
⟨2028,2520,1,[2062]⟩,
⟨2218,2520,1,[2296]⟩]⟩
theorem verified2521 : verifyGrouped pack2521=true := by decide +kernel
def item2521 : CheckedPeriod := checked pack2521 verified2521
#print axioms verified2521
def pack3121 : CompactPack := ⟨3121,.listed [287,595],[⟨1281,120,1,[22,82]⟩]⟩
theorem verified3121 : verifyGrouped pack3121=true := by decide +kernel
def item3121 : CheckedPeriod := checked pack3121 verified3121
#print axioms verified3121
def pack3559 : CompactPack := ⟨3559,.listed [687],[⟨1690,6,1,[4]⟩]⟩
theorem verified3559 : verifyGrouped pack3559=true := by decide +kernel
def item3559 : CheckedPeriod := checked pack3559 verified3559
#print axioms verified3559
def pack3673 : CompactPack := ⟨3673,.listed [1819],[⟨3185,24,1,[8]⟩]⟩
theorem verified3673 : verifyGrouped pack3673=true := by decide +kernel
def item3673 : CheckedPeriod := checked pack3673 verified3673
#print axioms verified3673
end CubicGridPost2944
